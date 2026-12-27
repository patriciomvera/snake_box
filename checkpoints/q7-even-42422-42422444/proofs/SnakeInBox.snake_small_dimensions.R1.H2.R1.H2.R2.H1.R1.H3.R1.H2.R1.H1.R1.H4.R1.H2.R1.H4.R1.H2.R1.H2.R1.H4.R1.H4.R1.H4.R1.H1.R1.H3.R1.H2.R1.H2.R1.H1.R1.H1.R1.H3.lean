import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s30764 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 8191327236412815376420) (lf 90117)) (node (lf 88255274378863047984037892) (lf 981886979388424232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042054213) (lf 963886874261880904) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212113) (lf 6493929530858903093260) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 221195) (lf 981883684142137396) (lf 8191327247407931654200) (lf 221195)) (node (lf 1351106279510409228) (lf 8412535047308448284716) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724082829) (lf 1117009263874408532) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941733) (lf 747682203089190932) (lf 1941733) (lf 1941733))) (node (node (lf 1543675923) (lf 837755296490520604) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 8412670159695316156468) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 6051162634893771505672) (lf 14698602707) (lf 14698602707)) (node (lf 1040497) (lf 999907975236206612) (lf 1040497) (lf 1040497))) (node (node (lf 120409073901723) (lf 8486457122796149047324) (lf 120409073901723) (lf 120409073901723)) (node (lf 136352328261814) (lf 981884781841825846) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288969) (lf 7674584199774221926408) (lf 6510288969) (lf 6510288969)) (node (lf 3408169) (lf 7010501423015074758682) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1204359) (lf 3506553) (lf 7969849215037097885734) (lf 1204359)) (node (lf 30239724216359) (lf 125351037042728) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687899719) (lf 123153758814280) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859779) (lf 747674506507845644) (lf 1859779) (lf 1859779))) (node (node (lf 95118293049477) (lf 1008908580441292858) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 918828890439909420) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 1035945570495938646) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 107756703186964) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 774704905331245084) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 9150593965840568942644) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269854716114) (lf 909801896485748744) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3178761) (lf 936831191234117654) (lf 3178761) (lf 3178761))) (node (node (lf 14765236378) (lf 8486511165991677591580) (lf 14765236378) (lf 14765236378)) (node (lf 69823350956091) (lf 8265006138411358617658) (lf 69823350956091) (lf 69823350956091)) (node (lf 121510733373595) (lf 7674638242969750470664) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522869) (lf 855780690384781344) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 981870490002604060) (lf 7231979457584931782704) (lf 2483134469)) (node (lf 26940786663461) (lf 981902372551442472) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 963882477960216652) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 7010528436916257636364) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 1117004867103031372) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 1026915281496997932) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 9150612004428334268512) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 828753594659684372) (lf 2040053) (lf 2040053))) (node (node (lf 2214780937) (lf 819740898920677404) (lf 2214780937) (lf 2214780937)) (node (lf 105015642742935) (lf 8486340043499488362550) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653084887) (lf 7674521149379438624776) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326223) (lf 7674638250666331865110) (lf 3326223) (lf 3326223))) (node (node (lf 12819095707) (lf 981879282806915112) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299327646) (lf 1116994970223247418) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101304989) (lf 7305793433487435923464) (lf 15101304989) (lf 15101304989)) (node (lf 3293511) (lf 972886377069330464) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 117657073008680) (lf 8781505964177399201848) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 126452293746728) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500821782538) (lf 9150548947436481200212) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16644882660) (lf 8191210129628363997196) (lf 16644882660) (lf 16644882660))) (node (node (lf 3288473613) (lf 119856096591962) (lf 3288473613) (lf 3288473613)) (node (lf 105564995961004) (lf 8412580087702768582708) (lf 105564995961004) (lf 105564995961004)) (node (lf 101553901350691461298454544) (lf 134699301470216) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781975) (lf 909828284765110292) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330573028833030750228) (lf 918820090991411228) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 8120639543) (lf 8043699250522946633782) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061472918) (lf 792708304429383688) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211553) (lf 7674737329858134196246) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 1035926877187244072) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 981890279399964736) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162959) (lf 76967961591820) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424597) (lf 7010591500505180471332) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155659) (lf 3260783) (lf 7969786164642314584102) (lf 155659)) (node (lf 125906229436579) (lf 918839882200645672) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 116556688949320) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709958095064) (lf 7674521151578461880332) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1269899) (lf 100064886849590) (lf 7969876249829001691198) (lf 1269899)) (node (lf 95119232770189) (lf 837764097147093036) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 8412697199984778100822) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676909) (lf 855768595756695572) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 954848888546983964) (lf 12013723795) (lf 12013723795)) (node (lf 1387139475112869924) (lf 954862085505450036) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698569875) (lf 7453115184498247565320) (lf 14698569875) (lf 14698569875)) (node (lf 991329) (lf 999917870841004052) (lf 991329) (lf 991329))) (node (node (lf 8043618172539944263818) (lf 8043744272225569259548) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1414162721943142426) (lf 1008906380545622070) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136903762043093) (lf 6494001586253917896712) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244331) (lf 7305739400187512029210) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3416479) (lf 7969885243834116915238) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 981896874993221672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768226848774) (lf 126451354222664) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 195719848542244) (lf 882782497342226444) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 7526974222789667537028) (lf 116557292929096) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 954857687458938924) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 8412724223781565628506) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 122052099178516) (lf 811059) (lf 811059))) (node (node (lf 5838921751) (lf 7084360458003596869660) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 1026919679543509044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1071931485487005704) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 6493992586751244533782) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 1026906484464451612) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 102262098165818) (lf 69823216705567) (lf 69823216705567)) (node (lf 120410684874907) (lf 7305739390291907379208) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391803) (lf 972874282441244704) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 1116978478823964700) (lf 7305793455477668479024) (lf 9463472261)) (node (lf 26940786663433) (lf 1008926169741606952) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852101) (lf 8486511192379956658252) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911075) (lf 7010555458514021908492) (lf 16040911075) (lf 16040911075))) (node (node (lf 1433739) (lf 1117009264881107028) (lf 1433739) (lf 1433739)) (node (lf 62126769446959) (lf 1116987274044571692) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040845519) (lf 1117015860944175200) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 936839987327189012) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972877321) (lf 819740901605031964) (lf 5972877321) (lf 5972877321)) (node (lf 9076653869361651925158) (lf 7822284278442500816950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 693629111553441800) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277079) (lf 7305739397988488773654) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 94565516541992) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 954868679756546112) (lf 1581121) (lf 1581121)) (node (lf 8265136760400524181660) (lf 7453376393276635529224) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3490121) (lf 6494001601647080685604) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122313) (lf 126453166161960) (lf 7969876246530466807864) (lf 1122313)) (node (lf 102815948431523) (lf 6715425585324827770924) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698520779) (lf 981901274516242516) (lf 14698520779) (lf 14698520779)) (node (lf 2031844) (lf 765694402843820052) (lf 2031844) (lf 2031844))) (node (node (lf 5435957257) (lf 123154631475296) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 918833285130944564) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 134703328296980) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693419988264353848) (lf 882809985133166612) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1269787) (lf 1008892084880998428) (lf 1269787) (lf 1269787)) (node (lf 66524279119913) (lf 918834387998048310) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106603593) (lf 891787497707929608) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326241) (lf 7969930271034297679894) (lf 3326241) (lf 3326241))) (node (node (lf 11476983971) (lf 837769590141796392) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 1008911878103760960) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708973774) (lf 792710503452540940) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3359063) (lf 7969822192339821985828) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 7453313359374526644262) (lf 548883)) (node (lf 125906229436549) (lf 1026926274868150312) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 1117010363385823304) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040483) (lf 6789095450437302304780) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217805837) (lf 1008906381149601846) (lf 8191291221909447508030) (lf 42334217805837)) (node (lf 130304007577741) (lf 8486367059599694495788) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 8412724221582542372950) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503521126143398363182) (lf 972862187813158932) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 945853788618670227) (lf 1035913683047612444) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1387139475112755220) (lf 963869283820683316) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531272257522516036) (lf 74768938336264) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 794689) (lf 8191048005539336503318) (lf 794689) (lf 794689))) (node (node (lf 18143888236565) (lf 963856089681149980) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816351084699) (lf 1035927978309894198) (lf 102816351084699) (lf 102816351084699)) (node (lf 1117015867454570708) (lf 7674593206973476683784) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3178801) (lf 792723697592205344) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 85771235426332) (lf 7010555475006696325162) (lf 1597603)) (node (lf 100617059360931) (lf 112158642372648) (lf 100617059360931) (lf 100617059360931)) (node (lf 127008023109831) (lf 136347898544200) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676963) (lf 6789140486433576091660) (lf 15906676963) (lf 15906676963))) (node (node (lf 647185) (lf 123151745351687) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 8486466138791496826924) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 1026940569324912730) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 828752495148040212) (lf 2007219) (lf 2007219))) (node (node (lf 963857191810515078) (lf 8043591149838238384156) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101717107957911) (lf 98964503134260) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 6124994647185017716744) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 7010510428015306260502) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 85770363600924) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405495) (lf 954865384040333370) (lf 106115691405495) (lf 106115691405495)) (node (lf 990912328639266970) (lf 8191183105831576469512) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3547567) (lf 936849882931986464) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 100064886702120) (lf 8191327243009885143088) (lf 13221601413)) (node (lf 31338833158153) (lf 1026943867054456872) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101460473106039095364) (lf 1117004865827897420) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16040911047) (lf 7231952416195958210572) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695879) (lf 1008923973604081750) (lf 1695879) (lf 1695879)) (node (lf 62126769446953) (lf 8043600170231632674868) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395977) (lf 125352782200932) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800663) (lf 828759092217905172) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972959253) (lf 837755297430192156) (lf 5972959253) (lf 5972959253)) (node (lf 9076653868811560468630) (lf 8486367065097252634678) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 7010456377123196321800) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162395) (lf 7231979443291280621590) (lf 3162395) (lf 3162395))) (node (node (lf 6510092321) (lf 864790088797028392) (lf 6510092321) (lf 6510092321)) (node (lf 106115691389105) (lf 105561572573248) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701911) (lf 7674755336560062316552) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293515) (lf 6789167521225479897124) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79791760605864921497911300) (lf 1008900883591462956) (lf 7674737348549831868472) (lf 79791760605864921497911300)) (node (lf 12550758563) (lf 8264952087519248678956) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 1008922872280514644) (lf 1679437) (lf 1679437)) (node (lf 16040878251) (lf 882787994900283412) (lf 16040878251) (lf 16040878251))) (node (node (lf 9731940489) (lf 136348502524016) (lf 9731940489) (lf 9731940489)) (node (lf 12282405043) (lf 98964502806580) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 134706147213332) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 999903577189629972) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85232590831888008332066826) (lf 85770363273244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639529) (lf 954863185017077814) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 6125057697579801018376) (lf 5973401673) (lf 5973401673)) (node (lf 3260709) (lf 792718200034033690) (lf 3260709) (lf 3260709))) (node (node (lf 15235113123) (lf 981884780365135912) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 1035933475868033088) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926440472734) (lf 891789696731086860) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440987) (lf 7674701308757696561188) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 8781478932684030279718) (lf 1138821)) (node (lf 1026919682161262724) (lf 105561572507688) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026937276495052932) (lf 119855223881800) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789603) (lf 7453178237092054122508) (lf 15369789603) (lf 15369789603))) (node (node (lf 86321394720901) (lf 1116992772475125814) (lf 7969930296323065118788) (lf 86321394720901)) (node (lf 1062944631225090188) (lf 7896125292435443646508) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707800064226900869260) (lf 1008923972731666518) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911055) (lf 93461307195412) (lf 16040911055) (lf 16040911055))) (node (node (lf 5704491029) (lf 7822194192156302082076) (lf 5704491029) (lf 5704491029)) (node (lf 134152566751396) (lf 981883682330198068) (lf 134152566751396) (lf 134152566751396)) (node (lf 121510599237843) (lf 828737101985120264) (lf 121510599237843) (lf 121510599237843)) (node (lf 3252619) (lf 828744798566613014) (lf 3252619) (lf 3252619))) (node (node (lf 1279039888305635348) (lf 981870488190664732) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 102816283967642) (lf 864793387868880954) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794139) (lf 8191120055436793167880) (lf 1794139) (lf 1794139)) (node (lf 3391797) (lf 999889283538255904) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 864776899690758172) (lf 7231952435987167510576) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1026937269984591912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575865442438) (lf 9150539935839179931724) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906676901) (lf 8191093036038052151308) (lf 15906676901) (lf 15906676901))) (node (node (lf 647215) (lf 9329049672) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 8412724198492798189612) (lf 16040468655) (lf 16040468655)) (node (lf 14027448519) (lf 1117012562409291866) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 936838887815544852) (lf 1859795) (lf 1859795))) (node (node (lf 2214780949) (lf 9150395794262824747036) (lf 2214780949) (lf 2214780949)) (node (lf 101717107859607) (lf 7822257256844736544822) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110882003) (lf 7010438362724686807048) (lf 122610110882003) (lf 122610110882003)) (node (lf 3211535) (lf 6789194535126662774806) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 864785690750451752) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372703) (lf 1008908578629353530) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853197) (lf 7453340364479616499720) (lf 14832853197) (lf 14832853197)) (node (lf 3162439) (lf 972881979022753824) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 4832165899) (lf 7453340390867895566392) (lf 73735)) (node (lf 10920724719606218145800) (lf 123153758814248) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1663051) (lf 8265105231896812109908) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 7231979437793722482700) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600842271574581133446) (lf 117656804900950) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91882494649641645491159056) (lf 7896044232040197341236) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62127843385361) (lf 1117019159881777254) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986667575) (lf 972874282441244692) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825475593) (lf 7896071240443822080028) (lf 3825475593) (lf 3825475593)) (node (lf 3825655861) (lf 1008906378532159542) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 7969687068957837836296) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326235) (lf 8191210135125922136086) (lf 3326235) (lf 3326235))) (node (node (lf 2885984291) (lf 963869282075574312) (lf 2885984291) (lf 2885984291)) (node (lf 106115624272048) (lf 954868682575216704) (lf 106115624272048) (lf 106115624272048)) (node (lf 105785658228184424395685918) (lf 8191327221019652587528) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244369) (lf 6789194542823244169252) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9195012228) (lf 837768496066019380) (lf 7674755362948341383224) (lf 9195012228)) (node (lf 26941055131661) (lf 6863008545114027376684) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 9150611997831264501844) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857723248810) (lf 999881586956746772) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 14026940553) (lf 136348771008632) (lf 14026940553) (lf 14026940553)) (node (lf 12550856883) (lf 9150503893848021368884) (lf 12550856883) (lf 12550856883)) (node (lf 14430150867) (lf 630578715964833800) (lf 14430150867) (lf 14430150867)) (node (lf 16376496348) (lf 972885277557686292) (lf 16376496348) (lf 16376496348))) (node (node (lf 120407194837147) (lf 9150503880653881835548) (lf 120407194837147) (lf 120407194837147)) (node (lf 136902151184565) (lf 8486466144289054965814) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426865737) (lf 7010501413119470108680) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227943) (lf 891797393312579610) (lf 3227943) (lf 3227943))) (node (node (lf 29140078370853) (lf 100063074762792) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235375299) (lf 981896874993221704) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 999876089398591500) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342687) (lf 7969885242734605287460) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 6789167522324991524902) (lf 286725)) (node (lf 88255274414894044026257412) (lf 102262098051112) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 55531042086981) (lf 1008922871206674504) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 7010438364923710062604) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 352267) (lf 1026919680415924276) (lf 8781623057767711047736) (lf 352267)) (node (lf 97318390292645) (lf 819749697698054188) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 116556689178708) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941709) (lf 765696601867108372) (lf 1941709) (lf 1941709))) (node (node (lf 1812111379) (lf 864776894657396764) (lf 1812111379) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 8486457135990288580660) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134467) (lf 6272523563778688778248) (lf 14430134467) (lf 14430134467)) (node (lf 1040481) (lf 936859778536783892) (lf 1040481) (lf 1040481))) (node (node (lf 120409073868947) (lf 954848890426392604) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 981884782781349942) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 7969732104954111623176) (lf 8120967257) (lf 8120967257)) (node (lf 3457321) (lf 6789149501329412243482) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335431) (lf 3539321) (lf 7305793449980110340134) (lf 1335431)) (node (lf 56628003282983) (lf 7516782632) (lf 56628003282983) (lf 56628003282983)) (node (lf 98530627489893313900199942) (lf 125351842578504) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859747) (lf 792710503452639244) (lf 1859747) (lf 1859747))) (node (node (lf 112710479093893) (lf 1116994971498381370) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 7896161321232462676012) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 1117010363386036310) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 108856349032468) (lf 974931) (lf 974931))) (node (node (lf 3691175955) (lf 774704906270769180) (lf 3691175955) (lf 3691175955)) (node (lf 34638307581975) (lf 1008905281033994292) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098997070630109380) (lf 936823494652624904) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3211529) (lf 972859988789952534) (lf 3211529) (lf 3211529))) (node (node (lf 120956816408716) (lf 1008892085954936860) (lf 120956816408716) (lf 120956816408716)) (node (lf 69823350956087) (lf 8412580091001303466042) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245066955) (lf 7969786148149640167432) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359031) (lf 882802288551657504) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 1008892087498440732) (lf 7305766433879904206896) (lf 4630618117)) (node (lf 31338833174565) (lf 1008923970718318632) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852103) (lf 8265123241897275113548) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808365607) (lf 7305676342096147333132) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1433745) (lf 963886877818667092) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 1035922479812231212) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 1026943868799320160) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 855775192826560532) (lf 2007269) (lf 2007269))) (node (node (lf 3825475607) (lf 7822239228152575868956) (lf 3825475607) (lf 3825475607)) (node (lf 135802505322647) (lf 837769593765707830) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110881943) (lf 7969669054559328321544) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227925) (lf 7969786155846221561878) (lf 3227925) (lf 3227925))) (node (node (lf 14966579355) (lf 1008900880973791272) (lf 14966579355) (lf 14966579355)) (node (lf 864796144299262110) (lf 102263038017594) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832804045) (lf 7453367386077380771848) (lf 14832804045) (lf 14832804045)) (node (lf 3342663) (lf 999907975236206624) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 119856096297000) (lf 7305793459875714990136) (lf 1237127)) (node (lf 10994466657705893576714) (lf 136347495825448) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175256455500754599946) (lf 963886876946251860) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16644882660) (lf 693636807732150292) (lf 16644882660) (lf 16644882660))) (node (node (lf 5435957261) (lf 1035951068658057312) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409680) (lf 864790092018352180) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085573325) (lf 134699569807372) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781943) (lf 936849882931986452) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028832359645192) (lf 954848888547246108) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 35737953542185) (lf 8265060179407863906358) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798001593970114710) (lf 828737101985218568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244321) (lf 7969885235038023893014) (lf 3244321) (lf 3244321))) (node (node (lf 11476967587) (lf 98963563118632) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 981890280339488832) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162911) (lf 738667307118788620) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473749) (lf 7231952429390097743908) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 7010591501604692099110) (lf 286731)) (node (lf 99517413499013) (lf 954868679756480552) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182403) (lf 981902372551442504) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709958095056) (lf 7969669056758351577100) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1400971) (lf 954863185889493046) (lf 7674737351848366751806) (lf 1400971)) (node (lf 130303739125925) (lf 7822284272944942678060) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 8486484176279750525014) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 882790193923571732) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 981870486713860124) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112869908) (lf 8043744285419708792884) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 8043744303020015894674) (lf 7674476113383164837896) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 991297) (lf 1071975465952673812) (lf 991297) (lf 991297))) (node (node (lf 8043618171440365453450) (lf 8265105201110486532124) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276715) (lf 1026920778115612726) (lf 105015911276715) (lf 105015911276715)) (node (lf 136904298930391) (lf 6789149491433807593480) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309867) (lf 7674674281662374150170) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3383707) (lf 7969930279830390702118) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1008918473160097832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 126452293746760) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603336999258325028) (lf 891789696731185164) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7527046280383705464964) (lf 117653516124167) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 8043744281021662281772) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 8486511200076538052698) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 747687700647411732) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279781031942) (lf 810733699665920028) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93696104703966975552176150) (lf 1035926877858742324) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232775720983) (lf 5682272789415183171592) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 7010501420816051503126) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 1026906485403975708) (lf 2214846491) (lf 2214846491)) (node (lf 96111964126363120197550110) (lf 102263037689914) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999920078253867210) (lf 7453313342881852227592) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277119) (lf 855785088431357984) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074084997) (lf 98965106622504) (lf 7674728336952530599984) (lf 11074084997)) (node (lf 31338833174537) (lf 1026940568519524392) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120437257) (lf 1026932872743518284) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007367) (lf 7305703363693911605260) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695883) (lf 1117009265149542484) (lf 1695883) (lf 1695883)) (node (lf 35737416605737) (lf 819754093060210740) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092566125297862) (lf 123153758945376) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147479) (lf 972868784883023892) (lf 8121147479) (lf 8121147479))) (node (node (lf 5973155863) (lf 9150404801462079504412) (lf 5973155863) (lf 5973155863)) (node (lf 9076653869361651925142) (lf 7896071254737473241142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631495) (lf 6051225685288554807304) (lf 122609976631495) (lf 122609976631495)) (node (lf 3408153) (lf 7674674279463350894614) (lf 3408153) (lf 3408153))) (node (node (lf 4362346525) (lf 1116987273641295912) (lf 4362346525) (lf 4362346525)) (node (lf 35738356228145) (lf 963875879145504832) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826911) (lf 7674737322161552801800) (lf 1826911) (lf 1826911)) (node (lf 3162443) (lf 6789149506826970382372) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4899020805) (lf 136348502523944) (lf 8191237175415384080440) (lf 4899020805)) (node (lf 11611234467) (lf 7084360466799689891884) (lf 11611234467) (lf 11611234467)) (node (lf 14698537163) (lf 981901275455766612) (lf 14698537163) (lf 14698537163)) (node (lf 16040960171) (lf 792716001010696212) (lf 16040960171) (lf 16040960171))) (node (node (lf 3288604689) (lf 1117018060974129252) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 954862082686779444) (lf 3691421747) (lf 3691421747)) (node (lf 114912791199888) (lf 134703730999316) (lf 114912791199888) (lf 114912791199888)) (node (lf 16712130777) (lf 891817184522125332) (lf 16712130777) (lf 16712130777))) (node (node (lf 50031738724379) (lf 1035913683047874588) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639541) (lf 7896161326730020814902) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 936823494652723208) (lf 5973401685) (lf 5973401685)) (node (lf 3178789) (lf 8191327228716233981974) (lf 3178789) (lf 3178789))) (node (node (lf 12013854883) (lf 864791188308672552) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 1026926275673751616) (lf 13624713411) (lf 13624713411)) (node (lf 8265145767599913156766) (lf 828739301008375820) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3408215) (lf 8781478931584518651940) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548899) (lf 3359091) (lf 7674674288259443916838) (lf 548899)) (node (lf 810742502000967812) (lf 1035933474257109032) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1026937276964839618) (lf 117656200593480) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504023779) (lf 7010456379322219577356) (lf 15504023779) (lf 15504023779))) (node (node (lf 80999653353768227677749252) (lf 1008906381418037302) (lf 8191327250706466537534) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 864785694911365164) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886822541) (lf 8486511197877514797142) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584177088541343790) (lf 999883785980035092) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 3556941843) (lf 85769423487004) (lf 3556941843) (lf 3556941843)) (node (lf 101716973740197) (lf 9150548929844295155764) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531272257522515988) (lf 738665108095533064) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3187075) (lf 738672804677025814) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 9150548916650155622428) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454634) (lf 1116992771199991862) (lf 104466155454634) (lf 104466155454634)) (node (lf 136354006221012) (lf 7969741112153366380552) (lf 136354006221012) (lf 136354006221012)) (node (lf 3244337) (lf 882795691481792544) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 810733704162213916) (lf 7305703380186586021930) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 963886874261880872) (lf 127005875298467) (lf 127005875298467)) (node (lf 963883583311200390) (lf 8043735291414593568844) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15369789637) (lf 7010501415318493364236) (lf 15369789637) (lf 15369789637))) (node (node (lf 385035) (lf 123154362794056) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 963864885774172204) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 1026940570264436826) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 855774093314916372) (lf 2023651) (lf 2023651))) (node (node (lf 963870385950048390) (lf 8412526031313100505116) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091751) (lf 1116991672091082804) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 6272568599774962565128) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293453) (lf 7305658333195195957270) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 1116978477951549468) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405487) (lf 963872583295090746) (lf 106115691405487) (lf 106115691405487)) (node (lf 999919527894007962) (lf 8781478916191355863048) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178821) (lf 972878680487821344) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 102263909990440) (lf 8781623053369664536624) (lf 13221798021)) (node (lf 31339370061833) (lf 1035951066443415592) (lf 31339370061833) (lf 31339370061833)) (node (lf 12101460469257547055112) (lf 112158642667596) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040911015) (lf 7453313345080875483148) (lf 16040911015) (lf 16040911015))) (node (node (lf 1433759) (lf 117656804786262) (lf 1433759) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 8412535051706494795828) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62127843418185) (lf 1117018060370149476) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800631) (lf 855780690384781332) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825377289) (lf 7822257242551085383708) (lf 3825377289) (lf 3825377289)) (node (lf 1515577) (lf 864791191529979958) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 7305604282303086018568) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195163) (lf 7305766419586253045782) (lf 3195163) (lf 3195163))) (node (node (lf 87046201075363972919820304) (lf 98960878764072) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115624272048) (lf 918839885556187200) (lf 106115624272048) (lf 106115624272048)) (node (lf 69825364451415) (lf 8191264170624869285896) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342667) (lf 7010528450110397169700) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79174032212100) (lf 1116987274916986924) (lf 7969885253729721565240) (lf 79174032212100)) (node (lf 6862972516324592599178) (lf 810742498443296812) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 9150593983432754987092) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040681643) (lf 891795194289242132) (lf 16040681643) (lf 16040681643))) (node (node (lf 11879456909) (lf 136348770959472) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 7822338320538517733428) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 1103489670912180246) (lf 5839167571) (lf 5839167571)) (node (lf 2007277) (lf 891820483057057812) (lf 2007277) (lf 2007277))) (node (node (lf 85232590957989897410068490) (lf 7822338307344378200092) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288719541) (lf 8043744286519220420662) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120901719) (lf 6272631650169745866760) (lf 8120901719) (lf 8120901719)) (node (lf 3309861) (lf 828746997589868570) (lf 3309861) (lf 3309861))) (node (node (lf 8338730055520019054755) (lf 1008906378532012072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 1116998268758130752) (lf 14161600707) (lf 14161600707)) (node (lf 1004422578034032798) (lf 909804095509004300) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162463) (lf 7969849213937586257956) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 7231979452087373643814) (lf 1204357)) (node (lf 8412526040113556504708) (lf 112155286896680) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839556) (lf 1035951066443415624) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1892579) (lf 7674539165976971395084) (lf 1892579) (lf 1892579))) (node (node (lf 95118293082253) (lf 102263910105146) (lf 7969930297422576746566) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 8265060173910305767468) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132620) (lf 1026938370301657174) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 96760244731924) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704687637) (lf 7895981168451274506268) (lf 5704687637) (lf 5704687637)) (node (lf 134152768102564) (lf 981883683269722164) (lf 134152768102564) (lf 134152768102564)) (node (lf 119311307530437) (lf 855758700151996424) (lf 119311307530437) (lf 119311307530437)) (node (lf 3318163) (lf 855766396733489174) (lf 3318163) (lf 3318163))) (node (node (lf 1279038238836817932) (lf 9150566931048665137180) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855786745484361882) (lf 7527136375461634375738) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909840411) (lf 6789194527430081380360) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424565) (lf 792724797103849504) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 85771235688476) (lf 7305739412282139934768) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1035944469373550632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466157489704943750) (lf 8043744298613848326220) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369543845) (lf 6789149493632830849036) (lf 15369543845) (lf 15369543845))) (node (node (lf 81605370723245044590002182) (lf 9060728904) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 1008900882047959084) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 119855224062042) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 972867685371379732) (lf 1859763) (lf 1859763))) (node (node (lf 1543675913) (lf 810733703289798684) (lf 1543675913) (lf 1543675913)) (node (lf 135802102669463) (lf 7896044233139708969014) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 7231799291609604079624) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244303) (lf 7010555464011580047382) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 918828887084204072) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309487) (lf 1008908579568877626) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853149) (lf 7674701293364533772296) (lf 14832853149) (lf 14832853149)) (node (lf 3211591) (lf 999903577189629984) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 116557292929064) (lf 7674701319752812838968) (lf 188423)) (node (lf 10920724719606218129416) (lf 125351842578472) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 50033081294923) (lf 8412679184486756958292) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805726941351) (lf 7305766414088694906892) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187857) (lf 117657073336406) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 837768494254080052) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553310987325458780586000) (lf 136347898544240) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 855785088431357972) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972959241) (lf 8412580074508629049372) (lf 5972959241) (lf 5972959241)) (node (lf 66524279136309) (lf 1035927976699035702) (lf 66524279136309) (lf 66524279136309)) (node (lf 8191327264458147414166) (lf 8191047997842755108872) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3440925) (lf 7453367393773962166294) (lf 3440925) (lf 3440925))) (node (node (lf 2886000675) (lf 981883680853491752) (lf 2886000675) (lf 2886000675)) (node (lf 12953518256) (lf 8265105220901695832128) (lf 12953518256) (lf 12953518256)) (node (lf 123710025195735) (lf 8781623031379431981064) (lf 123710025195735) (lf 123710025195735)) (node (lf 3342673) (lf 7010555471708161441828) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9664798854) (lf 98965375221812) (lf 7969930289725995352120) (lf 9664798854)) (node (lf 24741897609229) (lf 7084369473998944649260) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 1026937271729553492) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857723052202) (lf 1071939182068416532) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 14027202705) (lf 774704900767809564) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 918833288486420532) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 5534653800828964536328) (lf 14698586323) (lf 14698586323)) (node (lf 8523604031) (lf 909835981346619412) (lf 8523604031) (lf 8523604031))) (node (node (lf 102814874558611) (lf 7896161312436369653788) (lf 102814874558611) (lf 102814874558611)) (node (lf 105565532897460) (lf 963870383332311094) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973385289) (lf 7231862342004387381256) (lf 5973385289) (lf 5973385289)) (node (lf 3260711) (lf 936833390257373210) (lf 3260711) (lf 3260711))) (node (node (lf 55528357437477) (lf 1116992771199516712) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 112157702848584) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 1071933684510261260) (lf 53332689952801) (lf 53332689952801)) (node (lf 3514795) (lf 8191246171619522560036) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 6789194543922755797030) (lf 548869)) (node (lf 99517413499043) (lf 102263037575208) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926090784102505085681668) (lf 116555749425224) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890961617) (lf 7231799293808627335180) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 614411) (lf 837769595577647158) (lf 7305793463174249873470) (lf 614411)) (node (lf 97318390292621) (lf 819749698637578284) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 1117009264277127252) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941677) (lf 792718200033984532) (lf 1941677) (lf 1941677))) (node (node (lf 1812127763) (lf 85766739132444) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 954862084565925940) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 6493884492663606050824) (lf 14430134419) (lf 14430134419)) (node (lf 1040449) (lf 972891874627551252) (lf 1040449) (lf 1040449))) (node (node (lf 6862900449933387776138) (lf 9150539909450900865052) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 8412724203990356328502) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901705) (lf 8781388844198808289288) (lf 8120901705) (lf 8120901705)) (node (lf 3522857) (lf 7010591495007622332442) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597575) (lf 3187075) (lf 7674728331454972461094) (lf 1597575)) (node (lf 56628540153895) (lf 8456306728) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217785703672605851654) (lf 1117018059967332424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 828739301008474124) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 105562176553024) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 8043735273822407524396) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 117656200806486) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 114354578259988) (lf 974899) (lf 974899))) (node (node (lf 3691241495) (lf 6715425576528734748700) (lf 3691241495) (lf 3691241495)) (node (lf 65424633159703) (lf 1026919678603984948) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364932) (lf 972852292208459784) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227913) (lf 999881586956828694) (lf 3227913) (lf 3227913))) (node (node (lf 120956816408716) (lf 9150593952646429409308) (lf 120956816408716) (lf 120956816408716)) (node (lf 69823216705591) (lf 8486367067296275890234) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066907) (lf 7010591485112017682440) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408183) (lf 891809487940616224) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 1008892087766876188) (lf 7674701315354766327856) (lf 2483200005)) (node (lf 22542605918217) (lf 117655261069352) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 981896876469731404) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 7969759128750899150860) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 1008922873824018516) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 1116987273641852972) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 1035951067114553440) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 882796790993436692) (lf 2007253) (lf 2007253))) (node (node (lf 5972959255) (lf 7896026204447548293148) (lf 5972959255) (lf 5972959255)) (node (lf 135801968320663) (lf 864791188845625398) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 8191029983444245594120) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277077) (lf 7010591492808599076886) (lf 3277077) (lf 3277077))) (node (node (lf 12819095703) (lf 1026915279751708712) (lf 12819095703) (lf 12819095703)) (node (lf 864796144030826654) (lf 1116994970625966138) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832803997) (lf 7674728314962298044424) (lf 14832803997) (lf 14832803997)) (node (lf 3408201) (lf 972891874627551264) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1368199) (lf 123154362794024) (lf 7453367412465659838520) (lf 1368199)) (node (lf 10994520702001000833034) (lf 8456634408) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 13893214411) (lf 8412697198885266473044) (lf 13893214411) (lf 13893214411)) (node (lf 1884388) (lf 82465519747092) (lf 1884388) (lf 1884388))) (node (node (lf 2214731785) (lf 1117015861950873696) (lf 2214731785) (lf 2214731785)) (node (lf 105564995960976) (lf 9150449850652492824628) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085556881) (lf 134701180551188) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577650871) (lf 972878680487821332) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330573028833030750216) (lf 963856087936204828) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 4362543157) (lf 918834387058524214) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 855758700152094728) (lf 1777753) (lf 1777753)) (node (lf 3277089) (lf 8191246163922941165590) (lf 3277089) (lf 3277089))) (node (node (lf 12013838499) (lf 1116991671687872552) (lf 12013838499) (lf 12013838499)) (node (lf 5570617411) (lf 8412724209487914467392) (lf 5570617411) (lf 5570617411)) (node (lf 122610245099727) (lf 747674506507747340) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490133) (lf 7305739405685070168100) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 7231952430489609371686) (lf 548875)) (node (lf 125906229502117) (lf 963875879145439272) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 1008923970718318664) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709958062288) (lf 6051225687487578062860) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1663115) (lf 963870385144250422) (lf 7969885257028256448574) (lf 1663115)) (node (lf 97318390243469) (lf 7896071249239915102252) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 981902374027870294) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 891797393312530452) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 1008892084880736284) (lf 12013756563) (lf 12013756563)) (node (lf 11363446580124630417428) (lf 8265105214304626065460) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1744981) (lf 675614712372822024) (lf 1744981) (lf 1744981)) (node (lf 925793) (lf 6051225692985136201750) (lf 925793) (lf 925793))) (node (node (lf 8043618172539877081226) (lf 8412679153700431380508) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 1026920779055136822) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930389) (lf 7231871349203642138632) (lf 136904298930389) (lf 136904298930389)) (node (lf 3457325) (lf 8191210137324945391642) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 9060024331) (lf 8191327237512327004198) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 1026932871938015272) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118211393151171) (lf 136347495825480) (lf 118211393151171) (lf 118211393151171)) (node (lf 1603336999258325028) (lf 936825693675978764) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7527046286980976582794) (lf 117656804573256) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 8265105209906579554348) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 1008926170815397978) (lf 6375989323) (lf 6375989323)) (node (lf 1666396739890462770) (lf 765702099425329172) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118209782145171) (lf 7822230220953321111580) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091763) (lf 1035926878798266420) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106488855) (lf 675614713043927048) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 7969732112650693017622) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 1035913684658733084) (lf 2214846487) (lf 2214846487)) (node (lf 96114251527134608856825886) (lf 918836587021303866) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 999920078253867162) (lf 7674674271766769500168) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3309887) (lf 882806686598234144) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221568645) (lf 98965375057960) (lf 7969876242132420296752) (lf 13221568645)) (node (lf 31339370061861) (lf 119854284357672) (lf 31339370061861) (lf 31339370061861)) (node (lf 48933166948361) (lf 9150611993433217990732) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007335) (lf 7969786150348663422988) (lf 15504007335) (lf 15504007335))) (node (node (lf 1302663) (lf 981902375839809622) (lf 1302663) (lf 1302663)) (node (lf 62125695672361) (lf 7822239241346715402292) (lf 62125695672361) (lf 62125695672361)) (node (lf 1712209) (lf 1117015861346893920) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 999890383049900052) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214764553) (lf 819740902544556060) (lf 2214764553) (lf 2214764553)) (node (lf 9076626847213796245654) (lf 8265006136212335362102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631447) (lf 6125012661583527231496) (lf 122609976631447) (lf 122609976631447)) (node (lf 3490073) (lf 7969822184643240591382) (lf 3490073) (lf 3490073))) (node (node (lf 6509830173) (lf 94566456066088) (lf 6509830173) (lf 6509830173)) (node (lf 35738356162593) (lf 1008911876090298432) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034775) (lf 7969885227341442498568) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195211) (lf 7305658340891777351716) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2751602697) (lf 136348770959400) (lf 8781532985775163473976) (lf 2751602697)) (node (lf 12550774955) (lf 810742495758942252) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 8412724220483030745172) (lf 14698504387) (lf 14698504387)) (node (lf 15906463915) (lf 828744798566531092) (lf 15906463915) (lf 15906463915))) (node (node (lf 5436088337) (lf 1117018061242564708) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 1026919677798449204) (lf 3959857203) (lf 3959857203)) (node (lf 123159329751184) (lf 134704133701652) (lf 123159329751184) (lf 123159329751184)) (node (lf 16712130745) (lf 936853181466918932) (lf 16712130745) (lf 16712130745))) (node (node (lf 50031738740763) (lf 85769423749148) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362543145) (lf 8043735279319965663286) (lf 4362543145) (lf 4362543145)) (node (lf 53332287348809) (lf 972852292208558088) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195173) (lf 738675003700281370) (lf 3195173) (lf 3195173))) (node (node (lf 15235080355) (lf 100060390408232) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 1026926276613275712) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708973726) (lf 855760899175251980) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3424599) (lf 7231979450987862016036) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 7969822193439333613606) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 105560632983592) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 954875284410613892) (lf 1008926169741606984) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1876195) (lf 7231817308207136849932) (lf 1876195) (lf 1876195))) (node (node (lf 81000833945388945089052676) (lf 1026920779659116598) (lf 7674737355146901635140) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 94565516771372) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132676) (lf 1008923971792142422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110621361578709332299202606) (lf 90162369658900) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5704425491) (lf 85770363011100) (lf 5704425491) (lf 5704425491)) (node (lf 1098979476296319140) (lf 963869284760207412) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1531270608053633044) (lf 747672307484491784) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195139) (lf 747680004065984534) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 963856090620674076) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155454618) (lf 100064014762038) (lf 104466155454618) (lf 104466155454618)) (node (lf 136354476007638) (lf 6494019600652427411464) (lf 136354476007638) (lf 136354476007638)) (node (lf 3309873) (lf 909817289648668704) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 819740903416971292) (lf 7969786166841337839658) (lf 1089541)) (node (lf 127005875364007) (lf 981901273039798312) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035941177349128326) (lf 8265096220299510841420) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369789605) (lf 7305649320498383061004) (lf 15369789605) (lf 15369789605))) (node (node (lf 385055) (lf 126452897726536) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 8265123224305089069100) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 1035947768579670106) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 882795691481792532) (lf 2023635) (lf 2023635))) (node (node (lf 963870386419851398) (lf 8486313007608072929308) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015777091735) (lf 837769591081353270) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 6493929528659879837704) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326221) (lf 7969741119849947774998) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 819749693805658152) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405471) (lf 981886980865081402) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305051) (lf 7231979435594699227144) (lf 15101305051) (lf 15101305051)) (node (lf 3195205) (lf 882809985133166624) (lf 3195205) (lf 3195205)))) (node (node (node (lf 882795696314450053) (lf 105562176487464) (lf 7231979461982978293816) (lf 882795696314450053)) (node (lf 10920724719606218145828) (lf 123152819290152) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12101460473106039095304) (lf 1117004866230616140) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16577781959) (lf 7674674273965792755724) (lf 16577781959) (lf 16577781959))) (node (node (lf 1695903) (lf 1117010364392734806) (lf 1695903) (lf 1695903)) (node (lf 91882494582086001678942224) (lf 819754095744565300) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192781) (lf 1117019159479058534) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798679) (lf 882802288551657492) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972860937) (lf 837755301054070812) (lf 5972860937) (lf 5972860937)) (node (lf 35737953558581) (lf 864791192469504054) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068439) (lf 7453178234893030866952) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277083) (lf 7674701301061115166742) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 918833285130780712) (lf 1335331) (lf 1335331)) (node (lf 12953567416) (lf 7896161332227578953792) (lf 12953567416) (lf 12953567416)) (node (lf 105784551419033653416149022) (lf 7969930263337716285448) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178833) (lf 7305676355290286866468) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79174032212100) (lf 819754097288069172) (lf 8191246182614638837816) (lf 79174032212100)) (node (lf 1417261) (lf 9150395803058917769260) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1008922873220038740) (lf 44535388921869) (lf 44535388921869)) (node (lf 15235375275) (lf 936831191234035732) (lf 15235375275) (lf 15235375275))) (node (node (lf 14026940557) (lf 9060728944) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 8043699249423435006004) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 134703462531104) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 909834881834975252) (lf 2007261) (lf 2007261))) (node (node (lf 87421711769747) (lf 8265060165114212745244) (lf 87421711769747) (lf 87421711769747)) (node (lf 136901614297269) (lf 8265105215404137693238) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287332425) (lf 6493992579054663139336) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162407) (lf 855768595756744730) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 1026920777309929512) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 105561572900928) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 936825693675880460) (lf 1843297) (lf 1843297)) (node (lf 3277151) (lf 7969876235535350530084) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 7305766428382346068006) (lf 1335429)) (node (lf 1026919682631049348) (lf 116553870278696) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630279) (lf 123152819290184) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 7969687071156861091852) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479126669) (lf 963872584167505978) (lf 8191327255104513048646) (lf 112710479126669)) (node (lf 1433647) (lf 918828889500385324) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1026938371241181270) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407076245678) (lf 101158828113940) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801187861) (lf 8264916049926136627228) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 8412724202890844700724) (lf 1499191) (lf 1499191)) (node (lf 121510599237829) (lf 882780298318872584) (lf 121510599237829) (lf 121510599237829)) (node (lf 3350935) (lf 882787994900365334) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230797) (lf 981870489130188828) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 7822284280641524072506) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275482) (lf 7231916385199915925512) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3473717) (lf 828753594659684384) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630585349) (lf 954848892238331932) (lf 7674674293757002055728) (lf 4630585349)) (node (lf 1035927981531652230) (lf 116555749425192) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120453701) (lf 8265105227498765598796) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497435301) (lf 7010510422517748121612) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1187979) (lf 963882479503720524) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 1026915280557473836) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 1117012562812010586) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 999889283538255892) (lf 1728691) (lf 1728691))) (node (node (lf 3825393685) (lf 6863008536317934354460) (lf 3825393685) (lf 3825393685)) (node (lf 105015642841255) (lf 8264979114614571089974) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748119) (lf 7305586267904576503816) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260687) (lf 7231916392896497319958) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 954857684640038952) (lf 6375858207) (lf 6375858207)) (node (lf 7084410014100092207262) (lf 1026922978078392378) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101305045) (lf 7969849198544423469064) (lf 15101305045) (lf 15101305045)) (node (lf 3227975) (lf 972885277557686304) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 116557561364520) (lf 7969849224932702535736) (lf 319495)) (node (lf 1400875) (lf 1117018059967332392) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 8486466160781729382484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870067985174806694) (lf 7674701295563557027852) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140957193) (lf 1008926172627337306) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 7822284277342989189172) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901283135817486237712) (lf 134699301371912) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130775) (lf 882806686598234132) (lf 16712130775) (lf 16712130775))) (node (node (lf 5973155873) (lf 864776897878818844) (lf 5973155873) (lf 5973155873)) (node (lf 4362543159) (lf 100063074910262) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571222) (lf 738665108095631368) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3490077) (lf 7674728322658879438870) (lf 3490077) (lf 3490077))) (node (node (lf 3422871587) (lf 1008905279020367912) (lf 3422871587) (lf 3422871587)) (node (lf 1597507) (lf 963875880890449984) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 675616911396077580) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375445) (lf 7305703376888051138596) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9664798852) (lf 954862086377865268) (lf 8191291218610912624696) (lf 9664798852)) (node (lf 26941055082509) (lf 7896026213243641315372) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301387) (lf 1035944470044786772) (lf 121510062301387) (lf 121510062301387)) (node (lf 129757540335786) (lf 84664543035412) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 936845489248239752) (lf 810733698323644444) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282388627) (lf 7896161325630509187124) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 5682227753418909384712) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 936857579513495572) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120407060603027) (lf 8043735265026314502172) (lf 120407060603027) (lf 120407060603027)) (node (lf 1116998273120780468) (lf 963870384271835190) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8120901717) (lf 7305649318299359805448) (lf 8120901717) (lf 8120901717)) (node (lf 3309863) (lf 972862187813208090) (lf 3309863) (lf 3309863))) (node (node (lf 55528894308389) (lf 100064014286888) (lf 55528894308389) (lf 55528894308389)) (node (lf 46734412161093) (lf 1117004865827602504) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 6051207673089068548108) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375461) (lf 7969930278730879074340) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 548871) (lf 3457383) (lf 7305703377987562766374) (lf 548871)) (node (lf 125905692565667) (lf 105557948629032) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681079912863791333380) (lf 1117009263874179144) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 7453160222693544607756) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1155211) (lf 100064618414134) (lf 7674728344649111994430) (lf 1155211)) (node (lf 130304007577771) (lf 7084387488397454164012) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301381) (lf 8265123247394833252438) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 828746997589819412) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403111059) (lf 918820090991149084) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 9150539922645040398388) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569923) (lf 7231754255613330292744) (lf 14698569923) (lf 14698569923)) (node (lf 991345) (lf 999913472794427412) (lf 991345) (lf 991345))) (node (node (lf 8043492070650799079562) (lf 954848891365916700) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814629402) (lf 1008906379606097974) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709622509781) (lf 6272640657369000624136) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195179) (lf 7231952423892539605018) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3219847) (lf 7969876236634862157862) (lf 1204363)) (node (lf 56628540137507) (lf 954875276826345512) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821732469624815622) (lf 125352782102600) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 195719848542276) (lf 855760899175350284) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 6346382602072256233604) (lf 1026926277485690944) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 954857686519414828) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 1117010363788755030) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 118753161642004) (lf 811091) (lf 811091))) (node (node (lf 5838725143) (lf 6862999529118679597084) (lf 5838725143) (lf 5838725143)) (node (lf 93696104730989123407855654) (lf 9150611980239078457396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269854716100) (lf 999873890375335944) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3293449) (lf 6272631657866327261206) (lf 3293449) (lf 3293449))) (node (node (lf 14765236364) (lf 1008892086894460956) (lf 14765236364) (lf 14765236364)) (node (lf 69823216705583) (lf 864793390553235514) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245001371) (lf 7231952413996934955016) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359035) (lf 936845484885409824) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 1116978477548142599) (lf 7969849220534656024624) (lf 4630683653)) (node (lf 31339370061863) (lf 117656200593448) (lf 31339370061863) (lf 31339370061863)) (node (lf 48933166964745) (lf 8412724216084984234060) (lf 48933166964745) (lf 48933166964745)) (node (lf 13208400242012121219110) (lf 6789194529629104635916) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1302667) (lf 1008922874092453972) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 94566456623148) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 1035951068054077536) (lf 16040714439) (lf 16040714439)) (node (lf 2007221) (lf 891803990382395412) (lf 2007221) (lf 2007221))) (node (node (lf 3825393673) (lf 8264961085922410414108) (lf 3825393673) (lf 3825393673)) (node (lf 7010591510958326464662) (lf 7527136373262611120182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 8781325793804024987656) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227927) (lf 7231952421693516349462) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 1035922479140667432) (lf 14966579351) (lf 14966579351)) (node (lf 860289795624386718) (lf 918839882200711232) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832738461) (lf 7969876220142187741192) (lf 14832738461) (lf 14832738461)) (node (lf 3457353) (lf 999917870841004064) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1630343) (lf 125353654517800) (lf 7674728341350577111096) (lf 1630343)) (node (lf 10994520702000933650442) (lf 136347898544168) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120410282221763) (lf 8486484175180238897236) (lf 120410282221763) (lf 120410282221763)) (node (lf 2031846) (lf 738672804676943892) (lf 2031846) (lf 2031846))) (node (node (lf 3288473609) (lf 1117015862219309152) (lf 3288473609) (lf 3288473609)) (node (lf 105564995944592) (lf 864790092957876276) (lf 105564995944592) (lf 105564995944592)) (node (lf 123159329751244) (lf 134702925594644) (lf 123159329751244) (lf 123159329751244)) (node (lf 2039929) (lf 999900278654697492) (lf 2039929) (lf 2039929))) (node (node (lf 10330573028833030733832) (lf 981870486714122268) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 3825639465) (lf 9150503894947532996662) (lf 3825639465) (lf 3825639465)) (node (lf 53332287348821) (lf 882780298318970888) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293473) (lf 7674755344256643710998) (lf 3293473) (lf 3293473))) (node (node (lf 15235063971) (lf 98964502642728) (lf 15235063971) (lf 15235063971)) (node (lf 6644359235) (lf 1008911877164236864) (lf 6644359235) (lf 6644359235)) (node (lf 122610245099679) (lf 765688905285664780) (lf 122610245099679) (lf 122610245099679)) (node (lf 3539285) (lf 7674674287159932289060) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 7305739406784581795878) (lf 286739)) (node (lf 125905692565637) (lf 1008911876090232872) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 117655261069384) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709823844560) (lf 6125012663782550487052) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1155085) (lf 981884783653765174) (lf 7969930293024530235454) (lf 1155085)) (node (lf 130304007577765) (lf 8412580083304722071596) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 981902374967394390) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574823) (lf 936833390257324052) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161240211) (lf 1026906483658653724) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 8486466143189543338036) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48933972254741) (lf 693629111150739464) (lf 48933972254741) (lf 48933972254741)) (node (lf 925761) (lf 7010456384819777716246) (lf 925761) (lf 925761))) (node (node (lf 1286173) (lf 8486466129995403804700) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 1035927977370370102) (lf 105015911211163) (lf 105015911211163)) (node (lf 123159866687700) (lf 7305658325498614562824) (lf 123159866687700) (lf 123159866687700)) (node (lf 3506477) (lf 747687700647411744) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597587) (lf 123154362793995) (lf 6789194546121779052586) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 112157702848552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044291) (lf 8456634440) (lf 127008023044291) (lf 127008023044291)) (node (lf 195719848296484) (lf 972854491231813644) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 7527046286980775231620) (lf 119856096297032) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 8412679162496524402732) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 1008926171754922074) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 792723697592205332) (lf 2007267) (lf 2007267))) (node (node (lf 819742003734659206) (lf 7896017197248293535772) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957927) (lf 1116991671688364084) (lf 101717107957927) (lf 101717107957927)) (node (lf 47834326425623) (lf 6051207670890045292552) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244301) (lf 6789149499130388987926) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 1116978477548830748) (lf 4228128799) (lf 4228128799)) (node (lf 96114251527134608588390430) (lf 7896161328929044070458) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 999920078253801626) (lf 7969822176946659196936) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3350935) (lf 891813885987192864) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 100064618266664) (lf 7969930285327948841008) (lf 11074117765)) (node (lf 26940786647049) (lf 119855223881768) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933703852041) (lf 1035940071998275660) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 7010591487311040937996) (lf 16577847527) (lf 16577847527))) (node (node (lf 1433735) (lf 1008923973335646294) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 7896026217641687826484) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192783) (lf 1117018059967430756) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800679) (lf 792726996127137812) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825475605) (lf 7084387479601361141788) (lf 3825475605) (lf 3825475605)) (node (lf 9076653869361651826838) (lf 8412580088802280210486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 6789095448238279049224) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522841) (lf 8191183113528157863958) (lf 3522841) (lf 3522841))) (node (node (lf 53328528777233) (lf 819754091852234792) (lf 53328528777233) (lf 53328528777233)) (node (lf 35737953509409) (lf 105560633049152) (lf 35737953509409) (lf 35737953509409)) (node (lf 69825498701915) (lf 8191246156226359771144) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244363) (lf 7969741127546529169444) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4899282953) (lf 918828891043889196) (lf 7453376419664914595896) (lf 4899282953)) (node (lf 12550791339) (lf 7822230229749414133804) (lf 12550791339) (lf 12550791339)) (node (lf 8043708269824413548682) (lf 8486511196778003169364) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040878283) (lf 855766396733407252) (lf 16040878283) (lf 16040878283))) (node (node (lf 5436219409) (lf 126452897808486) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 98963563282484) (lf 3959873587) (lf 3959873587)) (node (lf 123159329734800) (lf 134705073340436) (lf 123159329734800) (lf 123159329734800)) (node (lf 16711884985) (lf 972881979022753812) (lf 16711884985) (lf 16711884985))) (node (node (lf 85231410240267290920763402) (lf 1116978477548503068) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120705081) (lf 954863184077553718) (lf 8120705081) (lf 8120705081)) (node (lf 6510288983) (lf 999873890375434248) (lf 6510288983) (lf 6510288983)) (node (lf 3227941) (lf 747682203089240090) (lf 3227941) (lf 3227941))) (node (node (lf 12013887651) (lf 954863182198259752) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 1035933474928508992) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708908190) (lf 882782497342128140) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359067) (lf 7305766427282834440228) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 8191183122324250886182) (lf 1106053)) (node (lf 1026915284114751620) (lf 1116998268757737512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026932878448541828) (lf 119854284357704) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15369789635) (lf 7305604284502109274124) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017446539126980612) (lf 100064618741814) (lf 7969885260326791331908) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 94566456295468) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8117504253868195217548) (lf 9150593984532266614870) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584176538181550126) (lf 91262015504404) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3557007381) (lf 6641602571436743295004) (lf 3557007381) (lf 3557007381)) (node (lf 134152768102578) (lf 8265123228703135580212) (lf 134152768102578) (lf 134152768102578)) (node (lf 1531272257522401300) (lf 792708304429285384) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227907) (lf 792716001010778134) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 8265123215508996046876) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155389082) (lf 1116992771602710582) (lf 104466155389082) (lf 104466155389082)) (node (lf 136354476007636) (lf 7453250292487068925960) (lf 136354476007636) (lf 136354476007636)) (node (lf 3375413) (lf 972867685371379744) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 837755301926486044) (lf 7010591507102250238000) (lf 872488965)) (node (lf 819750800901554310) (lf 1008922871206674472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035945575395639430) (lf 954875278705459276) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 7969732107153134878732) (lf 15906676933) (lf 15906676933))) (node (node (lf 647199) (lf 9060614216) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 981879285223211052) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 1035947769519194202) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 891802890870751252) (lf 2023603) (lf 2023603))) (node (node (lf 7896026205551422750854) (lf 810733702350274588) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505339063) (lf 7527109351664846848054) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 6789077433839769534472) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162383) (lf 6494019608349008805910) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 837764092583575592) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372719) (lf 981886981804605498) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853205) (lf 7305766411889671651336) (lf 14832853205) (lf 14832853205)) (node (lf 3227973) (lf 936853181466918944) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 9060286504) (lf 7305766438277950718008) (lf 1105927)) (node (lf 10920724715757726105608) (lf 1117015860944044072) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12101460473106039078920) (lf 8043744303011894837332) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16577781927) (lf 7969822179145682452492) (lf 16577781927) (lf 16577781927))) (node (node (lf 1695919) (lf 1117010364661170262) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491191824) (lf 819754096684089396) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62128917192777) (lf 126452293828710) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 936845484885409812) (lf 7986798647) (lf 7986798647))) (node (node (lf 5973155861) (lf 7822284264148849655836) (lf 5973155861) (lf 5973155861)) (node (lf 31339772813353) (lf 954863182198407222) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 7674539163777948139528) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293467) (lf 7969849206241004863510) (lf 3293467) (lf 3293467))) (node (node (lf 2617548835) (lf 954862082686615592) (lf 2617548835) (lf 2617548835)) (node (lf 12953567408) (lf 954868681635692608) (lf 12953567408) (lf 12953567408)) (node (lf 105785658228184424664121374) (lf 8191291192222633558024) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211601) (lf 7969759141945038684196) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79174032212100) (lf 819754097556504628) (lf 8781541992974418231352) (lf 79174032212100)) (node (lf 26941055131685) (lf 810742499382820908) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 1026937270790029396) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857723248842) (lf 972859988789870612) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 11879456905) (lf 9329164400) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 918833287546896436) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 1103483074916057126) (lf 6107619411) (lf 6107619411)) (node (lf 1941725) (lf 936856480001851412) (lf 1941725) (lf 1941725))) (node (node (lf 102815008792731) (lf 918820093407363100) (lf 102815008792731) (lf 102815008792731)) (node (lf 136902151184567) (lf 8412679167994082541622) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288981) (lf 6789140484234552836104) (lf 6510288981) (lf 6510288981)) (node (lf 3211559) (lf 882790193923620890) (lf 3211559) (lf 3211559))) (node (node (lf 29140078338083) (lf 1035927976698888232) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161633475) (lf 1116998269160849472) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 972854491231715340) (lf 53332690018385) (lf 53332690018385)) (node (lf 3318163) (lf 8191237164420267802660) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 7674701309857208188966) (lf 1597573)) (node (lf 56627600613411) (lf 123151745351720) (lf 56627600613411) (lf 56627600613411)) (node (lf 56630151028807) (lf 1117015860944044104) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007331) (lf 738667307118886924) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 981886982677020730) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 9150503889449974857772) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898083468) (lf 1035945569556414550) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856716849) (lf 104457765650452) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980840616371454885892) (lf 8412490002516081475612) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638441930791) (lf 1008905280094470196) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406084) (lf 891787497707831304) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3514795) (lf 891795194289324054) (lf 3514795) (lf 3514795))) (node (node (lf 10537353356) (lf 8412724189696705167388) (lf 10537353356) (lf 10537353356)) (node (lf 35738356244535) (lf 7896071256936496496698) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350219) (lf 7305703361494888349704) (lf 122610379350219) (lf 122610379350219)) (node (lf 3506485) (lf 972868784883023904) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409392645) (lf 963856091493089308) (lf 7969822198936891752496) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 116556688949288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 8486466156383682871372) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074083391570215076) (lf 6789167508031340363788) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187975) (lf 112159246647372) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 9150611975841031946284) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 1026943867859796064) (lf 13893198023) (lf 13893198023)) (node (lf 1108019663920054450) (lf 792724797103849492) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5972877333) (lf 7084369465202851627036) (lf 5972877333) (lf 5972877333)) (node (lf 105015642841239) (lf 8412553067204515938358) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110881991) (lf 7453160220494521352200) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293455) (lf 7305703369191469744150) (lf 3293455) (lf 3293455))) (node (node (lf 10671579287) (lf 963864884028997672) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299327662) (lf 1035930177333149754) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101305037) (lf 8191210127429340741640) (lf 15101305037) (lf 15101305037)) (node (lf 3260743) (lf 936857579513495584) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 117656804573224) (lf 8191210153817619808312) (lf 581639)) (node (lf 32438747504683) (lf 125352782102568) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175202411205714526218) (lf 963886876006727764) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16711999717) (lf 7969849200743446724620) (lf 16711999717) (lf 16711999717))) (node (node (lf 2214731789) (lf 1117012563684425818) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 8265006135112823734324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553901350691461298487312) (lf 1103464381204840456) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130743) (lf 891813885987192852) (lf 16712130743) (lf 16712130743))) (node (node (lf 5973155849) (lf 864776898818342940) (lf 5973155849) (lf 5973155849)) (node (lf 3825655849) (lf 100064014434358) (lf 3825655849) (lf 3825655849)) (node (lf 9076770979996205891734) (lf 747672307484590088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178785) (lf 7969876227838769135638) (lf 3178785) (lf 3178785))) (node (node (lf 6644097059) (lf 1026919677798285352) (lf 6644097059) (lf 6644097059)) (node (lf 4765294659) (lf 963875881829974080) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195679) (lf 693631310173995020) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391829) (lf 7969786163542802956324) (lf 3391829) (lf 3391829)))) (node (node (node (lf 106507) (lf 963869285632622644) (lf 8781587028970692018232) (lf 106507)) (node (lf 1351104630041640972) (lf 8043600165833586163756) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323595) (lf 1035944470984310868) (lf 130306155323595) (lf 130306155323595)) (node (lf 130857051963562) (lf 738675003700232212) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1204243) (lf 819740897712603164) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 8043735278220454035508) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 630578716770140168) (lf 14295916691) (lf 14295916691)) (node (lf 1040505) (lf 972886377069330452) (lf 1040505) (lf 1040505))) (node (node (lf 120409073885339) (lf 8412670146501176623132) (lf 120409073885339) (lf 120409073885339)) (node (lf 136351858475188) (lf 8265123229802647207990) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526963769417) (lf 7453223270889304653832) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326247) (lf 6272631660065350516762) (lf 3326247) (lf 3326247))) (node (node (lf 55528894341157) (lf 864793387331960872) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 112158642372680) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025212121) (lf 6272568601973985820684) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391845) (lf 8191291207615796346916) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p30764 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202c3fa476590161d923dac8270f691db6413876c8d5b2054356471790261ab200ac717002946ee1c281b505520eaa88dc05d223505be0d5816ea2af01948ab51b98b8a43ca880c6dd2201437e04590de88df023423740af810e02ba055c08701550c663638318846f019411b423f80ca08fa11dc065047508e60328238847b019411e4273811609ca290c6c50a4110d60338434825f018c097413580c604d209bc063026d01ee030807a8153021c05440a7810e029a056c087015904ce03181328263018c098463f8d8618fa293c6c50a4d148e36285228a3f1b1428f45258d8a149218bc6c7062d0c6e363831a862b1b1c18a46f18d821bc2851c0892145061e0448186830b02240c2418b8112062a21bc067086d10e603384388867019c21950cf8d8e433a866c3f1219946de07c9130a13f019484f416f8102040c0c8816e8c43188401951b58d061be28d9c79d0f1b20443c651b18d160a528d7c021005e10d221dc067087546b62f785f1235714042d847ad8fee1eb23e9c7af0fa51d464128750a35301fc070827d0082024a8cec06523391e1e3c38266a34f131432e473d84fa038488c40bb8e7a02ea039c04900c201ca85dc04b2175469607d84b901b1468e3838cbaa34303ec25d80d8929f1dd404b493d927a0e8c4a7407d809a01f28cfc2b905c91d16405874489bb1a7c26e519d8ca608e28cdc0f3034d46663dc87208e3b0164042871d22fd465e23884eaa32b0f8c231512fa25e02ea88dc2a72235464e07d918ea3231eec3e6c8270f99463e04582b301b11cde02c80bb0e6e20943908071000645da8c6c065056a03628c5c44b09b54626062918781ae0b8a8c2c4bb0be5460e06282e4a2ff128c02c83e322fd460602c917f888a109239dc73b0175448e89180ba8e771cec39280708e831d0405d517d84ea0b8a8bdc0c101a60b8a85ac5fb21691c6602c8718a2f31cdc05d5177843a08aa8bac3a113d145ce1e682d8a2e317ec270512fa25e08b28b7c6fd075d1eae40587aaa24b030406982e485bf09d416f4715802a02ec89287148f171fdc3c5516d81ae13b28b5c063038e150c09847b7902e1eda8b4c1e3052d1f0e3d787c2a2cf0f4417251658dfe25c23bac7750175458e0f182128e731ce405d50b58176138485a8736a2c31bfc6684261870a0982888c5cd198520a603291108f5320a43d4515f8fb61ebc39a515d856a0b9289ec08701e60a3489e471b8e361f6a8adc33307ad456685d83d6a2af0ad411b51558f3a1e0e4088782a22b44540e95111856a44428a9c58b06fd1cfe39f80ba8fbf20a43ef515185da0c2a8a7c2ed070d45361768308a29707041e3514985de0e941c35147897a036288fc063038a447a3c3c0bb224a1e1a8a2c04b00f1450e03080f900f545060ed8645045d1de640b87788e4b205c392474780b602ec3a3812a8f4f20ac3d3513f81aa0f1a396c8270e5944f602780a6a26b020c02e81db226a098c3bb913b904e1e1a897d12f0ef144b602e91348efb06ac0c980bb012a1dd639b88250e551c763e1871b81761c743a047138eea1df4389871b0e421f0489647bd8e7602ea38cc0bb0e6e1cec38987190e421ef4896d12d00e144e640b87bca26f1df43fb87c0a26b076c115513387c614c42155131809642e23a3c747225f205c39d47958e361e52896c00508491d564058754a25707f46485129904a1dd23a9c8270ea51ee641287b8a24f02ec3a99125904e1ce2891d1230e7d445605d91150ebd062604481888ef70f1c15b83da80e703c403947498e92202c3bd51238452448638d877ca23f0cd4097511d856e03cc171421d8efa02ec38d873e842b085400e821c831b02240c6511b83b608a20c6c10703194466169911781761e4488ac8250e6d444e06080c3078d44460f08236a21f019416081e10471443600f8031042544268819108a217013403a510995921c04562510781ee0b8a882c0890319440e37f8707158d0f062628606877f0f0406983bea1e343c43d351018d8a162437850ff83d607b435f50fd813a127a87dc16b03311e664148798a1f31b1c1788316a1ef1b7c36083770de143d61688abca1e71b0427c85890a411e8e41587a2a1e320ac3cb50ef89ea144a3f0c12906511d6e3ad874d903a1f8238fc71f0e9943b603785711a851fbe41587eea1d717040d150e98fba1fa641587e8a1cf045c185479b86161d6c40e879aa1cb13dc2ce50e38db215bc870c1290a6d437e15e8272a1bb170c343840d092913be34185b908d21252273c4e7018a13ba86dc56909e6144286cc01b005e105286bc5530a96044203cc06100f142c61f890b0a1ab202c3a450d3886a434632586550d7d433e179831483cf032c068803283cb07940f386be8ab71b842ad8067097e10d2866c067097e10ca865c6ef0b2d432626480d8a18f16fc24d50c59e1239e42968f008fe720943f950c38b7e127a860c68b0df142fe25d84eca17b19a433286db0de142ee03080f700ed42e60308076a16f1ee485ac8250fa942ce15c869ca163023425f846e8ac3158435a855aa15f180437c50ab811a0fac85550ad897217b603383e9086917a62f680d50bd101d603080f900e942ae23d84b708dd42a610882090065429e2e386f88fff20a43ff50a58b7e1be2851c10f030d428627e84ff0065427e0f482bb047d) (ReplayFast.packedGroup 6 0x16c20d2c08701120692439c0870112067a436c08d0032022c014887304ea21b48ef821690db23e4439886d017a021c00c808b011242e44768e0d1f023c347bf8d4b04f20f440a08f7091db023404581fb23be23b247cc8f9113121ce44c88731e1e23e61d288f89e1f02f40438019011602241f783d11e1e42e47ba81411aa1482e063920aa5b7192435f5209a412239a470c8e1074a223a96cd2d91f09389e04380891c27384c96d8e9f032a389a709ce131ee94b9636386f8a5c71f9428951ab811a02248d552e1a26a0ca296fc6f703454b7636e86f09c37065c0c88e1a9c273a240cb8e12a5b706440c98dec9c5f065471752d99c9e064c7d552d7857607a411c52d3856a4b4a50eca39144e0ffc50e41ef83de07c435f52d581060a7c39f52d383c208e2968c4af07c6191421552cf8c8a10a2966c5b924fd4b2e04284ad0f954b2615681bd0f79375e2fc85fd1bad4b1e19f812ea58b17dc2ec52c383820e3c0c252c18b7e120c37c52bfa15616b428e86050b2d4af6771844b1db94aee2638438a5730acc17152b7897213aa95ac2b305064ace0f1827297ef1c1c37f8c2e97e71c2c5fb87010e0a2fca5fbccdb0e1e2fda385c7070dfe1c2c5fa52a980c64aa292bc50124ad4ac62c39260a3cf014c8f352af88ea11cc6f752ad9bee05246ee52ab8cfe1a0c23752a980ce1582953c59b08b93d7e227844b1ebd4a963aa873101294a8e04582bd01b14a860869104a53f014c019529d8dc61afa04fc2dd0d16027c14b529b853e076413b8262a533035c0628239003a42e294bc69f05b14a560df8107026d4a4e29f9291898a10e220dc4bf08354a3e1c790dea51b0a44173c0f301550b8617380c305c14a2e1d882f907254a262e380a5034d4a1e15b83c6a3e70f6c8f9860ea50b1844314456789e6159c28952838b7a1be2940c5bd0a3d49fe28085aca4fb0af41e2527b8b1249ca93cc58d24e5106e1f884348827104c00f841aa4ef03d405552758d7618fa939c5b709f61482938c2f3073149be3ef87ff0c4e1a9c288526d89f61492935c20d063149a61798318a4cf103429252658dca158a931c4f90a45498627c8520a4bf103431f525da1e2454292dc6150ced49662dc84690b55495e0bf85aca4ab0af41e152538f6a1f5a928c6190c2e00ca927c4cd0c1549361368678a49709b41c9438985da0e228a5c2bd071e452a924c05d0f8244e489087bd001608aa923c01b04253e362dc85b09eb30fa42194f1180a202a20d9cf1103663d62788cf111e1e06ec7c64f11837206d40de8f109eb306dc0da8f58a48b1cb43dd5199884a466403843ab85460f341d552438c3619da920c5c1034d48fe0df8107030948f6345849ca47716948515239818a186c8df523781ee01f291ac1bf025d48ce31d8416a46314042da85db0b5548be1f4855323b948b6071804308f2025a8efc68123bd48ae0c28189021e16aa914c2e301ae13aa913c0f700f5448e040805d055a06d4891522581f60b8a310c6230c41488e2cc85f2a443170c36286f8a43f171437c521d87ea0fcc35f521b8f86108a3c3c08305520e143c3521987da105290bc4b9086945e61489178a42b0bc418a521381f60b92908c4c50875483e25387caa41b0adc171520b804e04ba904c70d11e5481e03181c501b1481607982e4a407071c09752018d0619f28ffc01b2171465615381db010601743de873f0ef21e2c8ca51fd85720b8a8fdc0fb09d547e614786f8a3ef0adc8b351f5876a03628f9c2b7039246828f8c1c9219147be34e861b0cf947b62fe84daa3d70f7c21151e98a5204c28f3c3ed0831479626491bea3c70d0c19f86bea1930b1486451e1898a154c21c51df8c2a19f28eec4c50865476e31a86bea3b311e404a51d78b8614828eac6ef0701474e0188218a3a312e421951cf862608628e6c63b23971bbc33451c98c82199a8e3c031082d47163e587410e421f0c03880050845470e36086f8a38314c409551bf858a1a728dec5290bd546962a18134a32b08a4133831d07060ef28c5c4c70bd946061ef8424a2f3123c055517787d210628b9c63b08310df61e4837c87df1a1414b42d585aa1c3c16943ed87de0fb435f5171836e1f2a8a0c4930df144d63d18796a26717140d1512f8a8e10e2869c77922350d3e3778666868f0d1c35b834e8e7b01fc39e494f80fe253a415c05d22ed209e02e912e8efb037c3be482580ce434a38ec4ab0e391c4e02f87128ab7156c2ae42618106098240ec0e92315205e2539170902b0a8c8b94813810a4652408c05f2281203e256913280ef019c03b480d80ce4692405c4a523011fee153913480e30164038422980ba08a204bc07f012d098e041826282e302040b84173810205ca213c05f084d109602f8424812701fc049445f810a117a211c05f084510ae02f842a8853017c214422f80ba08ba115c05d045508b602e822c8257016c095445d810a1172230c08508c1025603f809484cf020c1334463810a118a132c08304c91fb640e87ec802b205c00a476f902e1dba3a1c8170e851f2e41291788f6320943e547a18f621e823c2c7b10f091d3e3d8874e8fcb1fec3f247c98ff61f223aec7fb0eb9201e40888068f8f20443e348019022200238bc82b0e2d1ebe3d7880e8ff31ebc3fc47db8f5e1f6a3fbc7f710191dce3fb87728feb)) (q (ReplayFast.packedGroup 6 0x18c0ad8f24a5eb3f6c958814925e7019c03180611bb235142968dcea563018c7ed80670ac24ac2978c6df0de1420606880cd25e53d3e06880cd00c64bc497a908102924bcc7a75081a5ea034406692f321014bd697880d1019a018c0a3815f1ed64bce96e85f0a5e30344066806300c24b742f88dd91b62052c6a252ed9a5a052c6b152e98e924ba497692ef9a32050c68652ed80c601840a792eb827234da974c0630e9201846968d11027a358a3a4c74902b205040a68e6c8e931d2474e81471cc91d2609d81531e3104ae117874902554b9e6a081391a453f6e37780d1017e13b47ed4ea98276050475452e39a8a35bc09c8d2690ab21940e88854a563236438188cea4f716ec918c17f0341482e3cc830a914b22cc0e888a4a41305040a68e74a35716ec37c50eb823645443cf87e5113143a647c915090bf1a2c10b484f90be04a442748b5849209147ec4887910e089445a50e7841a0c6a7edc06300c23f6c7a58dad02823ec27edc06300c23f6c6a081431ad53f6e0ac81471e413e063228d9e9eff03447bac0bf09d9159e279856721d2438a2b3c11b0acd3ade00e8236875706bc1d54e7d854220aa713c713045538260df8e058a8e04c26acc5bb034d25fe1ef843f084523de0eb88ed855e08aa474c04d00f1239e3db87ce91c3079c21a48df898e10d246ec2bb050e0b8a46dc48511a30fac23748cd820606540b845a58b4a4412465d0ff046d231e2cd81729187016c0dd873e915f140c1fcc3f90d7d2286153822e913f0db41b289e4913b139430548238f42208c374489b9136045c08d897e913724cc08c8b0091273adc75d852d1ccd223e032823900520362446c4010a2e1f8c3f388010f4218b4354830c91171a8c3528f0e91131704305488583fa0c343ce879f10021f9431486a70a25220637b81a090ff1b942ac487d85ee0c6243dc051015d21e608c889890ef07ec317486d90da38242398e0490db11d423b8f5c90c70b8c1ed485d8b164b7224ec08d0116477c043802b00321a0c24e46ad8fca1ab21c3ce9d1d0e064c6f541a5870e21740d24861a5c61e7a24ec4190939217638386ff11ed214e314885190021e72426c2eb21cd2126175830a908b021c04490ea908316f4958483f9d2a064c6f1483b84f609dc72448319c6609e47ed45eb85c60f5a1c3c8730052009c1bc8303241621241c385eb1062045c43b483180320de405e90b9106120ce2c4883290632144044811710f22134440816b106204a409f813b10fe16246ac4831811234ac037887a8bd7006405e90b9019600ac41a88310bd620cc41f812921da20ea419c6c110890e1e424802700320de40148303017a42e436083532416032c015808b01120e1c41a8837106620c4177830b0f2e1e8c2f58841107e211627c86dd104a157a420c2ef113d17ae42888410196031c2c4858d107620fc2f5884500de04a42e68d4490a3023404485b711d90e1e4288849003203240148237017a42e4905808701120e1c429885d0b1a16f4930889d0252233242ec8a1039a226a1c3c851109200640648029046e02f485c920b010e02244668129070e217473e889b02d6218493d886290bb07340a2814111a21624692438790a2212493c838690a3212400c8379017a42e41a9920b010e0224442887710a22334176830b0f3e1c7c3ae885d10da07340a088930b1a3492436c16700de222242ec565028a49cc0cc816b111d212600c8379017a42e41a9920b010e022441e885d110a20d443b888b05da0c2c3cf87e5119a22bc44c888d011a13d444792311092224a41ec83d0232045c43e483d9066046c41e485d90da032401482372416217441e489f8db204a4465832890bb217405e80192172021c04488cd113604a40a28141039a230c692858b118d21b600c8379019200a411b80bd21720d4c90580c7011602244368837106620c4177830b0f2e1e7c3d187e51136227c68a8d0d06460f1c68d489f85de05040ad88cb06521a8c289489b9d2e3444732832304923a7c1e88e9a90db00641bc80bd21720d4c905886d10f2214c175830b0f3e1c7c3f2889f1135228e451814906463b2a44fc08d010e02244668129113a48c444f84f5115f144c0a281491a21226e4508577039a059c037889a90db006405e90b92416021c044886d070e2334457816b1a1e050473e48af90c6237445781cd00de344246bc1cd1d4d23367318ddd032639921c3d20b06a60de40648029046e0e1c05e80192172162c90580c9018e022c04483c7119a232c73748cd8112228c19188d711c1228e68d81491ddd0e1e177808b0112228c1858797070e232c0948323119a235e0b58e80919739a41c28e6291470224440887f02d604a4731438785de1e8c3d3838702d623343f0c6d90fc121b600c8379019202f485c83532416031c046808910da46ac2d785b10b9613c41e382ef1ee221fc46d830b074a1e7c7378d1b0fca0524289486d8b6a2124436489989e615ac289486d8192031c1e388e9074a389a424c577039a1bbc75341a5a416228c43681a5109205ac46f88990b6a16dc47388cb023215dc0e685971d4d2266451920b10da0694424816b11be22640468089235616bc2d888d70b9613c427d88cb1ee31b64094856b023214dc8748512834b06942e092089e1f144c786c30b11f31e843f348ed89f6) (ReplayFast.packedGroup 6 0x18497d43e783ba077c2588715119e018c03084451a1a14c47b2840d07ce17d486543e780c21ff431d8d1307ce018c68681bb08e2015c26c871b01c633e424888be8e371c6c26f44d989b217623fec07f010a33e42428d208bb301840328d1503ae0f9c0318d0d0376015c3de87410ef21fe42ec8d29105608bc12083231a2e1ff468d4d2981a2033c03086410d1e1a746944f658e2a472c4674f6183ae08a23fec3d10ff93bce3f38e878f420c426ebc59b1d0d23d637f870711e923be4778da9089a418a477c447087e369a467c8cf004a005c47785bf0b7a10546eb806700c23d8468f844d1de53d86223843f1a3923be47788cf03ba172c95480d1017e13a424388ad1baf019c0308d251dfe110477c48ef80ce23bc6eb8eff089e3bf26ebc447088a3c12477c06700c24bf468f48cf83ba172c3048f7f0b964aa44778dd7115a172c954806300c235b46ea8d430bf614c44674dd780c61114223926691df3dfc2e592a900ce375c45688ef2135375e2e592a900ce018c0308d691b9a375c69e852b119d3c960ed882a9d5307fc1888d0b90a218ba674c2a72259206606880bf103123ae86082e291c716fc20a48db8542075c13e894f012e107c3978779045523661208e7c912f34bc44b8d8290bf009400b86c50d861062417c0d1017e1be440cc48909d51ff606780bf05c91df66e884771a1514ce7b281411f8514be03380631ec205047df432589d61a1c33443218d861a1c85341dd83ba077e03380611a3e018c73981411d4507760ee885f03be3dfc2208ce9088e111477b8f05004a005c01183211d723de431d82170a3a430420b432180ca3b24122886483bf0774223844500c6077c7548e7883bf018c0ef92091d49077e03186031cee050475341dd80c2346469381dd03be212c2c58d25088610fc1f38d23064234720efc1dd00c2349c42f80611a32077c221843f1a4634741f383210b0a2392190c06119ba015c01280170bb621048558f7910ae10546888d211a2611c42458f25010a12ac67c877d1a1d077e294806119ba349429c854103be21042ff86031a4621d442b86f883bf01844728f7f1a4612941908325239220bc0ef88e2864b01840768d108643018c0308d0d035a34420efc0611a320f9c0328d1500c6343466e805706420c9469482e925b507760308d2703ba212c45685951a49077603080651a2a018c6868d1901a2015c68881451a4a180c6918875094a10f407686ef07ca1084297853303ba0f9c0ef807f010a020467c8d211a1e169c46d43e780c2019468a80cf017e0ab41508d1b22ce345a0efc1ad0e7e44841f341dd80c2349468c86ef00ca34540eb81df03ba344c3fe88190c7618ac37488ea87cf04a411741dd83be077438b43e591b22352192c7bd227210ac00883e707ca1d1c19292fe8643191415787bd227210ac00883e707ca1d1c192832125ff1ba438b8818a5fb34942218d2291b31bfc46c485f80c217d4454885f25f73dfc69152f98f3a1e0c12b477d80821df297bc6b90d66157a3e4c7c910414bce95886f8a5d319a433386130c7d4ac606780bf0cd21a2417141238542015c39f9121024608a2933cf6902823f12715c7990621217e45480d1017e019c42f84ed1df921ae2e1926090bf22a40128017004611042238ce91efe3bdc78292670a3a21ac20b8e2b10be3ae2715c0651d920914715486b80ca3b24425863b10d5499e2208f7f1dee0194764884b1ef221ae75c824510d533a601280170d8a1b0c20c8ce8a3333d1c0a08faca2e741c484ec44120cd3de6012801722e538ae425886b8e1221aa70bce171ef206547154e17832e064470b48bf8d861be434388bea10318dc37c500780ce018c78f813b1d453f6e24886f89f3f13e47b1c5c324cd22a626b884b11513d3e1f1845c9e4b033401090a7030d33f667e8d1119f235260c98d0e99fb33f467f81951a9133f60cb819119f922ce31b841691531c2447848a5912236a2183c3070c55225600980032331189e308862691231114225906290bf217c37c484b90961bbc38a487580ce21d4443c44508963bca43ac06700c2216e68f843d1a391c56031806125d1048e09281230e29215e01280170c6e1062427c6890df1212e42b884f21ee22a4792884b112222ca425c857109e212c454801700463d3c1bc8219116609147cf48579ec6215a42ac11b0a2d213e4258f631152213c05f80cf1166092445282e51f51213e03188551e4604ec753484b9ec622a40308dd921023f6c42588a51ad9212e03180611a8643dc1bc8875109e212c979885b0236349243ac37921ee01940308d9300c6350c00b8023110e08646c182411b460f446de832310ea07f444a4f6391523c94958806700c23764222909c91df019c03184451ec605047e048a991521bb47a74897828a3572448c65f110e224426b8897044a23ba7e6cfcd049e401a443c65f110d4bd612082451b4522a645692f311513e7e03180611e5a360c0a08f969167019403180611b263cd40a08f9e915b22cc4678581115922ce2b7857111654bce033806309f2157a454c8a90af615dc45948a9918a16044544891912208944714fdb81a2033436e85f09e4b3c947ed92b181a203342f8806301a2033403386dd0abe14042f74f259fb63c940318f6b25624bcc0a08fc69e4b3f6c95892f525e6))) (q (q (ReplayFast.packedGroup 6 0x2396262853f1eb1238e0f0823691b7046c44c48d983fa18a246ac58d0de1234e35a86f0919f0d4c1ed48c9856a08f2462c02d0036086245fc01b005e22f620c886b082d0cbe197823a915b078411d48a98f96003421148a188de477a43ad2ab0cf121c635e834c90df0bcc1ca486581ea02b242fc8951c4d215e0eb82430451212e26481c90bdd20660ed88a08aeb15d47178f7c8ffb16f4290415782ae34323e4c0fb0c19169620184011435043e08785a48f6b018407890c88ee318ec0f182168edf16d427d85ac8edb187c019476b87d247423a2c3e108e611722ecc65111bd15fe156831f104d13667e6824909b114be083911e890b1214297891703fa247a297c1f903f624ca242c8fb121e07fc47e43e5838a0f121bec6b30d5e1ae487f82b5047107763b68776824734940a38e76819b112423c804301c612941ef80cd12fe1eec89c87b50fb210142bb84da819b112423c804301c615ac2b7840524a6136a035c56b0ade15cc639404580f601e4062801f0865008e32288ec802f018c00b804503ba008c0358447017f0534791406b80c6018466f8d43088610fc6a08d3b10321f24066406582a234b200bc06300c201140ee806b002e34b406880bf09da11140318f20802f008c0a6806b008a077401180d1017e018c0308025002e019467d819706fa13a40918d41082a14bc28e81a686fb008c022806300c2019467d819700d60c942978f7f1a810c962e381a680cb0184022806319be01ac38a81dd1efe048c6a0857f090a1bbc9798d352282018403180651a62009400b84170c7634bc120886483bf065c2ec406b808a077401181df00d61104192860500c61be440c814d1e390c96031885f19e501ae0ef806300c2011438a81dd19be01ac2bc42278b3634fa035c81900d5077e022871503ba048c377882f03ba0114091822710dd048e03183e5088211147ae4045804604ec022832500461c5403081390dde0df40ef86030c0a35bc670812283bf008c022813903bd0df6377859501a202fc377859709f214942e184e903bd0116022813900450116192804506fa008a241c4f50a210df642f80d1017e018409d8d6b103215e42764045804604e4022410183ae2362022c1dd088a217c192802302021c5403084830ffa33fc377857f25e616542cb8d610a1a03bc0228f9f064a472c38a404580c201946af82a1017e009400b8417015602a4312863b04ea063c6ae804503ae0904100876b0ee21dbc89487450f2608a408f82d3063a0c141be47fd89061ff40ee482f8c6e19a23fec22710be009400b87fd088a018467f822710be4502241c1dd099a0c9438a884b0a3a120c42b858d10e2217c41748578a3a111401280170dde21d420b863710ad21d62668871a1ba19a2241c483064a1c54425851d10df217c37c4857802e009420b808f10be018431d92f31aba0a6c6b0827d10e213444374483804a005c24188b29097023c42f8025002e105442592c12195212e42b8025002e105426690c72195210e2d381868af3181437c4575832e064470e4325804604ec2ba40cd915a0344066806700c6009400b8561064a105493985ee8aeb008c09f8842864b019c031856110d6172c42583250aea15e4472484380c2008c09c8d6c905f009400b87fda102105a3e4c2270df115fe0128017092215fa2ecc27d012507762ec900703b91766011814d03b912162fa84848aff147420a452f890a210a26cc2451fb912162fd88a888a7065c06f809487cf17149304325918a15fc4644227804a005c2de88e283bb008c030806700c634f409c8d6880af1ba43e48452804703440ee80bf09da008c02b832483bf019c0308d671ad610f46b441238df2172c09141dd80ae008c46781dd03be0f9c2e5860b0df2034405f822687cf181419243e580c6018469d843d1a810c9603088751a45077e0308cdc82471bdc091860a80d7018c0308cdf1a7610f46a086050dde048c37c405780d6233c0ef8057064a18141f2806700c6050473943e580ce33d437c432581a23dd402bc057089601ac29741df83be015c225802301a202fc0339173044f1a0c27541df919e015c225806b0dde14bc091c0d1017e0c9204bc27d012d01ae22080578046018c73881411d41008e46787150dde008c0ee81df01a202fc031805700d611142758e750a620f92035c057004601840ef81dd00c6343429888bd01a202fc03084eb11a6134c6914057802e009401188cf0e2a1bbc20a851b03ba172c03380630ac61b941bf81dd0b96019c03188cf004a005c01184150a36158c35b84170c760c62011c1dd03be233c38a83e70046048c29885f50962018437780571a461ff42458cf91a22037c47a88f111aa17644208f791a25015e46787150dde07740ef83e70046048c29881bb0b7e12c442f806525e6015c06e848b090a3b2476b8f03010a0f8c03540dd8282378202bc85f08e216fc09186ef25e6037401b81bb00ca015c334863b044e01bc0a08e9711b63a52113c1411d35048e2df885f00c620bc73a402387ce07740ef84b10e2a217c467806309b23dfc73a81bb004637d4248914080d70a8412480e700ae1ef40359139024610ac00782270e8d008e42f8f7f0dde11c40118ed725621be428e90ca8047037401b80651d92015c00b802304920a8446d894f1d7209d431d821689b3) (ReplayFast.packedGroup 6 0x17048e153ad8d0a1be29d5c2fd06914ea62dd85aaa74f2e541cf8bc2a74b04242af4bf98dde419a5eac5090b59067626b84d517f1009605280251ce9029636193a2804b1a140bb80250d864e8c13686150d0a19f433c84c317aa02942e382990c7613b424f41778d8646aa012c26d0c2a1a1433e867909860234361846f004a09b43428bd523ea0e5c0bb80d905b60a5c0ce86f8a3eb0ecc8fa53a38d0a4e762e086f897ab026c16e829697972f2c2bd939c9797318c2b88c0897932f242bd8bca97932f542b88bc8979715ac5e5539d8ad6304a54bca970e022a52608d39d0af615ac60853a1990215ac651539f88fe1be2607cc0f0e02304a9cecc610ae2301a9cdcd0b06114e662af92030ab14e5e36486cd17294e563738668a72705fc2d85391818603041e2538f83fe07f44e5538d8b82182254fca9f03fe2be29c5c3e9086d43862e990e0a71313d42798c8ca70f206c37450e189ee43825fec40317f94e160fe89bca70701bc6c1488d823622329c0c70115e14dfe3808b08a6fb30bc3828bce99bb176c66e515fa2be137a9bdcac503fe2cba9bcc8010c5d30c6618870118594dce9b98cbca6ef170430753758c1e123c1925323a6462a9a9b9c70119714dc61bc83d4a6df17040d0536da6a62bc23f6c4f70fd94dae06285f2a6cf4d9c9b4c7050e1e32ea9b3cbe326cb1c045f052318b8248c25fec40117f94d8e1ff8876a6c31bbc7a344e389ca138c06c535f8b8a14821adc35b06c22b4a3b6c6e10d7e187630e876ca6bb05fc1ca535b8062085a572c36f15c9432e8af84da8907432c24147ed8db21fb265fccbf0e061c3466853598e022e1a9abc8f90a294c9699287968fdb04a43f652c583fe4b129aac40308022fea9a9c2eb26a30d6495847ed8fda16729a7c6ad0a291fae05d87f50ba9028e05183248a6f1fac29b533985d60d6499c534d82d206829a5c2eb023615dc44252c5a58a29da9a4c5cf0ba232329a3c1ff04fe46ce8d9831095970d7c56553458a9648ca9a1c7990e95191e11286468fdb1fb429b534183fe4ada99fd0cb0c5d4cf6657870119593c3e17584f51e1d4cee175811b07fa3c325edcbdb0e1e325299cc11b06154cde08d8f0ca66b16042b78c00a66715ec2b58c0ca66303142f8532f8b02301a996c0d509d14cae0858132a653135c0378dd4a64f140c35f53258fde167297dc2eb25f54c8e3808aa8a5f707e497d527d873249f41ca52b182364ac2990c3fd21b54c7e1758328882b00740188414a53b1b0c309929c983f15dc2bd8c1ea63b0c041c945678ba2159a98dc131068d4c6698c8b1b0b9a2c5298cc5d10b9e2c2a848c395072e022c1804fb78112022c1cb45f78bee42442fe8fba8bef17e42fb8fb6a62f3ee484785fb21250c0617f830100654c5630c81f2a6270dec37844d589aa134460b52cf84ba4b3a988c1f906114c3e26384328fdb1fb43f84c898b9e32224e1c1ff1385187e371861f0d7d4c36037816686d31ae435a930c86b70d6c1b489f4a61b08cc32e530b8ba63242984c6bb07251e6e175811706b21e6c0cd530784d20a62429c85306210eee17c83bb07254c1636082f90dbe1afa981c5c1030e0e62980c1ff03fa26e287ec5c721f94bfe3848cc2a5fb046c28952fb86ae0c22979c053083149be201926ea59f05a41cb4f0d9e1a145a964c1011bc94b160fe89cca57b1b7c1bb8348a50b1e744009284a56f0bac184486190c22122958cf0d11b50fe61fb83f8a5570d5c73849c383fa270a954c703133d3306669870319814a5e17c83b10729499e02780a8a4b70c9c89a8848a4af200c40287a10fca0c3c3558514a4a705a493f523b83fa4a1291ad08f211a10f484452338db619728ecc1cd12b5472606a83c4991317446444a1f943e1c445035179990a1c0437f8c80990b320c3838c8498eb31d4638c7010e0631c263acc830e1a31d28b9c5bf1ce933368b98ccd0e021bfc6644ccda2e6332c3838ccca2e71c0c386870919b5459e06a812e963f450458f870116454506381870d166144b600f8218a1e316fc8e150ed8dc2156286ec58b0dba1562865c7e5100543260df8107030d420640d87990fbe0c2c3558512a00f1bbc6b14fcda57a34627e1c12921d93e7e01983011eff141435f4f7d8ba6324a7bcced11d8209047584389871243c48a64f759eea2f643808bd69eeb1c143878c829ee32c243808b049ceb3dc438787111ce93dc67b887030e022f9a7b8cbf50e1a2fa2678c40121b5033e067803299df26bc08e8c8099cf33bc67386fd19e13d967b287010e1e2b9a7b2cb310e0a2b8a7aec6ff0e0e2cc2779ce2f0e021c1c5994cbf99861c0465f4e7599961c145f34e719de6145a717cb310dfe2cba713cea71e0a17ec784483b80a648ca3c3c1b50f0d077e07581de906320ec4184e1d81de4a5a704c05d2591231e25392c48e3b03a438e47b5810e1ed204bc041012d22d612588b4913f06dc463436f86de227a694c4b3259d33fe07191d899eb03ec95b4cf389e63dc2130c2a904c1205e0768816902b03ac40a4ce18956204a408c2ab1021203e02f880e865f07ac197474589461d12421c1c31085114e01f8452893b16fc24e4cdf820e382266ec5bb24ad286e083923492ff03d48bc491f85e60e4a47ac68124b5043e0e1810e86fb19341be48f1838648ea476c64510bd)) (q (ReplayFast.packedGroup 6 0x447c94b83731aa2249c1d3893a92df12dc37c91fb0cda34d413c8d3292cf21042de858d21ee1824a1581511a8522ce0a6876f8d8a16f43b794310c1d20ee26088d08edf23a439e808f248220ec3b785bd116618242c6916512dd22ce0a086031cd2056c73b476f9cf621042de86091a4e163428d876b12ca347c2988d0d27ca343c3b792bf1a42259a41dc08f248216f4362883b2862510a41dc8410ed6037c474808f24821cf41e485bd0bea1b1441d81ab03a61d7c3f98e631a3e3a0c304876f1e0216348558efb095a22ca741c60302b63bfa73dc6031cd239ea739ce69017d398e4748e731cc6180c73d844727b539ee6928e79828a3432739ce691cc534862cd8d209cd321042de8603038e148427f81309cc716f4a19499b83d24672459c59b13361bfc2eb483b8ed6037c03f83c90bea343c7468059088e3a443018e93036212c40e9875f0f9650a441d8e831d111cf60c78193032e50d4a1b88410ed6512c39e94431d22111c746473da89650d4420943f0326065c2de86c50a36180c39e883b0282398a41dc063038a501c098833506820cfc1a183b7004e006c01793d109c618cc20b473d832e4f9439e81b1035a39e239ed3e50ed6063c0cb873d028239e42588e728e7b4f9406f8141038201641e488b30b5611ec25b83eb287a20ec7358e67049e1cf488c82a51cd219cc73d48b3830e1be400d802f091222caa25d43511d2063c0c981970d8a343ca21858d289551362cc8186a89720bc2bc54438b7a510aa24c63b0435511e0f790dea88b0f1c06184eaa88718244788520a88312dc275543f8b7a50fca19d4330c113a1632686be9d070a8c15682a91d0a3a0474180fb11bb237437c543f8d8a16f4a1a84bb07ae50f637c848923f550de2de86c50df250d4a1b84890d0a1c1c5fd8091152950ee06080d509d550e60858136a86f21040cb8193031e23a42de8c310b1a43dc3048521285623c4a1454358b7a183ca19c6c52863163441786f8a84f006ca13542fa31e247c945837ea85b070c0c2542b838e04d2977c14f25dd4fbe9f792eb1a2d50a673181411a1d4bbe3a492eea22f0a9488b8e1ca84f00bc20b5425806200bc18183ec92972524383894aa84704e40a18deaa233020c14f827722314c5e34293ae934325c44b485cf12cd17de2fb9316928f251c4868225134150860f482bb046d507e9fc823d0216034c097541d8db61b74a0dc23d01a604d29f2c10727c9506625f83f10875505e9fd8214a82b49242129413801a004c4155411a8222fa40e6895ea82307440e589a6a81f0ae48c190b2a3db110c8f653ed8d024fb2a06c4b50d2d502e2348f8ca8130b0c11e5407838a04d2905c11b2415501608e88488437014c10d5403898211baa00c6bd0d6e15729ffc68323854ff6282855ea7f70dcc87c521586e6485226ec0ef09b915462a8854b03dd1cee02c873aa7f343fc11d53f789560f8c21153f5820606ac0b841f184e607c433b53f3820e210a8e0c1bb23814fc61ef843f0a1e10129f7c14d028239aa9f6c6150cf11f163ef87c4a7d7050479640e781ce01c29efc17f0d7a0e529e9d0610c8a415a29ac4f30a691c5e1768716a727362c3228da8a49b1a1492641df807e077a70ec2a51c39497e2dd9392a26f1a1c92f47b583921ed204bc0e1012d05f62dd817c91470bfc1c944998276228a24bc4990dee125a116c64525a244dc11653cb85ba0b6c06c459d82d6167287dc2f7062d1d6e27a81190a261d6c87d53c780a2067a996c55f277a1572993d3bf2795033e06480cea5d7053409c8d34a06b13d428a503188224f1a817c4fb09fe44127ebd00b048a36927e9d32d0bdd285e372932686df285c1b793d29fa31d246b192eb1a3127564eb89d307fa27527bfc5db0c11393620584fd0a4939163708f7e9c83022404583989c7f40bc7e8827d1c7d20c641890311c8209f47e94e37811a4f7a5eacbd5206a393413d8fde97ab2f5413b827d1c892f5671b82791fad29e61d183a114f105f60be8bd4a35b46b42d753e985660ae433c53e7856609ca996c0c12659395e7f48e5704fa40fa9f2c1bf02614f8e81b8e4f04fa3f8267fc04319fd4f7637f93dc82a70bcc18b41238246054c09e8d42a7c301bc6e35247805a491a9efc3eb00654f761b5837113cd02fe05f8ea71a4a4f6e0a08e76817f4f6405f8d42a7b304e409d8d6c9f7b3ef46e3814d1df10d361fb846e86930d341a481c502614f5e6d7903f049240529b5c0c126d54f561608238a7a70dac1b889d0a77b131421a417582ea06821aac6d306a905e60bc85aca7674ecc77751758dc64efc35f4b3587422cd2470c3e911c12b961f493c893d74ef48ba89ea916b2b946bb88b51f9509560fc8254a7a30d349e7c10b0d7d4f3606180c107854f2e3728f7ea7930bd417b8032a78f102c43e53bf85f64efa9e2c3310d7d4f0e06a8434a78315249dcc53d0d7d4ea628093a895cb4ee457253bf85fa00ca9dec3a3074a27fa9ddc2c304714cbe2be858318051a8e3518510983f307c9978c7290fb21f418c82f500654ee612782411b154c7e268845696770e841d18b3a86ab0e8c1aa931ea7674ecc7ab53b786ca279a9dacda51db605347d553b3827636f299ac11b1d4d2e762bb933495cb401445a8d9a942f2b941b78367142d2d265ce83a516914ec636f93aaa75f) (ReplayFast.packedGroup 6 0x46b632284b322721de421280130045466607782af0492459622288cca26711ec6f7512b835a06ac6ee8ddf064a4fca88ccddf222f06ac6f04fb3838a04d40978543003637dc22184471bea01d467c4f199bc206ac50d8dde8d2b0ac42548433086a14a42a985470c8237e46fb86fd037a1a5446387f51011307e32283df096610aa5dfd25d229d2ef632792da9747026c0d34b4f969e371c2229098969f10f42208dd4870f307c2c2932e85ab0b541c34927924e2efc1cf8b9096832e345f6839f17792cfe59f8b4f074a2e8a59fc3a307422cfa544c92707460e845a04a87951229ec54383a515252a2653c8a85073e2a225d0cba11ada3ecc0a38f2297434bb40a4815f1e312d365a683a5174139960a4815502b63992794c0c1217137f66fe827b04ee38026fecdfd04f23ca27c6c5570d7d3dde7bb89190236245a7bbc117023229ba0bcc5bb02f13dce8cc8159028e3c72781d2af1ded11de7b98f0308ee37d27b9c47908e637ca780c4a50bfa110c2704efb803e10d2751c31d10213a4e96b92d305310046008842293030e640e08392926b260408d89349d23046c08c893a9d1b1afc1c5867c967b0e841d18b3c9d173a2c0e881cd12053a2e50781cb121939ee2f78e7b01b12f66086818492cb2f644bd857b12c92f662b8856b12c52cd61d18b3497632dc45d8839f17b12ece5d98b7d073e2f7a744c9d1260228423a4c7491fa24bbc688813d1a592f365e68bd10e2230825e6c7050e062f32741c01d006210623b5c4f50232144a2bac5750ed53a060438089226539fe00c8029043139ee06580c7011a02248d64e7384f609e47574e63a3de19ea714cfab02823d12710c6d902524b8270bc0870116385c14b483f907e39fa70fce1f1eda065474a4e17810e006404580290d1208641494d95832a38826a4d155229934166a48d108f5b385c3d64d039a06365468082771a09365613c827b1ae917c62f885b50b6135ce045808924e1340e6818d7304fa3652712d2f906193856018802f060534d63098d349c2300bc2838f8d285a16aa707c08b011a477a6e9c0f301512c761c886be95731b0c360866894e3277458e81fb14e1294602991d30831270e4e18ab903f229426e8d12b148536e635483089b3305fc94b4481890203d4a204d9784da4a2a639c2a104551ece3dc87b2934b122c7884985934a04746394939930a046c49c4d87823a2432023c04727e1356e07791169aaf1b8c1a84d558d0a186c33c4d5184da09c410b4d4d8b864ffa323c6d70c8d09568aa82549a971b1490f4d478cba34bc19e86be9a7f08dc0f583149a6b508432e4d338a7e4332697c2c1119534ae00e91c69a43112c8264d0f8b86103428f4d0da64e00ca5d2c4c90982490a5a8c50106992b4e11282ef064d2a062fd81d294d31b844e5c53d119525be2da85c1030d239e37b82968e7b0f8422f88e7080d0b564b7873d032a3dca070c27d01c21de43c982d493631714292496f832e1cf24b3c1970322383a493cbf1174a0e945a848ed858208da466c4b311d922ce25c8438908f211c0ca81911c51211e70a81971eed1eb63b18df08e871d0c6f2476f803e42e23b5cdf71d22064c75347679d16064c75047639d46064c74647439d02064c74b473d9c4a064470844df94ba27940ff89ca88b707e40fd8b26875f0ebc56981f915010ebe0fe81fb14d10e9e3b987328437086c1d38145028636ba1d3c21b1a6e05746a1425f84be056c0a08f4284bf097c69a4227844e056c9f5425f828a368a113cd83028a34ba10dc15b02b205047a6416f8056105a08fc6ff0e0e26c2089c1ef04e5024e47485bd0ede0544049860f1ce61822049c76f029e037c474873d011e490401f85f5079204e44598967108201fc36281130c06239408f93e5285645ac94b802d02de06ac0e987610ece1d7c3a9872d0f5a4fd404a80930b3211c413a883b043636b423a8daa84370c7403f83350672089c6e88dbb08b6086a113c07f08ea37246dc84a5043746ec10d87cb075e1bfc423421b853a0ab41398d8682df354c6a78d5700be129419a83391aa235340d782ad2229047e0a780df011e0f242fa8d411a7a3f44252811f035e06ac69c8d2b07a2022407e92eb02de34fc23a84530e6a1f6c26d84df002e1a7c8f88d4682df4b0426085a711a1047e01f80df03a61d843a9872d012a11c423a8d3f098223442cc85a7119a34aa089c51b0ede053c06f88e90e7a023c920803f0bea0f2409c88b312ce210403f85bd0d8a182c3b581131a8a34f47e881b100be12c40e987610ebe1d4c39687cb012a024c238811f1a5625bc0b78d3303ee34e415882a31a8e4fbc25e943c83ef07041c7922a82df0aa413c8d3907a24fba08fcd4502d24fd495f8226822721042de860b0ed6146c3b7814f01be23a439e803f0bea0f2409c88b312ce01fc36293e5257e044c0d581d30ec21d7c3a9872d27ea05bc04a809303ee086c02f87cb023e36ac2cd8db08437373c2cd8dc883ef116c6e984b11b91047e13a8383053a097c08f8d990b36365a08fc273005a07bc19d81328227037c474884127ca1dbc0a788b3007e023c920873d00fe0f242de85f50d8a14346ad8d531a9e35540d8805f07c6074c3b187610ebe1d0c39692cb012609d40898015023e07540fb83051a96086c31e86f882274f9407f81130266)))) (q (q (q (ReplayFast.packedGroup 6 0x1f2c3a090d50e421f0c1d487190c8a379496988c91bc60c7401d807128963774298801123811c6604182ab09660ea402f94690e7e44843a087c3088a02cc38c945b08523774294944b1bca3a8c09a43a980be51a439f91210e821f0c22280b30c821c64405945b0852004c6ee8529026204d417e810b063a4a7c94e822f1bc623146f2833921f109961e88de102b237aa080c2b505c609d4346837d094a107467184c1020237cc8bf87bb0f8244ec3e687f71396195c5348de70556338438e869704ca0e0c1d4816d1bda377c0878d4694d30ad413a84c11be645fc3dd913b13960a1c5d249cba5ae08e43c3cde703aa098e1558262820351a40598641020233e422287871bca0ad496992d71192223c11c82e505c6378c6f384c903aa09d401d8dfb1d260aac34482630cc61e241bb87251bd609440384787820233e432084a528d2017c05986451bf6132415c91e51bda196c8c780d91bce02240ed87871bbd196e0319466820302cc6f093db0e8a37cc260918d264e379415c86451bf503766f080eb24ba4a4c8a28de28167272c05980dd1bea47346f880d5089637bc2f6865114d237ea059c0dd1bea02cc2518df3094e37e48e68df1020234cc6fb410181ba37d405984a71bf2071ca378ddc816703746fa94692396518467c80b301ba37d4a34865b1bca06a40609131244e378c0808de8816703746fa9469239a37c432d8de501aa021404080b31be6377c1f881bf038237746f6812b0a5210caa30cde128c202046ef81bf28d9518632d8de528c247346f88a691bf6194406e8df528d2472c32d8de503521cdc1258deb28d70d3ca2e546981da37828e5c641239633e48e68df101aa03043b78434a39719048e68df101ba37d432d8de500ba06a406a9469086a106c1ee83e91be637bc04292af007a51743de873b0f6e092c2038deb0c4a472aa34c65b1bca51861569460a8cb17b46f751cd8cb63794a358ddd038a37b415681a9037e377c04080dd1bea3784076805d28d233e422284a50f7a44e4a3291cd0c8a51cc6fd51cd90be1094122824b07be378c6f591cd1bdd51ce06a80d3265d51c601e8deea3d710f48f5546f828a37821d6c4b1075a37c206ec9cb01ba5186a378dec875b12d42568dfb1be60fc42ec40dd81ba37746f080e5037e377c04081c71bf2196c6f282ad00ba06a406a80c119c629a4a2e81591bf637ac27686ef0bea51846f884b101761f2c3b287ab0fea1e44a388de9049220541e681d30e020eb40b585d6a8e350ec06a80c109da47f43458578a44b0a0c912546f838a519ea368de0a89f03ac6f0465b8cb6272ea348cf88cb7519c6f080d319c629a4a2e81591bf637ac19c823d289e196c4e55467a8d2519c6fd8a6919f1519ea3380c1003a42e46f08cf928db05046ee49b79bce378c6f4829304ee26daa35d43d28d3030403d546781a64672a32cdf71bc203040ad946380f633e2534ca6928bb37dc897c15b1bc129a66f080d319c605040ac8ddd1bd644bc6f28339047a29a4a27512f81aa51740a08ddd01ca06a402c81c51bda0ac40df8ddf01021cfc3fb81c71bf21bf4897940ca8c3151c7ac84330b2a164c1f9945f8b7a1492897c6410c8a44bc6f8545d896a51746fc81c72559517625984b5095e37c46fc8d331be5516e2988428a8b30a0c1715457a17233e2a2ac4c70875514e0e28136a8a313046fc544f846e00b4099544b856a4b4c11e929f1bc546ee25183e108bd1d1e0ae8dea8d2b37ec34f84a901de190414e80d70a521a546ee805b037204ac6f282bb1bce46ec96a412b8372016c19180090f7a1d1c3bc800f045d0026004800b02551a5621786949cfb020c0ed81011cfa378c1249443a26233e2a20d2ad19f150fe6ee83411bd94f3e08493ce83b307641538245045550f606e8cf8a86f0504a1ac12f1bb950ce2948531243d50c60d88de0a853154c6fc50b5894e42d29fac1c90ce617c62f885f2a7e705146fb53f1a44e37a29f5c659253210d29edc019017a42e2997c6410d394c9e03080f701b14bbe199834125db508c6ee52eb888a111c6fa86031bed4b860d782a30f954b6e6ef838303094b2604182a90f79464e15082a71bd2464c6f3529f84a209146f583391bc90fb61f6929ea583057c9604745a57e1d1292ec1a9035a06ac6ee8ddf0a86041c098474581da0f8c02f84a3010a489c6f4899b0e8a1f3c3ec87bd035e06c40d681ab1bda37e46ee8ddf020e497478092c1a2d637da92ec4a30d3e37ec2318599219249044254817838e04c23a2c4a307c644e4212864101da017c042899b0e8a37e40d885fb0f961f5440b925d0d3e030c062869d1bf51d1689c93f70a521d140d681ab1bba4f946ef47459336017c04284a301da1ce43e687cb0faa44e43a280ed094637dc8f691bd91d24aba3a2c4a3010a45146f192931be24b042fa88e900f637bc06080c5087a1d149fb859923794a4e94986410cb24b22960c4a30faa23a46f792af087a136a4cdc29d053e0a841528de71bca266c6fd52bf887a49c64748dee80fb0a84252805f01de031426484c31bf237cc0428de1036217ec3e587d524ba10f403e8deea4bb129426d807d255d07860f481e10d0a0a6290fc1371bb947be1c183c681d303a40384f2581063c928e9c2410492378c67c91c7236e37d28e3d199228a33e28ddc7f70d21) (ReplayFast.packedGroup 6 0x27fa0e7c109021600b419c8671047502e667182531bd60ce411d86571d0901de01080c323fd01d601080c3003601d412491d319f201dc6f84075a89e01d46fc84b5036a01740838ddf010202d43de91390e7e448405980b91be21914011882700260c742158529026902e601080d7021604240178ce3104902c639b873b0c8200f4a324075805e01d425484b31bea02e46f8407580ba513c0da8021020e377c040810b021202d4017801b0e7e1e5489080b11bda073c67c8de1102a1a7c03a8df4839f06d402e81071bbe020405a87bd0042035c01780b3039e37c432291ad104e111c18e91a51bed073e2a984328163035c15e8de703b6008c0588df0836b041c88c40b199c6154c868843a804337840588df1039e37ec0178021096a12a46fc8df50173154c8e84021820e377c0d581b5016237c401780210c8210d2010c0b91bca02d40138021016606d406c80db016237c42f88df30fea042c084802f19c63c946f386750d7e155c32a843a8163073c6fd87f5004e008405981b501b2036c0588ded0172379402e81071bbe020405a80ff0c8a12cc6f081ab01761cfc4098827249220ac3aa87f71bf20c74009842b0d2e174c8f781728be3073c6fd84af004e008405981b501b2036c0588ded0172379402e81071bbe020408480b501fe215c6f885f1025a435c1e38df9070606dc893889e8be3215c6f881cf1bf612bc22c87f5004e008405981b501b2036c0588ded017237940838ddf021602d407f802f0876190440485f11bf1215e0e78dfb0172379432287f5004e008405981b501b2036c0588ded017237940838ddf016a03fc25588091bf2445c409c081104e505418e8fb29013017404081b7104e02ec18e875523951fd60da810b021200bc67187f5104a37c23fac027004202cc0da80d9016237b405c8de5039e37ec8e98de9264e33e41258deb066a0f449c841cf8212042c0da8ce3177a1a720dac1b5039e33e4337c0e51bc1073e6f080eb27e106d60838ddf222e128406280b11bda02e46f2805d020e377c04080b500361cfc3de8741224244e43e981b51bf6073c25f84b71be237d4322866f00260f7c0118def23a637a491b82e504ca33e2337c0c51016515a0e7c1071bbe020405a84a10172379402e87410fa606d46f98dfb0942020405a805d0e821f4c3de91390e7e1fdc47a81cf0b3637e426284bb1be237d432283e30d221094269845e839f1284017801b08c611841f08471082e37ba0dac4a1098e13242618df11bf21fd46f940b18172379402e81071bbe020405a81b50162073c33784a1098e132426187411be237e46f987d30feb166c409466f8162042c0848ce3177a1a74058457fa8aa19bc7c6422f8aa651520e7c021004e02cc06d946901b212f46fa40b1820e377c0da80b91bca02d407f8021004e02cc6fd822f01b651a406c8df5097212ec6f88df90c8a1bf40588809281902c6a348df5097637e425b8df30b3602c43aa87f502e2175c0e78de0845f37ec0838ddf036a02e46f2805d010202d41a2919d01761ef43fa9139045e14a42bf8df10c8a307c694842b1bde004c41588e900de33e22bfc529020e377c0da802f0aa6151c6fc8df70dfa231c90b8df4845f041c6ef8081016a06d405c8de500ba467439f87f7005e08bc6fc857f0c8a10dc6f8457f8dfa02d4a06422f8172379402e81071bbe020405a81b5233a1cfc890802f242237c4322822f1bd60c7c2bf885723a6092c6f18de9217633e2117d42b01723794322805d020e377c04080b5036a1cfc890810b0212006c671831d0676206411788270d7e379c0eb91d31bc637a430a8d51256946760848107096a12cc2578df91be237cc86b9418868b02cc1a286e10dc604d21a2c10b0212338c1a1c61b0d7d02e6085810919c602e41a286bf0c360d0a338cce3016604d43708e84868700b411c40b9805a08da05ac0b5053a00b411b80b5017237ec1588ded25de3782088c445257e33e205cc0b5053a00b48ce40b59bca0a9c6f382ad1bda47341c7802f004e008400d830106860abc6fd802d0166338c33880b51bf202e42828f9f0aaa044205cd3f50a1217ca05acde5054e379c1578dfb0ce637cc1568ded239a0e3c6ef8383068600846f091931bea02e405a80ff0bf6166c44f87590fa61fe423184610baa0f8c95785291eb237c2912c15b1bed47366f282a11bd202cc013829d06860ab46f6802101b20a9c6f3802d21be0b7492a43439bca0a9c6f382a11bd20ab46f682af1bf60a740598ce3239a0f1c1e182fd1bc20f4433893d106864bb28e6c2af1bf6130c6f984c71be20f8c2648df9054e379c1568ded017203fc1c1838f1bbe166c44f87590fa6118a8c9c2af1bf602cc25e919287cb0a74059852f066a447c6ef813501fe14a42a38df1088a0f946f993f70f761d4c8e5d1ef113d0f9619a829d239637a41e883e4a3970a9414f8dfb0ce6379a8e0c1bd1e320cd46f65147816604c2891c1311bb907a60f681e9006210d425f867ea16b06c485a50d59bca194c96b4ea389520ac43de4e939bda06bc6f04ce180ba076c041946904960c7c891911b1bbe1de470492c91bf206e46ee810725812e96159922481cf09240734a69828e37724e5c5290b3217521a7c641069d1c6615c9146875309048db8de2802350c422294690966017c15580830176)) (q (ReplayFast.packedGroup 6 0xf3e12281d7007603a410087730e4d00ae32086650166106c01583cf098e37ea1e7c68d11e900ae033802b01b10d3e32080b300c237ec3228df109722034015c02b086907a6004864f19f1057687f8238822350a46ee40dda1724a6477d407da8a237ca004c0091bf601f46f885d9003e01e203ec0091bf6489c6f4899b228637d4a348de102ba37740d6805b094a05146fb942311d245146f78de3087a01f43de9139069e0cca03ec08310b2379c12090d48013489c6f48de102ba377400493f31be2450c6fa81111bca474c03e4009a28637d4254868d244e37a44cd94691bc205746ee81ad079e07a46f280dd010602140408de71be6377c866841b0a521904004812b1bda0c748a540dda28637d425492271bd205746ee86711bf251bc06e8df68ce3450c6fa9469095205746ee805b244e37a44cd8de1035a1d043fc869f0bf61c6c23886711be643344e590b08ce3450c8de8df483d3338c32c93eb25320cbc0f483f50872285c11d43cf9bc24bb40aec15d228637d20aec3ab1bc200840598ce302ba06c40d781ab1bf237b46ef85530aaa37c43a28df3098244ac2d3846f220a0e3445743ab8042451a0aed3f1004202cc67183ab1be20f3c6f58de1004202cc098854702ba37da1e7c07b008a04bc03c80c50a9e0cc400f8824875749c4252805f13363784a348021016610f41ef83cf228a45ac0988de31bf214a42fd8423075644e46f587bd049a21621e7c3df087a3784252899b28d237dc2fe87470757017c6f08021016604c4097911f0a520c746f68423079a1efc89c87650f561ef40e983ab0102063c96d4333894a10f48c04111894a489c03d8079022237a4061801d0f820a9434f82390fee1904348407d9be21a7c15284a500fa37948e386451bc623dc3bf87af0d2101f603e879322720446252807b11d201e40618def003a10f41ef82390c82109203ec69f1bc2387440a83c9079e37b46f5833323a901c66f880c51bca01c46f1807d1bf64664a3140718542017ca3484a1018a008405991c71bf6130c2648df31bf202141f1811128621cfc3e587bd22421c8489c842328660c74038944280fb0a842618df3099237e4088808528d2128403e8cf9007650c439d466f837606f4a1f464f804202cc6f094370c9305646f5833928d9155e2b28021255a057c88f8dea816b0a8401080b30e4a1de405a92ad0a930c7409743cb888e11346f890ad1bdd0c7e30a863e853b04c4097853d0a924f12030c29d01f233e40308de1004202cc671831f0c92193c1e58df7028250dc6ee8331277204c21e5c29d01f20ea218fc29d01f233e4a358060853b12f4059829d0cde37a4150831f00c23784a2784bd004202cc1e58df70dde13b433386030c8219446fc8df1075a06c40e785290a62448a1e5c07b075344bc67c431f897a02cc38c8de504920ea467c429d8e323792030c66f00c203e46f5867119f101866f58de9097a02cc0308df7053a155c06c808b1bce0c7c6f286530d390c7e6f582471bee0a7425e83cb063e0f3c6f043cba65e33a218fc2470542513c33a429da89e0a7416282bf058637b46f38de5063e0f2c123911b0ceb1de43c982d304ee378c8db815f19f115fe1f485d880c312f427684eb1bd2513c05986031bf237841d681b10e46379402e82470cea1904030857f058a0afc6f68de7063e434c964457f8afe0362030c06100c629a467c472381661c661618653111d19d6a2780b31cfa05646f38cf901160afc03080d88cdf12f467180fb057213ac2f8866e8ce305646f0466f81f623aa2f8c4eb0b7e13b22bfce0f093a1634330455780c2018ca2044b5863a0d049098ded079245ba20fc021016647a21a2d1051bbd0aee07d871884c306b46f040218036008403c8cf8845f19148e981cfa492504c21541b5a3ca37e205cd17f1be501de6f692a31bcd0086010946680e301dc03840b58492039c03bc003045101d629f92ac80db131425f8df90b3637ca010c0b501fe00bc67181070212042c6ef8081004206d40368dfb05720b1415f82c31bd237b46f38de5289e0e1402e834500ea37c41178df90afe37cc44f84ad224d01d6010806d1bf60b0c6f28075057e379c00d80c3057237a403b911b063a02cc09a802100da37ec1618de5057e379c0ed80b50036030c15c8de900ee01740838ddf058a37b41c2944f02120e6c0da8081021603fc0168ce3136e02e40b987570eaa1e2c05d8261096209d46fc82170aaa476a05cc01b0042030c0368dfb0586379415c8de900ee0afc6f3807503b602d411590b919f20174a2781b5020e377c040859901721c8c39c84ab094a107c6f98df501ce42aca3840b9804201b46fd82c5020e0afc6ef8ded1bce0e1416180b880ef0924a2b4075804201b46fd82c31bca041c6ef82c51bda0afc6f3838503b602d403b877680db06d401081071bbe02040858109016a338c03a8de9056a073c036922719f20aec8688df08577379402e84b30cde1ce2036c1cf0eee008403a8de9056a379402e81071bbe0acc6f381db036a020405a919d0e720aec6f88023244e01b467c42bb8042035c8d741cf820e377c01080751bd20adc6f682b31bce0e1415a80b99bca076c05a8077a276099a03ac1071bbe008403a8de5058237b415d8de7070a01dc67c802d0212042c05c839b058e073c6f583cb07b2) (ReplayFast.packedGroup 6 0x2346ef8df3036e0f8c6fc916b016a1e243e7826702da118a0dac1bb036904060f48de503b6020c252800919f2111400882a10492513c02c802101661ef48e287790a5208a4094912281a307a46f281db010612940048cf9088a00441508249289e016401080b302021ef48e287790a5203441144101894a002467c8445002207a46f282a10492008405981b91bba0404114877f22521c840738005026214a490d410183720ac203ec6491bc100ae029863b239e0fb2008c00919f20044011c64f1bc9004603e8df51bd2004403380b30402008c25484a31bf637cc15c808d01b1008e13182010046379c1538083001233e4080824b1bd601f46fa94691bd20044033802b00b202cc3de877910320c740ec8dfb0572467c06c81a507a23eda155cded04cb0c8ca1a41d99bd200ac0118de7054e01f46fa9469001233e402c826301061ef43bc88190e7e1e2c3a087af03b6076415b869704ce0e946f64263801233e4080824b1bd637a48fb8e928403008c6f381db054e002467c8101049637ac03e8df528d237a4008805901ae128426284c71bf237ec0ec91c1037637720ecc0830e7e1e2c8be82628047002467c8101048a008c6f1410180fa37d4a348de90022019c01580b3020237ac0ec918f0046128426284bf098e378c6fc8df31bf6075c04288f7055e4484132882a83b304046f5807d1bea51a46f4801100ce00ac0048cf900b202cc6f38083054e33a43bc912103b2080406c84a1098a1cfc6fc8265a382230c6ee4201811a08020eccde7010651a40048cf900b20ae415b8dfb1bda3a4c751410180fa37d46f4801100ce00ac0048cf9016604046f180231bce33a43bb913b03b209946f9808d01b20ae415b8dfb1bda12a467042658202378c0118de71bd200ac67487772276076403e8df50022019c0048cf9016611642518ce11bda0adc06c820190d2192c328867e83b3076c03e8df51bd200440048cf901ae12842638ce11bf637b4131826505bd008e0118de8820301f46fa8de90022019c015800919f202cc08087212252076447b8de71bf6131c8c74101801233e401d8021016603a42278147069e37da03ecde90166004425c810100fa3792080c2b50cb2223a03ec0110972338c0f080611bf602cc033918f1bce0aac2f88cf508e200ac0ed82e3056e04046f6847f091237cc6f784af07c2117c3e787d10ef21e2c3fb881904ce0e9434b4011805637c4008807d00c237ec27585f1040211c4259800919f2040423f84891be637bc220845f23221092100c3e307be37cc05c8dee83c313ac2f890c0817311ec275407d802237c401580b31bea01f46f980b91bce022c8c7918d1bca0f3c0318ddd001233e4130871d055a37b41e88714817337c4015800919f237d403e8df322fe1f0489081e104023794153881901721c74158c31d1e323772100c25d00fa0044059837d0e3219fa0f0c07d1be637c46fa81e122ba37920f0c02b001233e48bf87bb2276076c153871d233e37ec7498263056e0b7a03ecdf11bea12940048cf9088a51a4008802b00b20084059808d231a379403e83cf1bce0b948cf82b71bf637b474992c922721de421488110a52034618e8323243d01f600880b3011a46346f28df1001233e403e8dfb0572196c06c40b9894a002467c844528d20164153885f049637ac1e88ded1d260c8c9648779103101f6252800919f251a402c802101660abc10082450496378c6f583d11bc237b40d780231bce4b243bc8811063a50da011c2b328b100466f880d700460b948c384a10056002467c81e11bca378407280d11bea00446fd84c9098602e46fc8df32272021470481591bda0f446f54011801233e41578201048a092c6f18deb05060f446f38e9300221c7403e40d1801233e46f080e50942035c06880cb00b200840598061234212dc8c98dfb1bf237cc0d880850f7a44e4968880f0a52448a100c00919f251a48b240b9801233e403084c3017237d20f0d1870dee08040f08de084035084414829883c300243248cf88047035c01182e3001233e4080828f1bc609146f28de10c9207848ab410199c61be2011c02b1be2002467c8ce3040237d401191fd098637cc8bf87c30e52133401d91f91bc5008e2508df1001233e401582011bea51a42228713112a338c6fd80231bca04046f984c11bf2004446e8de6820312846f8802b001233e41008df5088a51a444a87131bf6008c6f284590202132a100c02b0942035c06880cb001233e40598061234212dc6fd82e31bf237cc100803d007637bc6f1863b051e470c334420184ea0ac46f282011bc62e943fd8de6840323dc0ee820085630f8c0048cf9083e10ac3dd87bf22761eac25a82b128cd12d68ab94210f0d0ac633784b506820ac46f6441f8a62107a100c27511ee075c3bb820122761894334826323860a1c6f3441f883e3772266c44501d10d3e7028ddc805707a46f286410056467c6fd86451be2106c1a78df519ea42b425c82e10be248f21e7c2b305c90d3e015919f1bf607a46f286451be2190420d8df3001233e41a78def0bda035c172434f899a12bc01e844b08ee1cf43128664805707a46f28641005647f41718dfb056619146f886650836477a015c1e91bca0b6c1a78df504ea19040048cf90cca18940158df10c8a11146fd83cf1bc60a0c85984c323bd))) (q (q (ReplayFast.packedGroup 6 0x52e342826d053104ae5fc9098824f4a5c94583b1020e4b5c1a8412590a218aa091c5bd0c1d04460888119023624da088c983022e2c12074c0e912fa045c57f40e98232046c498406b80d603a42be858318b104064d78117165d03a60358c9700d615dc63040e78b9a3292071cc8b0ba232aa068ccad269232ea05cc6c3109d02de6ec8ddb0dfa36f205acb4f08963732059c61b0c2a1982058c6c10dbe43dc95e834b07a60df49dc93e480fb1a2c275407781f642fa03ac21b174101c608e90e90a2d01b6344863e80c71a14136867c80c311a4900403d81ea029a011c1230296057c0ab4005894e038c23a859b02e21d643aa87d30e6211740028094804303b4907401380a238da008c69d098619f2007c0f3050a4ae2005c46500131a0c9214003871e4b0c94791050b762e8a000c0b50006036c0048cf900b2008405983ab0a52002c07d8df51bc200043dc800f286e05640ad86491bd637dc6f283350a8e37b46f881af055a1114454400f8006002c07d8df50756129425394291be100060048cf900461c846f0800919f20004122824b1bc637ac91280210166338c377829d0c6a186c33140018006002c6f080fb1bea0eac294800919f2056c6fb85470a8637c46fc84a5036200040ac82ad1bd60f946f6400b8756002c6f885471bee00241d4400b9bd2003c6f282a1001233e412483ab0a52004439087b92252002c01e80710456004c213403d875614a400887210f72002c6f4800f1bca0a840048cf9049244a401080b31bea129421180130a9208a2005c0110e4237a40078de505420eac294800919f211142238df51bee01c42a1800b1bf100460048cf91bd2003c6f283ab0a5200446fc854328b90046150800919f2092425894310003000c06d800919f201640e780711bea1114000400f801233e401080b300fa04ba000d1c500021332005c4b10f72000c06d800919f20164215800d28621f2a001c00b000609846ee40038756002c0018df1001233e40078ddd037601d46fc400f801e37b40018df1001233e42a385571bed003e00580031be206e40de8110801701846fa8063000637c4033801103d23794150800919f20924a278021016602c46f3800f1bde00f422580770e761c84042800b225237cc11484bf063a4a8c155400f8162379c04580611bea018c0018df100ce00440f48de50542002467c944f00b202cc1f4800f0f7a02146f984bf254603646f682bf00da1a54866406d800637c40428df3097e17b2007c0b11bce022c0308df5000637c403380110166003c21a92a301b210cc6f682bf0d29003e3bc800919f20164008944f00c607a46f282a1000637c425f8df3010a1ce43a98249098a37e4965879100c237d42638dfb0d3e0b641e480d70162379c05980b71bda0f1492a831d07060e3c1148ddf001e01b40b940b7802207a46f282a1289e002467c8059000637c425f8df3049213146fc92cb0f2201846fa84c71bf61a7c40a8de0816301846fa8063000637c400881e91bca0a840048cf90492513c02c80b30106076c79292d50f7a19043c587f70e4a01dc6f783e911be10d46fd80d70d3e356c133869307920e848ca8dec80ef00f422580e880c3000c6f884b900ce002467c801103d2379412480b300ee3a4c9518de701621f3c3bc8061223502c60018df1097202c4320843507ba02dc6f98063232e117a058c0b71be6000c6f884b90166019c03b8e932546379c0f48de503b6018c00882a1001233e4124802119d21ddc89d87cd04ce0e0c275847108c216640b6834480ef02dc6f98085000637c425c806300ce00440f48de50542002467c8249289e02cc0588f25017201da058c01103d23794150944f016e37cc042800919f2018c0018df109720924058864111660f2c6fb854728cd02e6031801103d23794150800919f20924a2780210166209c18e8264816f000c6f8841b0c8202dc6f680031be243340318011289e07a46f282a10a5204ac6ee85471bee153c1f884b919c620940048cf9004202cc0af812f066237aa05bc0031be20fc425c806300ce002467c801103d23794124944f01664a8c6f391d10836190405c8ce91cfa37bc894803d0e42039c2268df70a8e34cc6ee81bb1bf1018e03180b59bba0024a1e408d8ca24aea031c0031be2008405981310aa60eb46fc4003804202cc00180b700c5000e01080b300060c74a1a82610119018618e802101660494a1a4003811a000c6fa800919f20044a2781e91bca0a84124807100c237ec42f84411bde02d41168df3096e02e205ac021016614a40939122811b0084059806380c647a404640718c8a01c2046c0b5095612c46f9808d1bf102d60018df5002207a46f282a1289e08bc038408d800637d425d800919f2023422092eb226613a2046c0031bea00440f48de50542002467c8249289e23340384063800637d4031807180c237ea031c00919f200440f48de51bba000c6fa82a10492513c46684b3045e111c2988df71bf2180c85f4003883a00440f48de50542002467c8249289e02cc8cc8071088a12946fd885f0c8202346f3808b057e03640318ddd016a20b402c87bd0e7647143bc8003025208a205ac1b9036a37b2046c1e91bca002467c801104920a84252944f088a217c32091991bf61074038802103b603446f682c5020206d46ee92070112) (ReplayFast.packedGroup 6 0x50ec4444c1fa4de4e1a60ac68b23851d1627a811b0e8a4bf2608c39d229d302e2e393fe980f042488f4c0384da4c240314c01882214925fec66d072d13be057887b009e0c7a232d3df24bd07de23284ee80c316e4234806103ee16ba5fccc0717fa30925f1c6330d7d2f6635f8621802e188233dc68721850aee00b868507de09b4031867b0d76260415d49df94ba0dac4ef4ba581f646325d0d3cf02610aae1558d06880b0f7c2024b4f8d0e2d3a5cec683169f16fc9724b4ba0e64054322908295a72b4c18c4b4186321af44d84b3f86321af42904b23a0023764122902c961b358c6d885fb1b5922ee58683188e2b3afc68b82451d5d005e00b83530e2922de048828083731aa40dc4017802e22dc38088ba961b1af43fe4b078b6e49b212fc16d04be056c0a28227048234c2572c10515c92ba62cc846e95cb16640b84ad38d7a1492563c0ab033d29c63448d4a94d314c479a4a2d9a5a04fc6884a218d124eba50ec2f326b9285e7b98da6934b26947f249ff848e35d24e5c6db0de126de7b98d3b0286359a4d2c6451fd5266e1278d92930f09c41cc43918d7e0e4408949838cee19f415f811292bf17142934957a26a0caa4aac6ff25fd24f64e18a70907f24f441f419592aa06540c98ea492ab00040c88e2c9293265c4c585d3134d24f670f81970322383244fd319113e2c5a25fc4bf16a2433249cc2771c6111fe23f811d0e8924d637f8c2c8f6711e4021843d07be0ccc3d984068b4701fc0428e188983168c260834c91f32b1c1658bf48d974dac30646c98d961b2247bc5bd0a4d23ae1d28ba691cf285c68648dd82723b62466ccd30e02333a463c6ff0a131c1c62945078d7e1424283803290db1bdc305422f90da08bc70384791ecd14b681d852d1e711386254869f09c1230e90980d7104d181e2c586068923124478844c380c6130c926426b8d0a188c135867887df09b41f740dda7d6196401880dd018608e2457c723248a48b2454c08122e122960e0838d17b11f0606080d509d91e2e3e0878b12a918ae30881fd0c55227e59185d3161922769858cc2912b173c2e68c12911f1a544f3887183f607f453b48698a02157242fc129125d215e380894890a70d64875484f93661c044d7482d99461c04653482b9ce60002414cf4b02723ec23dec19f1ab20632041c083053e1ef2413c0fb09d912ae255919127ed20668aa825a88a315a486d87c508a1205668786b9226d204e135862303e5203e0e68367101d2046386877e901f045c8a89343101b16049864809a7d2484a3fdc3e927791fde59a8baa82df00640b747f59fd240fc12090148fa73a444c3811716111f4634d92428f9f42c41a6855e8f87014c31d91768f8324f43c5c78b12be0e9449f47bf89f24a023d7d36917c51eae87490ee8f2324e408c8117160d1e2e1d0839f12991e2682d90370d3e41823c3c3310abd1cfe39f8ae106ce28423bfc77f142a0d9c571477f86da0d944f1477382d245223abcedb1f5604e47a242a9855a0aa48014753865a0efa1f8c7a107e11d1e28b88f907e11d1647c830e8e7f0db41b289de8e7b2cfc5a0473b8212514a39bc10d03151b2636686c916f9049e17e81268e5303b4780446788ce3842393c6df2839137625484dc895712ac7a7472588e646ea26ac5bd09a9193e357864e8e4712948f541bf8b7e22720c6c1bf03191c6607a89a48e270bf49e8449980d2126234bc6d121c11a5618292c48d2716d4981461f827e4f62214c42918210bee17d861e8d230fa41f985248ceb302c60c85d1182919c610a821903c6239a337c5bf0c1d198635a8870816b02d45a78447088610fc6e240b5816a198422684491b95198684a844f1b8102d605a90968cb72294838464f8d661aec0de4649858208f22d2c6d715a516763c682808b0723c42af45578e92152691383da89d30bbc3f044d58b1a1482265c58d0262042c3fe44b5a8721482259c5c123e60f52257c40127c112b60e0818889431b1494140b5816a426a23fc11d0a2d1196209841900a2431a231ce291b49038612080e082f3179c0bc446183f207ec59244598cfa19dc15f869c885316142b9857d1801109e5ce9333180615c462c42a7854e37f46ff44259c2a487220fc22502520caa0b0c12902c1107613881f287e30bb418743eda50a0c421f2cf9d1e5e05046c543e18c6e19921eec5d30b390f3e34190a6863f1a0418f43cb83fe1ffc3cc8db90c510eb62e281a68757150c9f243a9a6aa30141ff8c3686fb1bfc532434f8e0e0d163808a6686471b9c66642df8be605fc1e342d9834e16ec2e0884a858b150ca1542b9822e046c4ab42b385da4e6a158c6532811019e0338ae4855f06140c581c30b550aae6e284751b8508be4368f5a845b08b41178a2c854f023c6fe8f2704fa3cda133c08f04f238fa132c36d06be2d12131d21d08650986574840315d508be50e822d07fa2882116c5a5143908a649a8119022e2c0a10dc39f074a2f42100c4ad254d07a634291c283b71bbc0a941d985ee04ca0b0c11706b205849a18848839f0d9c58d41bda43a10da0dcc1fd10a506de37b903124ea0c620dac6c727921afa0cecb3b169505ce0ce84d5188904960fe8125062105b60b681731ac209147cd4173849e09046af416d9f2235741248f8e81bf010c06f8193254a05c20abc38f021d)) (q (ReplayFast.packedGroup 6 0x401c6705025a19a4aec47a42b1a8420ac49f64f35a152362a5afd10f25a60f4a44ac89516bd0b9e38382e699c34fec670874882bf057c80a81491e5d057e0af81471e6936366c7843f1b19364686d8d91089a409286dc44f08923632059c0b321af451480388e906f2409e18f8668966b40a4813843d205510a600f84368167435c05984290b26485459a4d47a466351c8ab83d2a1af02cc86b50bf86fa0d161a28a62a153403c22290128023004433c504f8ca223d26f2cc2d1bc90afe15f8272816702cc804859308520f6c85f83d6a0130de41ed40b3a152164c33484290166083431c93fb27d20b8c0608135017d23b68ab88ed07ad266e4cd92f51b0609247ef499ba012266c7e74d219a42413a869d0d31b253f264598fc923a1434e813844b2055092e31d90d2848f4f5c86d82470496368a86dcd9304a64022855d0ab1b25435e1bc831aa1530de48548748a1ab07ec6bd50d3a6b61062863d43b097651141eb50bf985a02fa859c65504c542ae8138441205142a687c8ce0a14312e44134fc98caa48725fbc25304a2092c7e448958e022d7233acbf70cea2254610509d8e761d2201cc7010e1a308201bc039006e000284dca230e02289284cc4bb0c11425e2628f58a12b0dcc6b981a4a12317cc304506181f648a282fc5bd0c724b921e0c3c104c541663808c549123328c65c85d319b5196e32d8891213a36b2818c37310fa49a40d25007a28a0c6a7f5c68724413ece18c86bd0a45218e06b88629f1f3e3c60e4863818a218a073c70d1711034607380d09efb3df48344f9f80de058a7cdc701181128ce4f7812914653e463808b8c9997268c38089a681a3325466585d301a1039e9a480e701a12246448843d1b4d3e3e3818c2e9f1b035c89f4f7d9b5e11048394cf188024cfc67847c589a61f127b9c6390cc93dbe37886b7062d3d9e269806f0f8b0ff408c84570f8a145a7add0071ad911461fe842108a13d3e0fc89f09e971a9c28a41778d1205da569ce4d15a6104443e4f398d0e4ba279bcbcf0e022f42793c1fd256d3c960e5895c95670b2c5594a8d859a2a3278cc073034d3c4e11d8f11803a01e2786c1330e913c0612490369d4701bc98f4e81a6023a240fd8a6a9537135c54d4e7b8d6e39ca70fc4d7188d2f9608c811b12552b1e09a929501822b1a0bac13302ea04d24aec95d03a2268a4adc95b039647645f244e187e6147a077c0ef09c133060768e7a950303b4540495592aa3302669ccd316833a045a04b3f9d02387a426c3591099168e2e28b3e88cf16e423340818102168a39dc33f0e75341e6718d0681c30a8407040b186ee02c2001c1c10005099e16382669d3303ac97040218362008273dc4a523d92a060d88a8099f33edc67c495b92b607444cf4ce1a1f604ca669ce8119a508ae37086bb1cf633820eec1dd04553a4e271860a9cf710bc32e4325a14649f204ec09d064938a6017842f1cf52b661d28ad896832d044d882111c513a160bf927c85cf0d84742428d851a0b9a742c37113f11ff609984ff0ff93656a0383d499134e9435f4a898ae615f462f496785d638b244ecc891139001682d905920be3e140028e4e924f2a2449347438e86259c6ca8f6e81c7038c2e78f7c97a715f463d4bad97a60e7c5d64e7d805e39ee28193989ce71af417b93989ca7338418b4e5187ae07240e285609c6f0bd418c4e2d823a3c32714c20918b1387e2e28e4d167e148427f8c609c3b1a2c9104c4b87fa312a70cc70517d538367069277034d381e96b8e069c23042c1a54e0d809e069a6ffc40b1bfd3826373917886fb1c1c1be4e0784720ad414a4dff8c2610446f44dfda5ae4eec33c4dfba7ca15d26fcc5b50df137de3888a12842f00c400f82169beb006c055489d913a32a20bcc50102f137cea0b92149be3030406285ee9bdf030499849df8dce0dc44ef4ded8d8a1afa6f5c6c509f61afa6f4c6c518b235426f3c0011ce63a626f2d3e510dd378e37b860e982716146094de18972098a6e1cdc322a11776383916088d7177423585aa9bbf1c4c1a44ddd87720362629c5030ed930c627a935722a130362de8c0c8f7f161c3df4c0d8b0e18220ccc1990126066a434c5db10d12fde33a85cf0ba630322adc5610ab610bc20d4b998e0630725a2c5bf18a51fde5fb8c3089672114259938c8d371a6434d80d884371fdc5a287f704362e6259ac31903b202fa3fbc7f7073e2cd45af4c37986e490a6e5d21d104937160298c5882c307342b781609b8705ac9924dc18dee0a6a102c20b040a00ca113c227112e3e5c0a48f1295db07e40fd8aec9a130f6c90683d48efb1df423a84731ca11df683284791ca50aae155877d08e611e468442e585ca0a4a6dcc1c50ac535d614a9205053130960e08c251112123c96f4d5b83820682283c0f30159005e00b850691cf005c47344b3802e12ca30ec0170c391db600b876c836f005c0db41b5802e06d2009c017002500ae00b802a9aa3005c8ba4d31802e4942694c0171cf5343600b8f9e9a0f005ca174cf9802e4c72674c0172795338e00b91f499c3005c9e44cd3802e40c2271c01709c521f600b887c999f005c9df4301802e0c02661c0172121329e00b91f0992f005c8d04c61802e42a206cc01701b100ce00b803298b3005c8504c538d164b9261bd0cd0cb930b619a9406984b) (q (ReplayFast.packedGroup 6 0x16762ce879c8d9b1b3441192fa988f1a2414d4c39833a086c2108926986f015c5f94b3781a62cda385c0570e1530d637f8bf98b0a15f46044be98e0e320a5d9c6ff22f215f45d94bc39fae3f825d9c7071906307c463436186e20d844fe4bb18e0e2f0a5cfc5cb249d2e6e06b88d0969f15cc6524b4d8c964bda0f9c1f30d7d0b960458087017a03241724b499c1e318418f41f383e631625a3c07321760a5a5a1d1430c1d2cf6432860e96770a1c1eb4b3989b2363c1208d9e966f03042f5428d8c3630da08ac04f0519005608a801495131a043314a2984e64acc71b49a7919208f416083d692e31c3c668495189a6387a31ec63d17f1211e26b84d312e91d9e42387670001164690492e680d701ac2c880be899b4fbc74d8d6102763c5a01dc03b0999252e4158eac92831b3460f48ed8d06488233cc679167a2d3243ec3a107462d0a1e2ca1b24fa07141ca41498292056c0a28d38829335940a48f1a85570e4c4c083c4845f11dc155813b045d20fe54493a08cef106c8c58676847f035c11f47578cea20fa0a7c0d51a8504f63ab813d029e050c737413d9d3e04f478d483f9de23eec0a68dbe8b4321f441f85a091a7163446984d490fb42146da8447211120fe226843f1b6d208630d87d1256619f240fc81f074a0e8c5cd481f966e0e845a3442da46a10b48438443210910b621f8449211506ce2168458800b06cc7a28f85020a0012068c70101a11db606b91c88cf32eec5f4839f1711096606180c50d3906765d9819d074a2cec5cf40e381c6096231ec63d0cf231e23a1c7011c311a6e5d88b4907420e8c59c42bf8d06480415f86768cf30ff42008c4c8c7b0ffc2008c3886370c6c63f45e38e1e1c14617415998a636f20a3c463028e05640a18d38828f3c6c0a38d648b4336f4220908c8b3f4444659459784e6004218dc70318dd038e0718cb70b9a328212cc0e3198d015e86b805684171a1414d4203a43a157a02bd3fb00ad02ce1ed83d5056e0b8c079924080af015c12c90e7016635cc33480c7040502ce059866904b21b1c02b86dd041600c4017801f0a0619943b6861d085e0bcc6a386dd20124dc410182dd194e36e2105c31b0416394a22bc4d716c90f9e0378a28870f312c63b437398da0ff462342ad87fe100461a425980ae0f6c02b831705ee096415b82e3018204bc3a4429d90ba199a12cc05707a9080e10190088457462441342218e1a27ca101d28726e106a66c890d280cf019c0d4844d089e412a0d4cda108923672033cd211b45015e033805706423712033c0570d8e37140d480571b8a080c11083790b2e019a110ccd30c7a352a033c0b3212a015c6e2820306e60f9c86c863b24d20c6435b8e7300ce01449e38d590f7a44140e194008407015c6e286c7035202cc1b98379212a015c6e28b41070e165c10186f70342286c05f420384061aec189863e84071b1c77a831883bb183c30480fb097613aa0d4c68127390596950819e816f070c2b040818c1e18342f1896e80af42541bc80b30d8e015c1898efc80af42541bc8dc510fa37145a786c7063e18dc37c805701e6124202bc37901660d4c1b98b4f07a23714934909515a60c6435e86b705ea23b405b8597063e1b1c31b86f90bfe16d439b86670c820fec2fa85650d76189416383c9060a0a7413a82dd0532167c2bf86730d36158c04081a90242015c0b2822b00de1fda0b2c037107e42a43a18e1303ae080c15681dc80af33f411587f71296213c36680570dd2017c40f88210f061f1c38f825908ae059411080ed094a44522cfcd350a0f42c433b429d85ea0bdc35d86b70d7a49a436393e70a0e47f42bf80c1053a158a283c6bb0cf108ae1a78912816f2d3c1b9831905ea23b435d86b7212a3714569926907a20de405986c71ce633d43338651085e10c411585070c6e014437c867708de167c2d085b5070e15d405b89a7128225a44a88971074a17da4d3c06f145e240447f8915074a423a05bcdd51ada02dc6ec85fb134d3c0e8548cfc8a0f01b4283805498a7423c2259088969f2d3c6e28209042202cc189909506f21b1c62986669b773c0c6dd84410896422a781d0871b6a11148424c538c26314a77ecdc51deb084410486350cce314e7228c530065237e20d88df11e9350e4688458910f221c77b84411df9216e42d8d2288ef11dc7818ef4969f350c6e28b4f24d202cc6a18dc51e720de433383190d7a0bdc7b450319a26090468a4de79a060a9c09d81411bcd3da637083730d020c7c97285ff0b6a0f5c7c6911f11a2413c2b14f3986f20dcc05986670dc20c647398651085e350c059831905ee37141eb911f280221a4a0188f490fb3ce4204840f10f93d7e01784189a870de484a8d430b2e3714569c1b715a537161bc8668945f371426884d7145d371652a84d31455350e1bc831905ee350c1c383d7223e02fa6a1c3190d7a42541bc8521036e19a2612c1c9184933867b48f5f1a850e9e2e3841302de34ac2d18dc50a410106020827d23520e9c10145c78b8a171c2094595898a182a059cce101660de42ca82090cd1165667080b30062007481840b399c202cc82f8594a15320fc1228742a0bf0de433484110c76102c818459599c20de405990950cd2165497486f715a536ee6db843d1b751656670909506f202cc334821120be31642ca852299c3) (ReplayFast.packedGroup 6 0x94e4d583dd16510936126825287bb047463d4307997e0186030830727f62fca1b2c6250cc50d8e92b862e860f0184779836700c2231c1a2425186ce2cba0a1c367164101861a990f90a22282c0a185b503d20d4c50586df0de22f4c12881430b6a163442e8bf906c61894030848506ce24bc678892a80c30d8c1a9836700c21b245778cf1162101862b2862500c24e047b3885a80c3119c030425184a2015c29b81f794ca1c1450a406180c2180c0fb425184a2282c0a185b503d109461b28a0a839f334451e414386a643e45058143039e0d4c36f86f10b1a159442e86c107e209443bf8bd30c52120c08885130fba1fbc1b38b1916222cc456d83dd126d09461838a0b06a6050c0e783f10d820944314c3cb07b5120e27a84f306ce2c2a128c1cf06a61b7c37885650e0209441b38af084a31c041a9885d090607f4128893b0f8a07a42df885a87e3282c1a986df0de216341b1c74707e1073e1a990f906a6073c0598510839f189410a83530dbe1bc42c681cf141e1dfc1708ca503f60b34757836302322b721b1c3630571073e1a986df0de216342b2885d17a6073c364811107e24e2428987e3100218bc31484010d52305c3a28aee87e30d9c58241cf8e8e1c040e78e91111e43bc24187e717560fc457847478e020d9c584414386a643e40a145378e021c3c50c414394160d9498b81430a231dfc183c70115cd050e50583530dbe1bc42c6856510ba2f4c28889e3147a29344898a0312aa291453293890eb60c1c36885d3028614da288ccd10e02293c48a89e7140a1dac0b587dd0f4e30441ea436586a61b7c378858d10ba144405983648a230d4c36f86f10b1a217428883658efe0d94380870f17a229dc56f45118dbe1bc42c6856510ba2f4c28886c913c628f4501895502221d1a288c701111e1442668c701147d0d961b289d694170d4c87c8be886cb0d945054add86da2b72653c0571ce92b9e653836706da2b9a653d3b714312fa65f4894194b2250256fccf11419272616882cb14e51b2656f86c913912b7e0fd81ff13c5283e1b6836714d5204640889dd93ba0db41b38ade93bb27741b28a0e994b0db41b3892889071004678862f0906323a60fc70d0e0629925fcc3db07aa0edc8cd82e293ff244c380891490570004415827d1d9d094e75782531a25093612682511a2d090e12189fe936f0d4c4db4bf78dee069a4ffcbf713fe35c2121c24d048609446c44be986ce2c7a5e2c53d23c52966386870114b12bee098874895ef2f143808bc0910f2bc43808aee90b72bdc3808afa8b5f2c7c08d8c748697221c42d406188d216e492c85af0d6a1ae435e93e500c20d2a5e9c2f9076202c494b4bb38e0624325d8d3b126352d3e2c690f696770ee41ea4aa18d721af46ef4a8588022bca512c57b10a921b68eb84170a451ffe30d86990cba0a3426284b910d91f7e17c924a86e30dc44ee4511944a28fc6788a46860f1ffc3ef85110a2e1a9c1834a778c4a3a0252ac7d30e0204424aaca23080228f24a0c70714c9127e07c849e918f4f74445c35321f10ab67cb8ffd1fea40042fd82ac8147028c20c47a98f521ac20fbc4690d0607da432d105278d1dee3bd83d48dcf1b9c3128668903717ec49e47bf806244b2358d34d229d14be29781a08d5f4dbc6539104893b1a2c2df849d0df21ac4357809f84da492c261809f19c51c1e3818a548dd31d740cd46cd8ba2262220ec2ff08391a9620185148d47186c6a846238dce0b9c5f9432387fe0aca173c2e7242a4f7419142e785ce0c8a20ec62308391a561ab8f2685e30bc473d40ed81da42d22eec18f01d1037e0d580de87974904148939c86470c8c35186ff0d2a0f2c28485dd1762231c1be86e703fa0acc20191788bbb1c1c1e58d970a121a8c37385dc8d4730d437389550dfe30d41e586850d2a128436646a180c6130c237469580ae3d722eed397176515f61d88b3b2515142636285088ae70ff475145098d0a4a0a1e5c6e7199a142490a85dd0dfe15f4351869522060f2c40d87070d4220143d083090d4a1ba442085728d4318bc31483fb0d421efc5a786e88d47142490a8f5c8afb231c35186950dce15f443288050f420c243528bb28afb2aa4201857d0c5d21963178865080628fa432c87708063822351c9e7161229dc57d840310ee15f640187e50afa100c3518c1e8d9b31ec5e9888a8bbb30d42ee40ad90f621940568b071949142628483228d9307f4539450986fa015c28486ff0d9a440c42086c90ae61ba440d83cb15f61ffc1e5936315e11b3637f8c350dce2ca45c68ac10d9a15941bf84b319e9142661a86ff19a22504542881b0ffe21dc5f484030a112a165fc8d3492832a145508aa90afa250269ac6e90e0e4e5a690c40307fe302267acb29158226ac08b81f91d6133463838cd086e70ab41b943f99c2a0fe2669c7070221304e40b86089673426430745738ae6304a26cc4d9167235f2653cdf5248132962de860b0c1e161c9b5488b8236222a641d3ab102e0d1a63cc3b107ad08c61188010986b0c8c6418c3518f2320e34086c3250531e663c870b8e164f7263cc6810d864e7438586e70e0e3bcc8bc8111111531de38089e698df067c14283d698db1a04361939c962f2c643868b1698a7089463f488b911642043744c4d823a4d5ca024c4b8b6a3dfa411c0f70535)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d42e08057077e45143638067078237842664067a28a1fba004c04100ae0e0436386ef0012171c8da83a68013015c1c086ef002e010418c82f50d76059493483530a22433432c865100ce109c1cf9243001219fc342875727ce266a033c057008249a40b2831905ee04cc00b83810dde4ebc3f785c10a22194432c82f50d761d4c9ba90cd0d0a19fc17082730186035c21984eb003e019c0d480ab0b2a165c11789eb146116564cd824104922f245e58d79059629e21cfca1f04360e7c3a98ff31b7a455c12290208a23015c1c086ef00820c6417b813302ca49a43f78753099b168439e869b0bfe10047de404180ae0e0437780408247098c6f08594808313348a280570702005c32f81230e1249cc0208511104704cc995801b005e21b2288c0bf0ae216045ed4041a28a015c2888de50081204638094108247015c1c080170cbe1334363870909aa23dc27e85bd00a61be420b84890245132626489bf141a0b3c52244c989922a345ee470980ae0e0400b84cd0626451436d86c710224cac1a144cda4d20c6417b8823099a01cc03d88e90186030407b8fb3041606142138a290aea2f54490870d1239133602b882306320bdc09984cd00ae49a493987090a21208e411807b22862d0c30685b526d5208e18c88bb05ee04cc408c05709991ffe03d807901863ada3f7c3bf0436165a3e2c9eb0edf28643878a648eb750ac304475789ce28bc116812a87830f0405a473fa8420aac160891e873f086c1df90471fe6093c6de432585c2484c07d83248293035c8c140c980ae02262f18f36802f005c4398017018e35cc02b80c9077a009c099801900f2021c04483810dde02fc0a48e6519fa20d441b839f107101068a286750bd20102288c21b077e1442384c0bf0bff0efc0a485710339165e0a493b28a2317a43ab440d984e34845ff4017802e1992192c0d700f90846a1088c905250596039807b1e3249a418c80c10b760592104c01b1ebd07564f98129148506de039882300f5010605f8e6525c5005e02b83810dde010400b8b3f11d2015c1c083e106424ebc86c8427026602fa020c05707021bbc00b88e900ae01041068ad324d60bdc09984cc8083005c31d805705c20ac400b88e907021bb40209269077e06dc213899b1d163ee4753878b02321a6a0dbd2690d02185436383190d7a0bd44c185970a6e37e45cd404191d21044206887b24e6015c1708625060a49a40db852118b213fc0ea81330316010200bc05707021bbc00b8b410a22015c1c08681063e4ebc1089145084e0c8456380be802f015c1c086ef063e084410485ff06264514288805707021b1c30a86810dda1afc00b86f9064a165c069943909990c961e2832501aa0d342df842e869b0d3422c45ff98b2148a29bc68721491446935820d0d7601b2266c0bf179239944b281cb145913261688ab2808302fc2668e6519fa225c0208001027e33ea217c427017d0f767528d6b02763c821b8c439086e03143b7436f91de3df21a0c34109a2134c55d434195362a7219fc4bd0d390b9e35a8aa0853b13248d3411f823e213a06ccee31dba10f476f406182221f4c34782288047008c707802300c20a7406c88a6853b0db443340d9a7f60184011888306ce219a059c0b3059643d2059c9c5059e296a011c88b053a01841a98be9004621741b8836f01661b0c344861307ba03641f892e9041e1c24281842f05ce21fc2f0853685cf0d4c42e836f00c20dc434486c30df217fc1ea8bc524c9008e14e833f06de02cc1a9806106e22fa434486e30a12164c1ee80d900461ffc29b4023a5d245141b7835307aa0d0401140d986de18ec17380d887bb1a2436190a4867f018432f875b0e020f7214ecbe906a60a74333851106a62fa436f866501661b0c19f83d507720c7c31a91450e7d0cfe344835308ce1b7c474877f082a436430c83d506920cfc3a4477f8b7e3052128c25114c51d6e52d8367164906563b387ad087a06547bd81951c363a3a3a3c7670aea10fc3d64709999e239a366ccd30f2118665af8e068b9f173c36645f392d2211c4d14579841e103c18f453787aa0f6c1dc8ce887e31a2430c82070c7d0f7652f836716510dc64ef8370868b16e460a412d9c221afa059d3dd0a2202cc06cc3f1068a1c0412840b381b202cc32f835310ba04b41ee9247228a0ee457d412d8a6e03645a780b30cbe2f4c1a9885d0dbe1b0c467917b244e0f541db812d0c621cfa096c615025a0c7a29bc0d901660d4c361868707b616fc87b885d22f646246fc85f30af2182a059c0d900c20d4c059885d06e102ce29b835301b202cc0308353042a1c2446783d5244e4834079874906ce4f941a08f0312651cfe5d087488e13296c314c70114bd14de030873e88cf1b7c46a436ba0b231420a1c701165103660a1836b01b1050e38480d981b2050c06c870d08ce298a1f8ca6706ce2cca1b8c3f114b90dae1b583708907185400841438286295a233c0d904a10fc61b38b26860f09ec81940d99022036432f830681b303641a98bd3042a18d431c83db07aa4ad41db801087bb0f648bd92d3176104b620a859681b319941a990f70d82218c1ea83b707720364467922701e60f742c7812d0e910f761a988cf244e1d241a983d507722f4c43190f70b1219948df8131005a437c9f6412d825a2f1431980551a61) (ReplayFast.packedGroup 6 0x15940ee83d68543052c36081d7184630bc12a8b5d07462f3c1e7805715de018c54a81ff05d60e743818c1d07ae07742b28744829730bc2e08b9880c70a84617825516ba0e945d483a3179e0e741cb816907261aec193896d03ae015c5778703183a1e6c04781e90296130c03185b50b7e1efc2374327985e1b0438193a318390a86617825516ba0e941368ba884ab087c1958ba883af075c12a8aee83af30bc14681d717310a36011835916b9075e1468ba9054230140eb885d181e30bc1938b5d06572f4c9be432785d604a490587a50fc20d541ce83d5179d0a860eb88d2851b075c61782ed1f1e087c42e8b5d181e0d641d287e10f4a482c4698c0483af075c1bb937c83af0a3460782a1152a1a2436e865f185209545778b5d05d60d4c61786c114460dec3818c1d0b1637e419982250da61e5c3d181d706560c9c5d48121073a185460184c30a1212743e742a184aa2bbc1a98b5d051a303c19987970f461e743c1865f185230bc36982eb144608940fc82a1064e0e7419c858b17310ce66148b5d1446089412b82b109310cce426933912da46e4602428d8cbe30a46178b5d0da60954577835302520a3454a8a2305430bac112895725f50a365ae81290cbe30a461786d304aa2bbc1758353051a0cac1128a22851b2d7412a8aef05d60d4c3d2879924162134602896d0b8a07a212ac05726f9087e61780230fee178c3818bcf183a015c1bb8b4f10ba2bbc60290eb181d08761ba8008840f0b34112825525f5075e1d285a483971a146aa9421051902ce0598beb14220b3454740eba15e3f4a070c20f040e00ca06ec30107350176814852b1e6500d602b837e802b01cc25184cd063a14dc07588e9228645140e5807b00f2030400d821f027200547198e5d1cb2380c19c916b1c0a38f47308e5b00ba0a8412082d3036212c421e88590439005610f80730946133429b9145039601e401a801f003601ec06280c1228623a418e8015032e03740708339026214a41998ff11fda3fbc23c81d719fd0cce13e81df0e5e1de4169901f203a22bc80d42d3854209047b040e1894614dc8a28073099a072c03d80c1018a01e400d801f043e04e406e8035228623a400a8493073e3d4c7aa81df08f2075a06ec0dd1c0a10d4202839f0c82038210fc0730946133429b9145039601e401a801f003601ec06280c1228623a4163801500023acc7748eed04fa11e491681d71dd6037421a8641085a381420241d7887a0cca0e5c31d095e087c19c81d7054209047b087770ef21cb43c981cb1cbe054400041cb81d609f48d481cb05a50cce39787b722720f7c19984070c820d9229bd2270a6e411c0a88ed28a6f23a48a18073244e01ec03c90451c92410476980c1003611e409c84531e761cbc0988e05227214a43919042899b128c00a838186fe015c1c044a3899a008c25144cd80e6393c2cb914311d2416c82a813d00f601e48a280c101ee006c9f18536802b005426685950b2f41740a88eda8b2b133400a88e920aa01ec07c905b00e6451407b93e30182393c09e8537003601e229bc1311c0a14a44579056899b008c00a84a389fa04f200ad1450029124e7a881391dd1005600a864100e61bbc266807b095e03dc19c81d7085a05442498e5f01c23fca216c0011da6038475941d7a042054476140e183ae03841208c72802b1bbc00a4165a28a0592202cec302723cc200ac07b002a101406284a321ee10b20e8c93d03a2144653b8e8915c207e4547442d81f223a4216807300f212bc0cf801b27ca02045e644a39df601e2202c01500e6101223bc55f0ac214046f84405895e088e50d819e802b1bbc1118073228623a4307860d0cde16d4266807b00f212bc062801f2192478419c846f1c2610b4482896b12c2005423b422380e6128c1bb82230dde12bc50d92031c26450c2fb8cca873f3acc09c8f2a8447006c8ac421f873e3fca00ac1511cbe408402e8223043e00fc0cb807f02a2423c844847919fe1cbc3958021212647843db9089085a423420283df002913f603d80790182006c09744a39022128a266c07b00f2030400d812f095f12bc09c81451ddd12be73781511ead128e4ae81cd1e4a2f9a24ac5470265124e377904702a23e82121c243116910be6d58db10b36353a145c28b113a32721e0c4350caa20942a58262874f4334459938b092905be3618536805705bca138d2b00550e7e0a88eb284634b5c1188dfc871b128c239881c86870e34181431386661eec396922d03f61eca17ac38d25410a2e44e859e84bf04cc09a801b1e5102fe23e939e80cb02fc732822f0c3e0192117ce651cf2344210dc21b05a20b34545421b954e0b2c5eb404180823cfc7a08e01019a3cf210bd00120a209048164041828a01020bec56b0ade28da0acc701148d01067d38e231f4603347d2401784be266a004c0570702005c32f80570702010400485c50d8e1bbc37c85a326be257c27e8053082e019e24981a68013015c1c080170db61b1c004831323ce015c1c086ef002e0024189804100ce37948a2842f275e170436d805702b21db46ad8e85212105ee6118701184d05663638a1d123e21bc145817b042e142c1a140678db6451402b83bf00ce109c0ac821b0fde50ac099909302fa19d20acc057077e1b1c0ac873d0d3612bc3e2415982b237842d040678b82)) (q (ReplayFast.packedGroup 6 0x44ec028845288cb0e6c216901301e64014077901901e2362c405845b8c820962211cf9d01e2017c2169013094e0e6c06d87d90faa44e422d8021115200341f28f830846117e29493e488b703cc22d41bba00a03dc1b2405ba02e016c0dd9011080e362c07b845ba00a0a9414f90190ce6400a203c3631f3906ee2169013094e06ec3eb87cd0e5a101c80280f31c763e7423a8404880f0a9480c842d202615fc392900c83770e6c216901301b6136c23a84731c7640340799005054a101a02dd017000e38ec07880f3200a016c6c580591f3a10b480984a701b61f54454815b07ca3e0c66f901480b70e6c216901301de40643288258800f10b48099017094e0e6c06d80c500fe001c797805b03761f2c3a087d50ff2136c238847908ea403480890b10b3217542948f58800f001c7ce44078afe4062003c07f085a404c80b84a7080e14a422d87b10042001c866901108ea117a22dc39b085a404c06d87d509b611d48669010880f405c0d8807f085a404c253839b01b6116c3e587eb0faa166426d847108ea101a22dc39b085a22ac45885470c190e6e2169013018a33dc1cd9015089e11242218d8b201a403c07b80f107d215fc8028e3b1f3a10cc80c869f0bfa14a41528499202e11940d8882508b6153c24dc05b1e5d1266216901307364054221900f089240347ce922f092705147974465885a404c1cd9015089240342278d8b009a110c80783e9017a333c1808f9d0bfa03dc306849907b219e4805445b885a404c253807f01b61c6c3f5847108ea1664203d0b120210e6e22d842d20260314203857f0ca240341cd841b01ee03c4808877d200a38ec04b872b0f621c92203c45b018a40642329017092640347ac85471e5e016c0dd840707c9126606080c3017a0c0466783c6880f10b480984a901b603dc07890051c763e74152807f0eea101a249c465202e10b480984a901b6112c6c580f701e2401471d8f9d0d3e11e404b85fb22bd119621690130952116c06d80c501822394699853f201a4044219844b010a11cc0178d8b01ee03c47028f9d200a38ec7978097054a016c0d6877488b710b48098f35201e10f4474900c88a70fac3398417200618ec94d8fca880f013404b847520220fac2038ec0812f025c8a28fca880f101c0ef863b1f9510b607c8364880f105c238840588a63b021cfc15b20290e6e6c590131e6a112c2f6900c86cb3e746c58363829a3b021adc0230dce0d6a1aac6ef084e266a19cc41507e10286050829a8667242408b89d6800b4b64002432b859a4bec0fc859c865318b4193c7e51e950b6666a870119b10a3601189e706b227f2137c25900f50996132892b02322baa132cbe5022e258a12ac63b0825087e2d39402837f0dc49c58437116600bc0998ce0830f20ac4a541838306061c6b584431ad9061e22284471f89060e7df8d69089e3f020c0c7b505b101ae2cc85e8801f003c5e9806b0d86198a093c18709bd01ae03586f9001e2f4c544400f87624a5c6cb8b370306060430d86e305f2003c86490a306a21afc37986532485003e1d8928b024e0f5c007924083074a2c1378d970762060c2f54187843e116c9c78a7483074a2c336818100d609bc06280c125160be4720929707622f4c37c86c50d8606fc0c38183005e17bc23784e304120f5c00790c2837f0f5c00781a6830703140608187005e11bc0df8ccc8303186c371928b05f2365c94b83b117a636646f58183030211a433988430b524a7435f93fb042a188c3c88ce519ce223c10f4181a52e06049458d9911e201ac1378d9707622f4c1eb82e301f6182c6664181a52e060437182f90c3637ac6cc806b251609bc7208d9707622f4c2d5929d0d7e37cc379821507ae003c64b849b0c461e446728ceb19da000410f8475153d01ae03585b5024d01ae03586f70dea4e74093cbd3199901ae1d892971b2e2cdc37a86f7251609bc17c8e4117a643240c390a3003600bc35181270d661b9463c82e3231203dc22c846f11da16fc035421f94ba116c55f417f82fe015c011821f1596274a10fc02306ce0d644f6417f8bc6008c1328a0680c730bc49a8c2f173205fc4b685e3179e015c577821f16ba0bac031828d109a1e5c3d187e1181e0954159c5bd21e509562f18bcf00ae2bbc0eb8c23043e2d74031828d05d605fc4b6884d0f2e1e8c3f08c0f04aa1b7461786d3065204844348c170d82301427a8c4d07520a862df91b484ab178c5e7805715de087c5ae82eb0b1a162c6028c0f051a4ac20bfcc0b26fa075c61185c100ae2bbc0f48a9503fe05fc8798c050752046c1b1417f84aa015c577821f16ba0bac45c8c0f02fe16349a88c0482ff17049bb938d03ba12eca1d918507ae338c0bf80f5034509560eb8c2300ae2bbc2e0821f16ba07a454a81ff17520954879885d07520d4c159421f843e2f4c5d44255981e09549bb938d03ba431a12ac58d10a630120a5c58b1895018e617814b00c64ffc2df8b9880c725b40318a95185e09545ae83a3179e015c57783a517520e740eb8c2317f602441ac81170f364b3c9a3414b985e09545ae83a517520e740a591c30542305c232817f17f90a860a582a109ea13dc60290f3181d0a860a586c103ae308c617825516ba0e8c5e783cf00c62a5402b8aef073a0a8460290f3181e0d642e993410f2e1fa48718697183a) (ReplayFast.packedGroup 6 0x426a203c31d0b8249040d0807314361d248a9806486bb0d741ac8a15080b015c4f143eba28601921bec37d14c50f9627a86ad20690f8e91383d687a70ddc88043c18c92357c6c981511a290e7e464864907a50e6e1248006872323c458e438d91f229921b2c2cd059e28621b1c14923f50d86039807b11d2127a1aac81922990cc616682df83f2206498842d783fa18bc428830c80ff089403f42c99dc61bbc78242a98dde366a152cc7508022892151cbbb0e022ee214fc3ff03fa342c34a4289857224a213ac5bf21810936a0383d6843f0cc40994201913221541fe8c0e8377185c31f41b7a21a458c45041af876a0f5a0d6cf011b4906ae0279268833709144d24193875e273c4da81ff13e906364478a5f158207e459441819bee294a0b8c6d109e64d3a082c091116e066c3ae878e809b0134082835f14cd0136011804c82bf1c045b7410580460d845cb410380462b5c1b3828c81ff134422b40f180462d541b689fc81df1e4400040ed8ffa382a06fc119022e2b3206dc7011621010e07a8042817b072416f404d8e02013205dcebd1d9a091469340978e022b52042d3931b65020e8a281b680ff0d7c003407d859e0b344e8405f86aa090a02dc24d1d623b441278d1880b33544465404d97260d7c5314047947e314c5b84043891e01f493b403f83fe4e12010c4b91049001e0038f9c801b01bc031400786c6362c03d800d1d8210b48098021202e3e742fd84a70736036c01f81970086403400390cb0129001e003842d20260314238847511a24042003c599000e00360418e3a800f001c0238f9c800f3e7400680c1000e402c0268f2f02723b02021c479219633fa003c021202e10b480980431c76001c54083cd0375001e0109017036210b480985fb00fe129c1cd80db0ebe1da43f987db0bae136c37e84752032404433982a9000e1f2c02f900e808710b48098021202e129c00680db018203c40798d8b200a3e7402c85fb0362010c026900b079a0a8c540875f0fe622a42ea845f1f05013608492c6808703c41f2402180b63e740788e3b008e03bc806842d202603c471d8043001a00847ce808519fe1cac3a8804d0e7622949b58f2f15ca3e0a026c0f7200a010c00680211f3a1aec35b80c119ee402c1ec83cd12b22e846418f2f025224fa021c0ef201a3e741cd842d2026063c021805b01ee03c48028e3b25be11e467f90fd0e6a1f6c26e90190302402c1ec83cd178d010e02d818f01de403400680211f3a021435d86b7073610b480980db018233dc07b80f1200a38ec021847919fe013439887330e6a1d943ca87db09ba40640c0900b079a0a8c0e982d7099e2e8424d894e810b06bc0d6900b0e763cba02dc021001a1aec35b80c119ee2e841f2404d801a1aec35b86bd018633dc13a827900b500860268f9d0042403c29f855309264052010c021201a03c471d842d202611e429487230f761cb404b404d8042403421690131b16021480783e50a864054066804d1c75021629f855302bd016e1c8900280433e7401088e91b1501360788d8b1f3a008602d839e801b3e740068d8b00420e7a006c0f11c763e740068047832e3b02006c0f11c7610b4809804d201a11e4023900f004240547ce80f7200a00341cd8cff0e6a1f6c26e9019028a02342a98f2e809b011c807800d018a33dc1f483c0808f03c471d807f1f3a03dc8028021202a0034216901301b602f467b8047201a0134042847108ea40441f584c11076087c2cc8f83032606ac05d817101fe04145ec8f2f0aaa205a05dc4a500be17f43ac87550ea21f6c05d875f0e520b240e94085885a404c7ce80f11c76008480a80851981025e0788e3b080a3e72023cf9d01e238ec216901308f233043ec87b7008e3b02010c00d0042403c0418e3b06ca03bc806842d202611e407b90050736037c80c84dd0fae1cb404b40df80be10b480984a508f203b4805839b01b6037c425936b0bea14a426d90b70e4503b67ce80f7200a01fc74c872b012d037e216901308f20e6c2cc80df1f06169c80884ab0a5203b206fc42d202611e47ce80df02063b02077c8e906c903b67ce842d202612941cd80db1bde17d426d80858fae1cb4202408381e20d9202dc54302823cba010c00d018a33dc29f90b325210036010800c8077151429d8dca804310b480990170bf63e72006d01700b6403c0068e3b1f3a00ec03f805f085a404c253839b01b606c404180210e721f54203913b09b6362c238847508f203dc808900d200a01342294083807610b480984a70736101c6c580f7200a0a8c14f900b2006020c3ec87d722721f34339901107c611d49fb820108ba14c47c185991e5e0e3c0c64083873610b480980db09b611d43399010807740640dd807f00be10b4809839b054a1a7c0768f9c801b016c807805f202e0e6c216901301e640147ce800d2022021401d9019054a1a7c076403ba02203c46c5842d2026405c041803b2019020e1c687d70f9a1c9201dd0111f3a06c4079900501e2362c21690130076400c14f845b0e3900ee028901101e603c46c5842d2026020c01d82890ee100ee6c5824300763f2a041c42d20261c843dc845b22fd00367ce81b101e6401402f842d2026129c1cd80db0846136c0778471203219cc801829f0106003489c8464801b03cc802805f01b600341ef8739201a))) (q (q (ReplayFast.packedGroup 6 0x153c097917b1ca1028604b86410dba199419085010a0a1af435c90f723720de43608681014201e490c831f00ca459c0db40a18c821994050863f11d2057c9e340a18096013c1118064804b43dc32080970dba19948dc83790d824a2419c81770d12028416d8615004a120c181834d256a140c28280d503ce219431f40a18c82025c36e8665251243dc8dc833906f21b0470b80a10607185401286bf1c2a0c0c46f810927f9028634485030a0a0384050803289e7266c12484df82a205b226dca970c8246e426d932289bb40ac6ea864907c5136e04b866506a615ec08d832109b617049c693770bc213ac07a81a689b7139c1a082c8899f3b240008ec7115e3b12266c15b1d2d06967db81a48987046c9af8c5e8983286c0978df5033d12be88f806487db025c1bc8b1f03af43dc2e093770342450c0afca1b00c9039e04b837901b5025e7b781d7012e43dc073870115ad039e0af8097139643dc073839f880a279a0ebcf6f012e057c4e590f715aa0664073c39f00fd025e07380970332075c1b38ee483af039c0cc81d702be025c37886b513964b7487b83ed250212bc1ab8b7b0ad62dba257c23b115a08f4464801d018642e402d43ed8332128c5bd856f170d0d6675a8ebb08923ae21abc22506ae001a0ebc3ed01ce057c04b89cb25ba43dc2578b8b16f6075c9c58358895f039c0af89cb21ee128c0cc43ed81ce0fec0af8097033218ac1b7c1fd100a1e841b3831081cf1c040734359884215c477f431b90a2189a073c31b01ce057c04b89cb25ba4e2c1b783ed095e326421083590ae241ca257d2dd012e0c6c073836f07da135c1ac858120f6139c244848723850fb66078c210ade0fb2244c48909cd0dbe1b7831b012e0fb61ac8ee486df039c36090bd25ba18dc5e585bd23850c6e96e90f716fa0c6c44a857102be4b7487b8b7d112a108418289cb06dd0c6e87b8b8d02be43dc182809713fa07f408183ec81cf057c37886b525ba43dc18d870116fa12bc5c6861113fa236440187e501ce4a0446d8b70895f0c6c96e90f70e022df4182815f0de21ad44e58895084212bc1b7c10306dd12be2b6856917124a045b8436fa04a41ca18dc35906350cce8558d8d089a111c811423f886e10e4018823e86371b0487b89cb02be128c85e89cb25ba0c6c1ed90bb063d0c6e84d902506dd057e18d89cb02be0cca254c4e7090e305218dc6f10d6a13544e584a918fa12a418d89cb25ba43dc64f9353171d12ae6508b9118fe30ac53084f30ad20d5c43044a98636272c96e90f70e0232845c8935318fd0c6e7b7831a893f0b3445b431b939612920c7c403267e1a9204bc0970de21adc18b89cb031e08a418d86f10d6e0c5c24f44a7935a047463f431b831e025c37886b7062e272c11484b302360c6a252cb2d0e022caa0c7c6f10d6a025c4e584d5031e0cce663870d19ad063e37886b5012e272c26a815f8e021c0c66240db81b62c5204bc15f0de21adc18b84a5031e129c04b8332894f12a404bc4a706be025a254c6f10d6a13544a044a7812e1bc435a89cb21ee129c26a839f000e08944a044a7894a063c0af80970de21adc18b89cb21ee0e7c0038225066512964e590f7073e1294253815f012e1bc435a89cb21ee12a400382251212135438189468953057c04b86f10d6e0c5c35a84a909aa2ecc03f8096895324b41ab8908894f057c37886b509664d7c63a44a582be025c37886b7062e1ad4253935f147e129458444a7812e1bc435b8317139643dc49d84a3122912964e590f7094708941ab839f000d057e04b86f102be128c08d84a50ad604a403f835f0e4e3d32252c4b30de21adc18b811911f9128e08d815f09661bc435b831725ba0464497415f8de21adc18b811b163d025e25190f7094e025c0af811d10ad057e25284a321ee057a253c4a5094612cc638811b012d129637886b521ee1354251870326b1025e87b86f10d6e0c5c04b84a38de21adc18b90f715ae1ad45ca84a3129a04745b884d501cd128e37886b7062e43dc56b86b526be046c5b8449f89662c7a24ec6910865126e0fc8aae893317344ce4493865a0dfa124c7152062093c1248eaa86db0d7c1b68b5288f308945b1447393760b3c504404180823ea446e8f4288d73e5c6ae81551d2900ae435802b24c5119678e8d6702763a8222fc9b7142d11760378a4888b723a4931445785223422229c2eb24b5084e014801904250c9e68e8ef7089e3be2092c1fd06220494193879e885b15ec63a44238666046408d88fc880f226c1ff840112e6045c57944058e0206621a1c91113ee259c51d419994ca0664383420786ae081a086c10d06850846456821086bb16d4235421f8212087a17ac1c105e9002e34c800a849716042b942038a06080a0fbc053049506660fb8a6503321bfc531419983320d7425990f7080a0de420389f886bb163451e805713c60d74011835913f110160cc938d26ee43dca1583ea833306641be435d86fa0d744fc82eb060a4ac4522840703310d765e98377140621741ae4199833227e40118b4f06ee2f4c9fd8a3d10ba280c4f1835da1d629120ccc91306ba1014522835905d6213408b87970f3e1e8c3ae87e50fc221e41ce8a3d0b1a135493c88f70d7a29340cc816902d60e54501435d90820d7402b8a3d0222278c424879f0fca052c52690ef0af6) (ReplayFast.packedGroup 6 0x1b74194824901764e6435c8065049243dc09780d301e6199417180b90d12124431f40bb81e6006c6e980a70d160b6c14240b78cca43dc36e83290392038436082bd05ba0a5c9cc81b70a0213e406a81e101763c0c86480b6817701940e380bb0c1a26844a383c7885a389a15ed0f70dba0ca40e486c122f606dc14bc615041d038687b809707a2069436e8e7d0d82199431a820f01c245ec0db420f8a0a32220e4d0f70dba0ca412481c90ac2156435e83ec8393025c1bc8f7321ee19940e49247240601920e4c6dd0c6a18ec04b90f71cfa0de43608e1707e2083c14b83d71a1a0af40e483c687db1b0436e90f7012e0de41e0850507d3447c1eb43c1a732476c46243418c76479a194d22711d201cc03d8079228a450c060801b025e010412082199d2a3aec0a2c1451ccd03ae194800300860d0436e926300ca153c2a9821921ee025c07582911436106c2d986c10782042435f86650c6a0c7a1e0d0f70d8204bc06a866503c202e424b860d0b9103ae1bc86c1078204bc06a843501d610921e0c379005e491c21a918904910a4606080c5235e04ba10cd0f7012e0dcc2a786dd06f21b0414880a701e608621b9c01b003e0d369e1812e8523025c1bc854f0dba1b0410c82db05220a1614284830cc9086612483d703ca013c88f82190212476a1a0c6dd21ee1b042f680d5098a06dc282855d02122f8c45f4303868223a4181434186820c0c9138073228a450c75f8001099e09f4755434186060ca603d8079018a3bea181cd15099a3b2a04ccded0c6621b2021cc0f0086000c04b837921ee01bc04c822f044a0c0c474807b06e2097c8a180c3047a2cd40a8813f1e290c0e87b8303047600b4186c13300c90c0e6c981511abd08be5678117128902666078043012e43dc04c822f00de1b0469285810dda2dd41128d15283e0192117cc0f244e23a4039807b228a0dc412f9143018608f40208177044a09045ba85811d7505de7648ecb08923b1204ccc0f0006025c1bc8099125e05dc021809706f243dc04c8acf044a303c03783c11a2a346c84f832f162a0e4c56c4099981e01bc0218003012e0d4c87b8099128a08941758e2503fa07e44c6891b0d12020c0f3cd250af612844bd4099981e02640bbc8e900e601ec03c83712286030400d819512de2d0a04ccc0f00de010c04b835321ee0264692857b16d61b5c11283c108a6345484f832f17960e4c1d28bae8133303c0378043012e0d4c87b817703ce026453e41e78b7a07a20bbc0970b7a010c1a981e905d6303c03782251c4a16f40bb86812385010e6078003012e0de41a990f7131e2c3c5bc884d022e01bc3cf871f0086080464985bd02ce079a100c1cd1019079e607809706f22c3c001898f21ee2de41a9806f0086045c2908d25265608ba0b3c8e90a4d010e587898f109a1e7c3f2871f022e303c62e857b1e1e34940b382011916450c0e68c3f0b72183c649402583fa100c186879d0f3e20041944003800600946058042836f04bc032415f8a0212fca0185608137042472240438dba010c04d806500e601ec78c8d590dee06bc23b409b8dba186c04d90f70d82286c0af81a10d7e1bdc2dd8109035e4e6204dc8730c361b7487b86c1036e4eb434285bb035e39f40328a1b0d421ef404d81e708de1a647c68c6f1aa9079e342861b24861f4433e8699240e31ba0d7c61b0ca2141a075d17b035d0096012800307da025c1a990f7181646e40758063171e31f4627857b267503ae01280032372302c1f680eb0e1a0c0a075c0970b824ddc605938d0bc213ac07d83d70a5e052c87b89a71e32199436081e701d50c0e04b83531892306c2738c7509a6046c21682c8831f063c35582d6840f025c1bc8b1e83bb0bac19840039816000a0bbc1fd0935000e87b80030b824e349bb8b3903ba068427583d7018602f2001c025012e0de487b81770cbe0d042738c0f012e0de41a990f700de000c37b8f190605000e04b8379042a139c60786c12356352c213820700e60f8c03d80790186031400e801b003e067c23780031cc5081e1038d831ba22c7a1a0c4e7181e06dc1a08d4b084e104c037820706e6371a1a0c097036e139c607837906a643dc37b830382ea088e0378207192a2c7c6488c3d07fe134c6ea8d41027e2dd417582d6840f16046ea84d709a231020dbcf190dee020a0bbc4e7181e0d4c5878c9f16f230fc3328c9300de0bac2698581066237545588689010500963208025181e19940378177004a303c32090f70d824a243448d4b01064e74213833909ce08ec6ea8d93044a03fc5ba4177804a190487b81772656199419081b70b822d0c8e181dd134e079e31c8016836f025c32086650642009460790f707da01bc1a984e7036e29f45568341044a160426e41b783f206dc11292f925f506de5bd870d16e905de0128c0f21ee025c1f6806f06a64d7c0bb80990986046c1038b6a82ef4d7c60786410d8229f455182250af6046c76586ed27f102660fc83110f3a1e0c12b825b044a0b345bd402587da1904332802509b607e404c8321012e1b0487b86410dba4fe4332837902ee157c2ae93bd07d2443418f4177812e0de487b8a1b033e01cc0bb83d7223e491c124846b02a2266a0bbd17b01e61302050c1551a05026601280a080874e342f085c126ee470c92084eb0132010a0afc50521ee)) (q (ReplayFast.packedGroup 6 0xb3448b403d840e210404b837914aa025c1bc803d00de081c4208d250af63dc201ec09706f2221a015d0f70d82026c0979203018203540f0860c801b02dc00b865f000643dc006817b005600f491388e900f601e48a29143018600741ac823702ee090476c8ed508923b5a01ec0650056197c0bd809706f243dc3608a1b00a601a406f85bf182a085433786092406006c04d803d0c9a3c0c03784851a25037e87b809706f200ac02980690cbe0d4c360817b01ce037c90188c50412026c1a5864d00ee092206fca1b02f64b3487680df0a0a04bc3e081831c4e17e42fe8f0681cf286c0bd864b0aa6026c966812f0f820f1c06fcc75170a32a42168f0e80d3197c0bd841300d2139c193838712a201bc69140698db638a432f86c100d2154c90185e1041e0d2c46284eb0c9a03ec12440698d821834a1d812f0a0a042401090dc80a7197c93085bd197d00ae36d865f21ee025c7148379113621ac93184f908b6105ca13939900a6014432c806514363c0c4d587011351003687b8097002e1b6c05b865f00060de41a981fd001a00ac03480df04ca01b417583311eee038407388c5028a100408b80651436447c1eb82c705060d540e48952828b000c00b80b701be1b6c32f90f7012e0de4006802b00d20d4c03682eb03fa4e6a09fd0f118e9039e04b837903fa0d4c87b806d05d60cc47bb80e11b0607f40a88d5c81c31a1404140dfa1ee07f406f807b00f24514060801b1d763a54097814481bf000c00b80b7012e0d4c0fe800d1c561e0412d82c706f2197c68988c501c101a60fe835308b613e4714886b24c6210443683fb284e139c029862f2732360440286510f0a361434f825a805700340fe90f7012e1b6c714865f0d82018c03484f908b600ac435926324e621044368051284e139c0298d012732360c6c090b11afe045c2c0847512e900ae0fe845b0056344a034c1fd012e0de408880690752104c68e91451d6901a604b806306f2044404b835303fa1b04188879f0fca1a0c85282a4801b003403481fd21ee025c36d8e290cbe0d4c360806f01be13e443592630056509c1fd93990862209417482d7029a11aa06fc09706f20d4c87b86c104ca037c0dc8f9b06a622142bb87010542308206fc1fd01be18bc16b88030d560bac3f2851516ad037e380840c816f303c03780e7029e07f400b8c0f0cbe000c04b837906a643dc05b8215027e037c474914306b2056c08b899082b708bc175829f06622a646a68f7681bf07f406f8d1300da04440ee8f76827f08540fe8c0f027e344c08b822f1322077448d413f91d201148a181671686109c7fc8ff5087a3ff205bc6c1275a005c607865f0006025c1bc835321ee1bdc04180df016e044409f8c5e81bf208c06f40b7812e005c37b808301ce303c32f800306f20d4c87b815b016e25ec08d81e682b7045c69287011795053e0738017181e197c001809706a643dc4c68b77193601bc08b884d05d61e7c198871f155e080464881e90dee16f40418c5b027f15ec69240df981e16f42e184e7044502ee87b80a0816f24bc4c5894512f64d2c4c640a780ca45ec09a40a1918a0c3204cc133049a006c6e9408b9a263aec0ad8e94809f3e445c540439436160c2b040178006025c1bc90f70d82010c36e80b7014e005c8a2804f0116498c114883d04ca01b411281a90666106c90b842505764432045c63b0cc9013e00b809706f2013c045863b0f7e22f2045c09706f2005c7b99145014e43dc931822904ca01b411281a901ea499c24691c280db037c4a1811b1249005e04b8379002e01b40798a5521e61244931406d814e005c03984df1335005e00b922700ca01b404b801707a21b7487b8a1b01160e5c1ca86bd02124e6414892b88117025c00b90f700da1b741bc82110cca025c91386dd06f243dc360917b231204bc0178505013210d413286bf0c6218cc37c80b501f617c2036c097002e0f4436e837921ee1b0433286890532022c036821101760c7c05086150d7e006c2078501029e04ba05dc0a71025028604b86dd0cca1a2487b83d1034a0de4360831f0c2a19dca12820f006501b650d8269072a1af435d8109273201b41b988e08117025c36e80bb06f2295200bc017188e199200bc0a70142022c00b807b00f2030c00e8273012e0de436e808b0176099405080a70d820f5c1c7838b0406005c474807b2286031421a819508ee0c7c5a185bf090a101c7c981511fe9022e04b83e90d8243dc04b83790dba029c050813f011600b400d802f1a1a1854332413f84220a14016801b005e141404c827300f23ddc13280d7133610d435f84d90c2a111c21f889b117e4352050c0a70dba025c1bc90f7027e286c0e48211050a1b7400d8079133602640508f7681331414017801b0132498a142c12f018201ec27942118d7a042470a834d273107261cc8c07072d04fe36e809706f202ec7bb8bd5027e0a9a075c501214502ee27c92630abe1fec2ae40a7812e0de487b909f065e08ec456823d1192007401680310186034c06b8079014e04bc10888331bce3dda05bc0430dba43dc05b9409213e08ec11e802d006207b406980d7025e10d42af850110e9029e05391b1015102de02186dd0006025c1bc90f70d820c0c0758329016e02ec0e493990abe04241e041c9a27a1414070c09707d2019205dc0b721ee) (q (ReplayFast.packedGroup 6 0x104029807900f6006c00f80c5002e0f8c6ac81a7033e0bd4285846f0dee2ef49214017807a025c029922721ee000c294825f0082029c05084270cbe005c1bc805d01c6006406f405d81c2014e0018529012e029c050803d0db6005c87b86c100be0194995821f026a2ef40e5917a8083000c29490f700e60c3404b80a1002e029c0018529007a01cc02f806909ce197c209842706f21b0400d8dd3251a46ac2f48b23113e0a2c33a81fd055900f600180a70142022c87b803d002e14a412f807311d201e403d9145244e450c022801d1bde0104073823b02420904534805c807b028405380170006025c1bc835321ee2c7c0298c7511b6046c3ee87a301762d6401e8c1a80a7025c1bc8003014e028458f805321ee000c00b8069014e02842738529084e03345ad9329171d033603480a1000643dc386806316de2d9407f84508143028409f895e814303348a280cd012e0de4001852921ee03b431d80a081db000c29490f70a464cac03240cd827e03b493980030a5243dc29385230dee1ae4995863f00ca052c0538017000614a40399143008a03340fe828b218a045c073856f133d03364498117028a3ffc7fd90011c7203347fb414b814e081a0a2c5291292174424c413fa1ee025c47480030a520194376932b043e208c3198dec8243085c79685311ff103b605380030a5203b42db85e881db000c29480a70a4213ec2f440a780d2000c29490f7014e04d4a1580c101aa13ac30640bb80de15c469240a787d6183c03285b5000614a4365807a80330ebc09480ed00020064735856b04fa29ba034c0bb0b7e2d0c03440998b7e1a1c1b04069a1ee025c0018529017616fc3ad80a701320de40348017044e05bc1d78fc315da29b2076cf7703f6226a073cf091ed604e47e340bb812e0de40348b1e814f025c1bc80690efe2c7a034c0690176450c87b80030a52029a05dc66f00d1029e2df875b00c9026604b837902de0852034c099181601a400b80030a52025c1bc90f7084e02ec05380e301ce3aec036822904ca10841128ff9047e3f3a073c1f91eee3b6412782411a4a3c4c76540e38cbe037c24283af02c2270a06fcebb1fbe3ddc1668110814f0264001852921ee489c05340bb800614a404b837921ee491c04dd1450619026604c9145000614a404b90f70d821bb404d8635016f0194995821f0d7d026e04c9145000614a404b83790175026634580830d160d146058069000614a487b80992856019204cc0030a5243dc04c865f084e026c04fd42111920a5204dc017000614a487b8b2301c619d4032842100de04840df8dcc8133005c0018529012e0de404d809903fa0a2c2138f08813714a444d81fd084e4e0c132409980063aec045c56b18e90206061916c80d3170c29080030a5243dc995816700c900f617586d9083d005e00180170ae2426a00bc069007a005c001852921ee020499591d70115020601e8069012e000c294837921ee0204034803d012e000c294837921ee273c08b8e7700ca3a9c03981cd0002075404988f6810304a473b81171e4601940cb807301da2c7a034c01713fd00f600b809700060de487b803d00d223fc47e890d1212159c48a4069807a000c04b817d06f2005c21190f7163e014c46b89f280a74d4c63a403d812e0de400b8423000614a487b803d010201a44e788fd025233cc73b85cb0266014c09a4069800643dc04b83790a52005c01e808111b61f9c3d0842306a6212403481988117000c29490f7013237ea040c423121228cc73b8133026a50ac029cdfb0c12006c06085bf015100f6001856b039d00ae27487a90f49006610a8e771d7604a40c94003800606640018159001b000c006803d00a621ac0cc8cd1012e006484d837900a643dc435842306a600ac2df85b90af606640408f0f044102063868a4880571a1c8e140198056066484d8019080218a200cc097213600641bc805310d6108c040868b027d020651c8215137a07fc1ac9143011500ae00c809706f2014c435842306a63be484d857b085a28e42df8ea9182a26f200cc09706f2014c87b886b08460d4c1fd80190056026c06f809f147627bc0408a38813f0d4c04f80b681bf286c280940a816f292c4f88ea905d62704716868b0aee43c4524409f94360d4c27a8c31189a27d44f48ea9039209b44da409b91fe2424487891105d61b5c3088ea911f60d141f2890a805723a4032401991d2019487b809700a60de436e886b0136010c2118e2908320144000909b11d200646828575088e1d8a00cc09721ee014c1bc86dd10d6082404d93990d7238a420c842311d24bcc04585010d7a00640cc83fb06a62424485848518621c34015809f0545026e02990f7012e0de436e886b1c52106402882092136108c474864b00ca286c2a9812f223e034c06083d705c600ac254842d1c4e15d4486405380a6250415981ce81030c6c42440698e0227f2029c11b21ee426c0cc80530e0228c2029c57b0a1a134c1fe8f051df2450ca1d90d9036d00f6001801783ae2502006c003012e06641bc8c768007025c1bc90f70006005c36d80b71c52003401e807b00f2030400d812f169a2c7c04b90f700f6030403c801b025e03148a1807311d2489c1bc86c116860204306866f02961bdc237808307ae444c746854b0082014c03182cd14d9014e3a38041126e) (ReplayFast.packedGroup 6 0x159402b803903aa05dc58c8199024231a20eacca90e1a32c20b9cab901b2000c04281cb0b8a16240ba83cf16c2310c61d84e7025205cc78c81cd1a81072e04280d926ce07545e983771676072c0eb41dd988a1c3462141cb86420f6c9208a210395075e0bc933c83ab0754320866483ab021406c8c0b01b24d9c0bb81d517a60104011803919622c645da8199188a07f419141d581b2197c65a41cd87ce00e20e5c0f30d5d06de21b938b09c1059e2c08038828b29fc0948aaa81ff2ae41e7400980820022074c4d3007102c62008038810b02140b380b101b306dc9b940d1957209d2058c0d901fe03a40e68377004602c404285e903ae034477340b1839a0ddc29480d901fe03a4001856517a6008c0eb81cb028a1cdc25680b0839700e44cb89991216135c03782c9228634620a2c039004605140378d1900e60b520a2c1990e1a072a07fc0d9039a0f4c2f4803906ee008c07f8145132e266448584d700de41f48a18db081ff07345e9803901d2036499e870d176a203c0cc40e981fe2c5c06cc1cd0072000c2c5858d17a60ddc01181d501fe01bc07480d883af045c08d897c81b3346402288e9228603620eac0ff1482276c51a90eb140107360bb81cc839f01bc19841cd839a06dc65c41cd81fe000c2b28039039a16342c581cf12622b4457f8b0b0bba21e4094809b0fce276c3a78f9e839f05dc00181cd0b1632340e7817726a62e02090c1fd0241073e00181cd0b1a00e42b280ff12fa2db42ee809b025221343cf81d51469073601c80030aca03fc0e68589010a05e458f899716fe31d42ee933905d6026c3ce879f1c5a201c3f284010a2632a43538cad1492197c655868f0c8d07360e681cf0109075638f8f9e839b00e407f8b0b16e6321c4c4884d039a045c04d879f0e3e203452041cf8e0600e4001856501fe2c7c4cb8b7f022e026c42681290f3e1c7c22e816282cf1c040b341cb9482217452441678e0a2f8207fc05701fe059c9b241b78dfe02120c6c449007105fe2258038824f06340934089863e1a0470786c3036e104428d86a280c7046c955403980c6022401c40c98dde0d5a044c7f70112000c06480630e0205fc2c5858d181e072c5e98bab15e243ac60441cb8fee0224001858b181e163406480630e0230249b6889483930bfc4c340df9c7e037c49c8e46837f14cc6e74145828a25242e78994837703c46a482568373129c25541b7881606ea0c6c6ff031906ce8a288e90c7d06ae1c6836515260b444e641a9a7da19a2067c0cf047100ee01d84328083010487c418f880607f4078818e813f22b404f40f186be03c20d2c8eb17e9066e13083ff1509065e385804c81e303c404d41958802117a078c05701e2008c380836c830707dc5a2825481e3026c02b80f082fb0c84332417b83f2127a0bcc703010905de380808482cf1c1407f41618dde196a0adc0032625053e3778dcc829715ec99b412181362232081c58d000502160428c1881ff015c3d74085810a468c65e4085810a197c3d78cb31976293c07f805700062c6c04d81fd111a048463540858cca1a043d780030dde15243d780030dde293c02b809b163601bc65b8cbb02962f4c5db82ed06622adc0a7808502b636a42108c8f10ba040a0adc6150836237c0d992ba810b021420d88f4829f015c58d814b0c3207b4118414b996e293c2518b82827f0aa46d141218b1a040e3868cae81ff15942c28571197a323c00687ae81db14f499540e384f209f47ea40df9c7e099c13d8fd8819b12e401d8fc8805703345e080571c5e00ac9c6858701c50336066802b01cd033644485c12482068407a938d0b0e0e0c44480ff019a03b481780de81ff2224066943a81db22241c1924101ea0334357850901c1038e651938d0aca17040d0927b02d232e444887ed001e2e4a070c5932719037e1ae84ea819b4e3444485c10b26069c2478d4a8057320408d8c8100560f541a980cd1782037c8a88b930f2e1e9c9b7877319b50336640802b01c2328c9c68565246232e4877874d019a1fc45c99297112205a487240cd87aa0d4c787402b81c2328c444884500562f041da83b309c6314403193210fce1e8406683b101c500ae01580e780ae38ba015c39d01c2328c2e0830501be2e4c04d802a81c34e342b285c1181a320402b809b1c5e03841ce80e717821eac5df92531971039e9c680571c5e039c5c98c0d1902026c2b28cdd1e1e32e2073c0e100ae38bc06f83b1178103866068c81271a15940708bc119ba32e487787e70f42003c02b8e2f0136038e4248b9281c30f5402b8e2f0702037e9c685651112170417688f30046037c6068c8100c61eac65c93a902f249fc25b8169177e0e741eb82c719d2298c562806f05bd037e01191510f3e1f943cb87a701be03842e0839d0d61038636285c1236a22241eb86c50796418206fcca311323202066c36706f902be0d580ae817707e40cc40b785e61cfa053c3b71bb9026e04d8405051902862c58b1e81370d7c1b3802315aa1c0408140978b220f72045d0f300d32104666405f998a08945c3405da2d20a6a029c6c9157901061ba8c36807b066c0424019a2b60f6a00bc6e11c51000e87b80170ffe00f436d80170c9a43dc04b80030a521b0405b4017812e000c29490f706f200f432f8017118a026a00bc0030a52028401e80690d82))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c10340879a5a0ec478f40518206210402b814b07ca053409c80931a7a33ec1c1808700a20b641f38613040d0f9e0818668840f16f4726820687cb16f4293860f0c12442c73480648577040438082ad8576045c15643e3a0fa166c7c543dd86be09d21e9c34503fa3bca1e8c70504cd0f3e9c8876d09d90f2e150835f0a410f1ea1d8130878312dc57442bf86e6036415f837504ea00b4a1643bb8b7e3a4a01cc45500710ede21e8038876b110c01c43b3888200e21d8c44500710ebe22380388753113401c43958af600e21c8c4d700710e3621f80388717113c01c43878ae200e21c1c42100710df62cc850a831316640c443798b324412042c5ad01090dd62d8808486e711a4042436d88da02121b5c5df01090d9e2f2808486cb179c04243618bb602121afc5b701090d762da808486b71404042402581e200920afc3f702bd096e078825a801b14a4006405980b205720e0c1c1166d028e05184128663026c7e8430786ce0cc20d6c0f1035904b617e812c84f303c45e1427781e21fd2071c27901c6390c13b8e4a81c7038c18343598e0a14421abcfaf0dde3f021aac8e90e910d4e04d84231db909e67ea8e3504f23f721a6c4d100710d2e17382d70576063c6424121824226121a2c1211199052e090814a80570484015425182420942077c12101dd0b6609082d8868304841b5433382422bda197c12126f50ca60908cee864f048431e410182420402191c12111810c8609088f286370484651430d82422d9a181c12115f10bee0908c5085eb04844bc42e9824226ba173c12114cd0b960908ac485bf048456442dd8242332216dc12119b50b5e0908c54859304845cb42bd82422f0215dc12116650ace0908b92855b04844d942a9824229d2153c12113c90a9609089fa8547048441642a189f6021214fc5bf045d0a66a10823b0c92228a14bc29715860b44548429785960b345f7429585962d4a148ca8305a229ea146c3ff00710a16583808485070904666427d9cfe0b9213ac5ab0109019e18e881f1759001600180390dee211403383d507b6309478c8005056e138a103c51b040e0e02130c3fd007106f62b48038835f0c140264195823a2efa0c5c3bb1ae905862df81628153193432b817680df01bc01c40058dde00140b0802301e209f40a980570f8a0efc6dd40058dde0a1430585b50b7e1bdc44486eb0b161634141818b00ae010413081af077e433421c864f037a10dc06280d50e6e007c0548221013e0654078800484c31bbc2c5865f0872193c06a82748317023486688f5219a062c0d784368317021401782610316008c7e68407051741ac832859b1f0d0a0e2c590cd050a182c37b8283086e4c3c9214283805e0fcc1fa9305092a0a0a142c58b05060b148b58023005e47740b042838dde1d220cac73d032a1a6a0ffc1ff062102d605a803884fb026c0b0427b8262019213ac2210e9109ce345836084cf2f743808bde84cb2ae41fc403b957200ea066cab90199098e55c834084c32ae4212425f95720e4202ccab900b1008655c802084af2ae47ed424d95723782091cab9024502fe55c80be825b2ae4096424b95720b9a124cab91789057655c815c84832ae49d141f3957207ca101cab9040506f655c81bc84632ae4868422f957246d2113cab92781088e55c8e4484432ae45d042179572260a108cab92181083e55c826283c32ae40f0420795723542100cab91a5d07de55c944682272ae408941ef9572507a0f6cab90aa1079e55c871283cb2ae49ce41dd95720bea0ebcab9214d075655c90fe839f2ae446541cd957207ba0e5cab903c905e655c90ae82ef2ae435f4175800639d2026c35b009905ce7cc8f6d0b363e520b1cab90df1052e58981171325051609884ff0a4904ae55c86e50f0e1afa090cc35272903662dc808480cf2ae4033939c819300547d5409f8f8a051a042d36700ae026c0a2812108e203640018565007202142c4816309a2139c04f862507fe04aa04fc121007203241fe809f01b2000c2b2805702e6276c0a589c082e7015c0b98175163105ce090803901920ff40b180d90006159442a87e30f8e092a064c09f01b2000c042858900ae072c01c8b6d15fe2a9463482eb039e28d204fc0d9000602142c4812100ae072c01c817307fa2db457f8c650d12197c51a809f0192319a0b9c16301b2000c0428589024211c40e581730672197c11d8c1f01b2072c001865f00ae05d45c08b19019232d20bac70d02c505ce0908471028a139c01c816309a2036400180850b121594095c4130255058e0a280d9000602142c481210aca015c0e5803916fe2c7c99d8c74810b051402b8b1f03960514090803902f22dfc0428ca9053e2922042c14503962dfc175808501b2000c2c785c5007232b405c8ab5039e29220a2c05701b2021404d85c10396000c2c581750b1a3c6401c814516da28d40b18c56828b2ae402b80d9010a026c001858b0242159401c83fd02e6046c42a814b0fce1d3c9d181cb007227040a28f9e82e7015c06c8085013617040e580030b1605d478c803915a2276c585816380de04a43778d368297072c01c811b029639c41758f4e82430364001856500ae072c090858b0b1a05cc5b08af5186630ec175811b013604a4905874b039a058a0b9c0d918160212090c08502e6077419080d90006) (ReplayFast.packedGroup 6 0x1bc12d402597e60094015c0571de5009666680250e0200ac14f82d68057065c0128701010a4424015811f17e600d4173808f83f246cc0bd4085810a00943808bf3006a00ac18280d106820d2c8bc811f069e0ccc1a280f102ae1a24164812709ea0984626408585da00ac18280250d9a065c8bc830b199a1c043cf87e5010a0b7c06880970681021601290bf05da01bc183404d81b20512015c28317e60094666834f221200d42e080f103f20b34188879d0f1a0a0404781a6804b06a4049816f01262e7471785bf17e600d48bc8345004a03fc174802b057a0844172804d107e040405581fe80570c6c717825121d500961a28b9d1c5e16fc5f9803522f2009415e8085005606bc1b080b1186102165ce8e2f17e645e42df8025057a0bb41a282e901520d8406880b1010a0cbc2b2847e81530ba45f991790b7e009415e8b9d1c5e13d40b580a9009a0b6c37d819481530ba4717803504a2370a049cbf300ae02a45f98ccd006a45e417d8e2f0176090434482e904a2049c27a82610126313415e8157056502ee7178bf3199a00d48bc82fb01761aa40cb830b0f3e1f9404b40bb85ca38bc05d82fb22f209847178bf3199a00d416d917901960c3c0b8879f06361f9481a851706ba0d842b2802b167a03ba065c6ab05d6145415987e700463a1a054cbf3199a0bec01a834522f242fc0c780e6810b0d6c0428275247e156a049c2611861015600181030dde015427385c3182a08ac1ed40558006015428d810d0cbe07dc377800d0db60f540548d091c3a509c84e83491e19015600186ef0db6015c0fb810d001a026c03486590c9634241ea83db0402149424e91c301261af4065828f050e01540f94201801a146484e8230821b000c37783d5018a015c0fb80030dde026c081800d0db6081c5e98def040201a4866820f08660fcc1ee82ff021a04ea100c00d040e000c3778bd31b2a0d52054c0a9067a0802103c0570206026c00186ef03ee081c1aa800d01821b6c30d8220840f0314060800d00d2433421983f3005e1a444d88def030a0d7c09dc13b051605fc2174069824201a20fbc00303cb1bbc2a441e19eb635ac1da8d68838f04ec21783b1038741d47c4859b20dd04860908da70762418a090c3b702fe36a205ec0511db902be1ae836b0109009602b8163004a15f41bf802501720134141800d02c600d406883db051e3ac4209832707a60d4a012c0bd001a04846668157056602bc14f834105d645e41948199004a0d1427781048243055c5f980af02421c0416f81c301e20d3a0e1c7010592047c424879d0f1a333414f834102f60d3a090c0af001a00d4386812081c70bcc07140af9de62fcc6668035023e0a7c05380ae835306a416e41c186220c3c07882eb0549038e4c0944d0731022e5ea8d03075e038a034d0671b5a0ecc838400d811601a42de8589001a39d20dfc2ed06120e243ce816902d61e34150835f04fe0dd4048837305f506a638182da83430a840ee86e30c360d7c3408c01042e0db46f4419b8a9614e405a4157801e2fca05ec1570d0202f20abc1e5199902f66668283186e2fcc01a800f0179052e3048b39244505161ad808506ca0d9c694413b87c641e2082c105000103be08280ee824f0d740b1412389260f6a08bcef3074a1c041779109217e094471092fa820b029c08f4101806a003c1ae81630d02015c05ec197017903860708303054e0aa471782cd02090386188879f014e1ba205ec37f042a049c75840af815e0002055d1790f3e1f943b540a7a21202441a04097872a098428b40519a320ecc76f40498162066c146811712e500d6028805714aa00d42e09241271a024c3778035009201440704049848217040d081c12482182c07a938d0b16015c2408049001e079424780ab00360de41ad8274809317041bf8092806b17040d092410092025c06180c501e60f5c1ed80350b160ddc05e4035a482025c07983db006a09042e081a12482025c07983d707b6029c0078337065a043c0bb92390351029e0ab914b071e0cdc0fb4097809201449208097020221142e080930702164c2f080a6820349042e080930dde012204bc04907aa1bbc028824107ae0b8c2e081a10386462415a804907aa211468383ab03860e042c9854106c20d4417e8378810f07e485f4049810e0f5c92093770b8206840e18b3903ca25fc024801b01ea12cc00188451a0e01941bc836127c9021e920937701ea170459c8845014e12cc001838080a3040c028808700ae0aea049c3db02c603cc22b4087908216f4920807303424f943a440518b7a0144305810307ca0e048a18087012619a4333863b0111024e2de860b00ae040c420945f0d6a1af4150824d0126025c9208d4b001e123c0d0943b205d025e0a585d30559024e0df80931a8a04e46b7409387660534232408780a2040c1c08841043e30b419d88410b7a182c08183e5010e051406080d503c22cda043c51b010e05da028c103108216f402888172856071c0168027028a19a46ff8666810f18cc334405187ca180c42085bd00a2517c35a86bd0246021c04b809308ca05fc1db8d688127053409c8d3b076e34f2043c05102064514813405191d2210484b83e50c06025c0288103105e352a028c10307ca015c4208101029603a40288087027635a41c182d90cd2146c3098f630822)) (q (ReplayFast.packedGroup 6 0x2c0c3438383163e00d42df8099074e275c0378d1e8073015c1cf8057010e036c03784a5001e021c02a80030b1e16fc01a8057019a0e0c01c88791266026434383a71a3d00e600783830daa000c2b287e30fba1f1c3f48039173e14d2066c00f010e0154001858f0b7e015c06680e101624dfa070c00f010e0154001858f001e16fc01a805700aa07a49bf800f0006159402b85170e021f8c4f3887126f10336007808700aa000c2c7803500ae2c445828199016222643f1880103d221dc53940cb9a320ec476f40a18b162502043c00f00ae02840014055801e000c04380550a3a03261f0816281771c044914087801e000c0f2800f050a015400186ef010e015c081800d013601ac05d8069219a10e421b80d5005e513409d40bb801e015408186651fd6139a05cc09b00d102b605f82650781027e07f84e6810f003c0818055010e05f42734087801e000c2e28f1900ae026c3778055010e0034034843907b646245388664811f41b483f83b720ed00ae015828a810f003c2e28087238502361c880e91455021e007805507c101fe020807f010e03c44a04087815a021c4718d3e810f021c049808f0086369402b80ad000e027c82a808d035a484c0a4905b1eb202e2046c07f03320324046409f810e024c04780431b4a008402b80ad00fe0ea41d9817f20ba415c82d80cd24261f0417b80bb026e027a046c08f0086369402b905b0762415c0468f5902921e22043c093011e010c6d2808720b60e2c1d8905d20ae151c2314087811e024c043905500fe03262738489090e4b9205dc093008602b404781ad010a238c0034087810e024c04780431b4a008402b80ad07520ecc0bf905d20ae416c2a392130cb240dc1cd809e810f024c04780431b4a015c05d80ad00fe08f4003808720aa05fc82d9213035a0602043c08f0126010c6d280c920ae02dc00680ad047a008402b90ad20b60e2c82e85470f86021a064c0ad047a001c049808f0086369402b80bb00fe0ec482d9213035a294c02b8df6816f4e2c45980b720a902ee04980ad0c8208f4003808f01764f4c20d88f50cc902ee32080bb098e1a7205dc08f00863694320905707620cfc82d40ad801e02b415b9009015a054c1df409380ae024a05cc3b120ad02de0bf905a815b023c06493b4811f0e741ea808e8157197c007409196aa0b445ca408f9cea01fe007809100ae0104047885d0042010c0ce87c501e20e1c0378daf0b1a1a6c03f873d0162060c6d3407f801e0244020805700421f1403780f10086023c106865f05c22a1c45689271b3601fc054c2cd0529024602b8090814f029c0548db707524232054c38d076636f2053d0891b6a0ebc842409180820244049c021077d0246020800f10ba0c5c0ec813c811f003c86780570082010c04886db0cbe1bc42c6808f0d361f1439e80f100de02c46bb8da703f6104c5a28a868123003c021804100ae433c42e808f0f8a30e4078806f1b5208fc21c81490485023e00780570086010486783bf10ba0c5417b8133028d021e13c809e810b03c46d28fe1049e40da021d007001e01cc020805700420efc004914502ca01e403d9227001a1b7400d80c30182061418c86bd0416044c0218e131062246400a83950dde3ee2021c69b0f162a1c08c8186805710bc1d981c28043003c0ed82f300ae01041e29269001e021400482f30dda00ac0068263010e008405a8043040635cc2828c610cca176437b808f02be490a047c05722e6021a021c20304624cb2010c00f0dee0bcc04280090dda080c02b80410112023c2df83cf0f8221bc02180eb0041023e273943b02f249f4075855c8113003c9d781d709cd021e007808505e6002437682031ae6058c31c8665169a088c0bb8205010e022404780ff1c19023e007835b05e6088c0b18057008202dc071866b268a1822044c68309cd021e00782f3010a002437681630c7219945a68177001a098c015819b0c0e329a042c0750057451493440258b7a05d400740198c1e50ec0a5400f97e6009466685bd001e02e4334400f999a006400781008033199c30d80850032009400782a1199a00d402b808700461b8c0bb82e5064238bc15e802b0332068415f80ad05d207e410a809301c206fc7188385092638ca043c08500ae0064012800d05b60c6c15e81170565021602b8ef30cce186c00c8025001e0a84666803500560afc0cb9109217e047c0478340805733346368668803300942848ccc801f009466685092212003c07f80190681003e6668089001e008c05484f7006a00ac04390bf023e0ccc1888dc30f3a174c3c1808505b50226044829f199902160fc82cd0109022600c805706060bd417d830d217e029c195401988e200640448025199a015c006837f07aa0f6c6a58c252312418491188888113065c02b8ef300ae333401a8471011242fc08f809100323334238803500ae07e40e080e10f3a05a43c6827f05020974163839702460e62044cef3010e0ccc08f816b01c1006600c917b07720f5a00cc669011202ac8c486670dc6184c00c829c8157009466691890cce1b8c2de860b0cd212e425e861300321972044c025001a33342de84710296015c00780352446182c27580f50cd20224923837903460412044c0250112199a054c025001a0a8a04bcdaf20d20ecc839409385ca0bec04882e8810b) (ReplayFast.packedGroup 6 0x53e0a7800e834b000c0d241ff800613220fbc00308e507ce00189dc8357000c0d541f180060d8a03ec00300f902ce00180b283d3000c1924149800605220f2c0030435077e00187c483b7000c89241d988ce003a0ebc0031185074e978800e8387000c3b641c1800619e20cec003033906fe0018742836f000c15541b18006207a0d7c00312b506b69b0800e8353000c40441a780061e2a0d1c4cb001d068600182b88337000c39e41978006249a0cac003150d063e00185108313000c34d418780063a2a0c2c003281d060e00193cc8303000c9c8417d80062b9a0bdd3b1001d056e0ad800e82f34c140074175a466003a0b8c85d001d05ae96e800e82d3000c90941678b16003a0b2c6ed001d058e375800e82bf1b7c007415d8dba003a0acc6db001d055e001826682a7000c481415180060f0a0a6c003077d051e0018bea828b000c1de414380062b8a0a0c00317dd04f60018b528277000c170413780060dea093c00314250496377800e82471bc4007411f800629aa08ec0031371045e0018b54822b000c5f6411380062fc2086c58d001d041e0018ba6820b1c1466b40cf83aa033a081c63b14a104061ca800a81f3046442f806c81df01fc04d40eb80060d62073c1990e0202ea072c07f013603946d68fb1029a3b8a072c00f00fe026c0398e551f6223a403c914500f6489c771906700363f9c06180c1207a054441481df20f613f4702916b02621cbc18e86df20e241f4294853d22721de41ef84b108560b4c320815d000d00de007800301ca1994006800901be16342de837b006e1ad4687801881cb000c73a8003001e1b6c006800906f600da071c30104d20e4a070c00f0aca1bbc1ab8f5b07663eb2004c00900fd037e00780030542135473a40d9801e01fc006821c8177000c3b740a1872a36f204ec38b1b510256012800d036d018e1c381671931015e0018e7480ab23a4142405180063d9201dc00307a100de46a800e806b003c0378d190dde3492015c00f0b160d741b086088017000c7ba400583fa02c40314003801e000c3778037001e002c04a80350a52015c04d803b00aa00ac00280030aca007c68c80711dbe01441c183428017003c01a852900ae026c0158bd3003e002c68c8ee3019601c69c588b31dba05fc7714035801e01c402b809b00aa00ac001809d0b1e00d403b409d801e01c402b80550006162c2d7809480ef027400fc8e9228601ec03c8edd1dc6031400f83b7086a3b7a038c199001e000c05081588057015c02a803b0056044404a8198807f03c4058812480571c3401d800500ee0364005802b0176015c04d8ee301d200fc05880711d5223ec48680d1120d00fe06c800b00ee00ac02b805501363b8c07480bb144e00fc0688c74807f003c02b809b00aa197c0028215007e3ac2038c00f000a000c2b280b100e21c0450240d9801e02ec03b803b000a000c2b2805700aa2f4c3808915147e27f405882eb013638b205dc00f00ee197c3144077801e197c01d800500ae015403b81fd012a00d412980bb023a4aa205dc05518e102560788549013901de01b80f11d62451404e403780ae015401a85ae805700d401d800500aa361c63a400b801e00ec02b80030016217401a86030c0a026c8a1802b017a00dc91f8330806f003c01d805700aa026c01a80032286346438c803700023a7407286031dce06c442e85f507920b540a081d31cda1d84396809508e243641e3402b9dce43348e88ee1005e0fcc1578dd704e9002e3e0877b001e139c0058489090e11ec24587c100463054015882700ee197c319845880ef0f6401d805504123a0c0c290df00ed00ae007803b09ce002c2438c15004611ec24584890f82035c25d84bd03e248ac115803b00ee18ec01540778076015c02a8e83289200ae16a80df0175002e01583db01f213b427390b9045615e400586648057003c27383db0456428434591c30f82139c01d847d01b20f6c3bd818900ee008c01540bb8176248206dc7670f5a0ecc67e40cd9fca3f8c1d98d76813b01bc68c4099813600aa043c3790a0a041c2b1403b87b6027401d81152482139c01d83db013a04549208099010d02e60668dce8133015c04d4087801e0f6c04e803b21760154001858f04aa01a42a387488077003c04e83d500aa000c01d82410b1e021c20990d90c66155c0e28249025d021e01d82410a92027400780550006163c2738057013601a42a3855680770f541ed82b7220e003c02a809d00760f6c83083d5223a000c04392410b1d021e00780550826015c04d8069000a000c2c5853f010e08b40378099161a270a01dc00f07aa0f6c04e911d056e015432f803b082a069c0cf86f7251e18cc008403b87b60f5488e803b17ee18fa01dc00f00060f6c8c4809d20c2015c35d8617007602e204ed28907aa0f6c15b809d05c503366e4859b1aa502662098fe31aee01bc1164087842a3f8c7d69067103641aa002c00f00061bbc007805700aa021c001858f006a026c04c8edd000a01bc68c804522863b7c1db8ee2800b001402b805513a90266007805700aa021c001858f006a026c00288e90826346432f806f13c24e2c4ec803987063b7a002c00f010e015400180390b1e1bbc007800521e100e60668057007202ac592800f0072033432f8057028500e6066808700ae015401c8afd1602))) (q (q (ReplayFast.packedGroup 6 0x3c40e9816b00ce40fc13b81ff040208fc045406781ca03c40b583b5031a019c83192910c19019e07280f111d2011a031c16b1fd20ed40c68fe527163f8a01bc07f013600da030c0f101cd00f60038279007a065a01bc0a7006e048c33286b30d1206ca01bc0a702d6011c07288b3006e19941f086330352029c02380e502d622cc01b80570cca029438c863b07c20a6a023c16b00cd00de0308096800705ac03f817d008e000c02b81d3024605644648149027606143328439014a2d2c59680370371011e001804700c603940f881e902c1018e0b580a7000601fc0be818d076a019c07b9237217210a4831404782d6018a001c0a7000500c61da838d075e039481c910b1b35000e00181130e1e335a001c003008e0b0406b81d3011201fc0be9037207e08ec0f5803125ae05ac1c9843b283614b40ce4089808e074c11d82c304d606aa023c0a9000702b405d807f02fa001c112808904ee05ac0e98b7d00060e0c0de903b012a011a044c0bb044a199403f817d236e44c431d80e5018a0964044864502d601fc0be80bb0872074c001903a815b02ec123807f02fa001c11280ad1b36055476840ad8176074c00140a983a608f2046c08d09ce0392053c1590245027e3808112813b172c2e9835d0c11022e1c190728113420c0c6906c810f0be40a84067810e019c9c5809d20e5021e043818d0716369a043d06902fe36ba033c3b5076236ba030c0611b520ea48314061871a0ebc6d3405d869a019a015c60d00ad00467888010805317cc1a6839112ed004606280c1006200b400e8087086a0174015800d004a0044340868303920f2c20b944d0032027c05a401180ba09c400e8029005a188404380108057021c33280c50062021c21a802d005200746988061016a03d4015863f0416139c9208061003a00a40168d31005618fc37b808700ba03140188435016a082c2738609004203040538031005a007467c8cc304be057c045402b810e01840628031086a02d400e8029005a34c431c808900ae029c018801d0052017418081e3005a0304349860901ba23c4a2681cb02f200ac0b2875b00e9029e0c084af03a5018620a815300c1022e09780d880c318dc20a806104ae03f2030c05d018a00c4043843501f603cc05a80611d0618ec31b93070275018601280c50062021c21a80fb019202d202ec057003a00c4014808b199e057c043802d00ba033c0e681cb262a199202ec0c1005a02a41bc808b0082029c0628031010e10d40618029015a18241dd87c90c1a1bdc2e0841515d203d434e805d01ce01bc05c80db1bb6018469240db872a0e340f281e0815b02a4018802d014e0df42a68064815300b4060835d0c120d8413d40a7803a00c4014808b199e057c04380c1005a003401280a70346060c0a583510542033a053c0a7010e1994343881503c60074014802d1a6200460618010814f0034045801d005200b40628031010e10d427380b51a5634c40af80c10335022e04580ad00ae0304053800d004a12d406c40a7818a00c4043843501b603040618145018a00c4043843501f6139419c8415014e077c0c4819500ce09840f082cb01520b340d2406780ce06c45b440ad8116021c0628031086a0304016807f00120594097800d08ee02b406dc66f082a02d2056c009001a00c401684e5082a2d22045c665010f021c341808b006200a400e80ad060209c41c940ad815600c400e84170116021c37b80ad014e02d407a84e70c12038c087888102b6036c0d3415b8d7a00b41198d570a9a304a071c0ab0062007420b80ad016a03d407d808b014e021c37b8029005a18740ac81dd03aa07340e581b50a3e02440ef829303c205b40db83cd031d02b604386f7005200b400e861d02b2031401884330bb2038c27386090a9607b41b081dd036a02b433f40e3810e378c02b408b82b2048c0c0833500c9021e045817503f6021c071815389ca015a071c4e702e20cd41f54087815607ec0068e8302ea03d407d808b046600740188029199e0104016861d02b203046ab81770a9a056c1ad8369014e038c0438173033e036c273860900ba19c424281b70176054c1d0890081c702ac0188029003a038c10a821082e705d42728029005a007430e81590062022c667817703f608cc6ab815b0a9a0d6c020800d01563a0c07a80fb0182021c0cf80db045e02fc02e8671090a05cc0db818683f7022c119801d006200a466780c1005a07ec0988d5683f7022c119817501ea03ec02080ab030610741f7821482eb0074014802d0c3a03040ba8159033708840324175811602ac0068e83016a01940adc54f03b9022e1078031018a022c219854f00c9036609b8074811702ac0ac808b1d0603640ad408b816a03ec07a805d016a03d407d820f015603140618181014e05d40ef819b032a07ec04581b71042085400480bf16a106de26c899b075e0e346bd408ba842238c04541758d7a02ac014802d003a18740618021042a08440ba9421036d0846329841c83c3367482483af2099003e0f0838b0762003a107c029005a007430e8159006206d40ad411d8e0a0472105c6870cc902460c480b10335000e00180908153000c054420780060a22007c357001d07860f0800e840b000c148418b8006062a101c00304f90806001829680cf000c03341d18006074209fc13f001d) (ReplayFast.packedGroup 6 0x23d4340861503664b5c20d806f072a0e1c019800b001a07fa019cf811b11003e287800f03c900be4e48142805b001c34786410d1a0664332806f27da23d4340861503664b5c20d8d930c8a00ca000c68f033201bc02080510d1a00ec34781990d0a001c36786410e0a041c01681f503fa051c47a861503660c7c20d83fb008e055c006800100160d6c08d802e808f0e0c1c38dcc805b1a3401d810703321a140038641005a06ec3cb86430c8a1c5c2788047028e23d430a81b3083600046e6838702ad011e942802c80771a1400387df04da011c013803a808f1a14136818a80731a3c3828039001200340058043063a024c0108199034a01160378395000e36f201cc70500721a3c0a1403d80de028201dcb4700c900e6182831d003900d60308034800304ac000403780c204fa019c14f000100be0308c30805b01848a6402980c20c42013c3350001008e0208092803b04dc000401b8236047a009c06f1a4a345c1ca81e4801f00942934007824a0002002c7010355000e38289708003001402b8171004601fc07380010006001c0229227228a01ec00788e9228602ac060801301ca04c4329808f003600a41db8fe320721a7c018401b91d2001403d9145244e01cc0ec807f1b8200741398ba30092226a003c0030002039c02b874902e24f9409881db000a0764011807f26de04440378d9b1ac6353c1688191040d000e0738057000602ac003802d000a057c0f393d50259001e02b80e70c2a000e0028023003601e417e81d900fe19944628209000e000c121817b04620adc0b48068800f0014332801b00f200bc013815f046a193402c810b0e91000603f805701ce00e40198203000a199432081d902e2008c01b8eb1000e01cc02288e92286000476f8edd06260392003c00500463ac468c805b048a05240ed80070cb22e9406580e48073014c073403381ce015c0b8803b006602ac0078038807704ec002802300fe189410a803b031e07f44e48ed0807700140118eb0807304ec0028171004634647688071009600e40ff4033800a008c09d80b31da1000e0028003049614f4330401d800a008c7a38edd02723eb2009c00502be0d2417c80c103064c6a007c00502be01ec03c80c30182007400d823902620d240438346800b0014001807f008e013c006815d02ce151c2a1853d143600ec04d803301ca01a408182091d06104c09780d30182076c0e7804d001e090c0e381870026067a019c003009e01fc04d80470076001429e854702ce057400687c10102139c0eb812f039e08244628033048603340c3928903a100ee02780050006059c01d87c1025e042430a822680770014001804f0a8e059c0ae804700fe039404d8069015618ec31981ef044e001c084803d025e103c20480c701a603540e283010d3a00ec0ef93b4809f0014099802f026a035400180ed058a4a54023807f0866013c3e0943b017e0434057816f04120262027c0050266042400180ed02c605dc072861b000a04cc017813501aa10cc001810901da058c0bb804700fe026c33286330241011e27e800480670384001402980fe026c7a48faf02723b7a002c033128200cc00280290e9201fc0f98073244e01ec8a28079018600741d682370b5e3de2002c711000a013a00fc2cd04090016014807f000a002c00681570136007c094806f1a6e01cc1d6401f80aa0662002c047003e000c2b28055033202ac002814680ab0e4407291430e91013e386813c803f007c019805501de139c072803d000e19244649409115a0a640278199010a01740e0405581fe00a2027c0e5072207043c4403d807a013c046839108f23122027c199189e08945b2403d869a03a402f8198803f01cc03f809b005200cc00f83ad0b5d00ee0a6803c805300ec019874900fe026c039807b00f2450c02a80c100360394a2682d511da00a201dc0330076013c03f85af00a703c40558076809f06640198a58807701fc04d80330075011e03f9140807701fc2d7807f1d3a06bc00580b11dba23a4198403780fe026c8a287bf020602f468c8edd23a205fc072403380fe000c0868037013600cc7368171015600ec023800b00a63b74058804e80a7000c03f809b021a104c5288eb101a2064a023c12902ae0e8c05d8c9d162a00fc631403b806601fc04d8edb0e92060403d4033800601fc01b809b021a05c405580330fa6226c023800b01f202c43a488e9035900de03f809b006e05c401d83710872070c05b8da4808f1c140d0403b8006043403f8033008e1f4c0b8803b1e9204e47d7403b84520e0c01d403780fe000c0868033006e03bc023c01f0e9100de3e9806d0746081c08c800a8067170478c874880631184029400380ae00cc00186011686074c0b5942b00e9000e01b813b014e011c01880030706012e10089c7024e0b3c0cc403181de00c481f4003800605ac01d4047806e00cc09d80ef014e05ac459804703fe40ea023c0ef0066029c0b588b320ea02740014033814e01fc04d803700fe00cc0728003008e01cc008813b0096395c08e404b81ca00cc025819901d200dc09d804700ae01cc0b583b5031a018c9c5903b0cde07da031c199006e04ec33d81f72071012e072804700fe00dc008806301d6000a019c05701ca03c403f8037008e019c008d13104264434923804b002200ca033c0370276)) (q (ReplayFast.packedGroup 4 0x62009c0190006008c01080430082039c0168044800b001c6e34003800a000c0558013020a0502009c00301560014387809e8007000c073801900a2046c01f400d801a0242008c00d0145002e0068188800b001400a8002800b00140068100800b039c00380050d12014403780831a4a046c00c4005801a0014028813b0356001c0058aa902360e5476c400b801a014400280e7035607e4008879d0052046c005401180de1e0c12d4005800a039a007c3950021001600c800100a2046c0068007027619041ca806f001e001400940158032014408d805101ce48ec028836f01cd0046037800f801e06149138dda801f414c1378036800b06ac0078033000a0034073802f0016001c8a1801d0236009c008821500620862008c00d0016001c055802b072a012c8f280011e15003e007800d0016039c0038043002223a41ca801500763aec08d801b00fa050a01dc31f031d005600389c9079a4cd2007c0e7000e00544748fb91d3e003c7da40398d1200240038615063e19dc178926a806701040a68181226249a2016c02d10fa4e9a012c06f006d0066006800a8007000c0df8114801b0034003802501be00cc03588ed003100ce00380250c12015a016c1a50279000600080390d1e1c1409e40018d1e000401686410d1a066409d866527da) (q (ReplayFast.packedGroup 2 0x2c1ca80050156000416880250276083401c4005800a1992000c0030026039c0208021002a01bc0058395000e010c05581970562364c11281170002003c163801f041a266a002c0030086001c0208021002a002c1ca80e700de00240558017001a001400880350232069a00ac0030046010c00380e7007a) (ReplayFast.packedGroup 0 0x180410086008400980e7002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30764 : (runProg 6 (evenMask 217) (s30764,get4 s30764 0) p30764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h80 h84 h94 h100 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30764 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,Z7561,(R u1 Z4 1)⟩,⟨Z887,(R Z5107 u84 84),Z887,Z887⟩,⟨Z1726,(R Z5663 u100 100),Z1726,Z1726⟩,⟨Z2482,Z6906,Z2482,Z2482⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4284,Z7763,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5216,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1954,(R Z5786 u120 120),Z1954,Z1954⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7055 u74 74),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4907 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5376,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),Z6717,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7155 u74 74),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z641,Z5016,Z641,Z641⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5485 u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u12 Z2260 12),Z6801,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3509,Z7311,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3863,Z7601,(R u65 Z25 65)⟩,⟨Z922,(R (R Z5132 u84 84) u100 100),Z922,Z922⟩,⟨Z1773,(R (R Z5692 u100 100) u127 127),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6933 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z290,Z4396,Z290,Z290⟩,⟨(R u7 Z1135 7),(R Z5267 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,(R Z5810 u127 127),Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R (R Z7074 u74 74) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,(R Z4934 u120 120),Z493,Z493⟩,⟨Z1355,Z5401,Z1355,Z1355⟩,⟨(R Z2185 u74 74),(R Z6742 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3351,(R Z7197 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),Z5037,(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨Z1557,Z5514,Z1557,Z1557⟩,⟨Z2330,Z6834,Z2330,Z2330⟩,⟨Z3570,(R Z7435 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4092,Z7697,(R u1 Z41 1)⟩,⟨Z971,(R Z5157 u84 84),Z971,Z971⟩,⟨Z1822,(R Z5722 u120 120),Z1822,Z1822⟩,⟨Z2613,Z6973,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),Z4548,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R Z5302 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z5841,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7097 u74 74),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4954 u100 100),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1384,Z5426,Z1384,Z1384⟩,⟨Z2221,Z6759,Z2221,Z2221⟩,⟨Z3390,Z7243,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z745 71),(R Z5065 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1602 u127 127),(R Z5584 u120 120),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2390 126),Z6856,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3649,(R Z7470 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4156 u84 84),Z7740,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R (R Z5186 u84 84) u127 127),Z1044,Z1044⟩,⟨(R Z1895 u53 53),Z5759,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z7006,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4648 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5346,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2055,(R Z5970 u80 80),Z2055,Z2055⟩,⟨(R u121 Z3058 121),(R Z7131 u74 74),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4991 u100 100),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u12 Z1404 12),Z5456,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2240,(R Z6782 u80 80),Z2240,Z2240⟩,⟨Z3470,Z7273,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z840 65),(R Z5083 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),(R Z5629 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2432,(R (R Z6886 u74 74) u80 80),Z2432,Z2432⟩,⟨Z3710,Z7522,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3822,Z7584,(R u1 Z12 1)⟩,⟨Z899,(R Z5116 u84 84),Z899,Z899⟩,⟨Z1744,(R (R Z5671 u100 100) u127 127),Z1744,Z1744⟩,⟨(R (R Z2503 u80 80) u128 128),Z6912,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4324 u100 100),Z7772,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z5234 u127 127),Z1108,Z1108⟩,⟨Z1962,Z5790,Z1962,Z1962⟩,⟨(R u126 Z2816 126),(R Z7059 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4911 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5381 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z6725,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7167 u74 74),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z649,Z5021,Z649,Z649⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5493 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2271,Z6807,Z2271,Z2271⟩,⟨Z3521,Z7355,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,Z7614,(R u65 Z29 65)⟩,⟨Z938,(R Z5140 u84 84),Z938,Z938⟩,⟨Z1790,(R (R Z5699 u100 100) u120 120),Z1790,Z1790⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6938 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z295,(R Z4474 u100 100),Z295,Z295⟩,⟨(R u7 Z1143 7),(R Z5276 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),Z5817,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),(R (R Z7079 u74 74) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z503 12),Z4939,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1364,(R Z5407 u127 127),Z1364,Z1364⟩,⟨Z2189,(R Z6747 u74 74),Z2189,Z2189⟩,⟨Z3359,Z7204,Z3359,Z3359⟩⟩,⟨⟨Z705,(R Z5044 u120 120),Z705,Z705⟩,⟨Z1569,(R (R Z5529 u100 100) u120 120),Z1569,Z1569⟩,⟨Z2339,Z6841,Z2339,Z2339⟩,⟨Z3591,(R Z7440 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4116,Z7705,(R u65 Z62 65)⟩,⟨Z976,(R Z5165 u84 84),Z976,Z976⟩,⟨Z1829,Z5733,Z1829,Z1829⟩,⟨(R u116 Z2640 116),Z6983,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4582,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1191,(R Z5312 u127 127),Z1191,Z1191⟩,⟨(R u71 Z2023 71),(R Z5850 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),(R Z7102 u74 74),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4963 u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1389,Z5433,Z1389,Z1389⟩,⟨Z2225,(R Z6764 u80 80),Z2225,Z2225⟩,⟨Z3427,Z7250,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5070 u84 84) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,(R Z5588 u100 100),Z1606,Z1606⟩,⟨Z2396,Z6863,Z2396,Z2396⟩,⟨Z3658,Z7490,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z141,(R Z4172 u84 84),Z7744,Z141⟩,⟨Z1054,Z5193,Z1054,Z1054⟩,⟨(R u117 Z1905 117),(R Z5765 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R Z7041 u74 74),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4672 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R Z5352 u100 100),Z1235,Z1235⟩,⟨(R Z2078 u100 100),(R Z6138 u74 74),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7137 u74 74),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z599,(R Z4995 u100 100),Z599,Z599⟩,⟨Z1409,(R Z5463 u127 127),Z1409,Z1409⟩,⟨Z2244,(R Z6786 u80 80),Z2244,Z2244⟩,⟨Z3475,Z7283,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z849 65),(R Z5088 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R Z5637 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2448 u127 127),(R Z6890 u74 74),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3716,Z7527,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,Z7591,(R u1 Z16 1)⟩,⟨Z910,(R Z5121 u84 84),Z910,Z910⟩,⟨Z1758,(R Z5678 u100 100),Z1758,Z1758⟩,⟨(R u57 Z2509 57),Z6922,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z267,Z4342,Z7788,Z267⟩,⟨Z1118,Z5242,Z1118,Z1118⟩,⟨Z1968,Z5796,Z1968,Z1968⟩,⟨(R Z2848 u53 53),(R Z7064 u74 74),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4916 u84 84),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5387 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6733 u74 74) u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7185,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z653,(R Z5026 u120 120),Z653,Z653⟩,⟨Z1490,(R Z5502 u127 127),Z1490,Z1490⟩,⟨(R Z2291 u76 76),Z6813,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3545,(R Z7400 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4052 u84 84),Z7634,(R u65 Z33 65)⟩,⟨Z954,(R (R Z5147 u84 84) u127 127),Z954,Z954⟩,⟨Z1808,(R (R Z5707 u100 100) u127 127),Z1808,Z1808⟩,⟨(R u116 Z2587 116),Z6949,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4485 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),Z5280,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),(R Z5825 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),(R Z7085 u74 74),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4944,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1370,(R (R Z5416 u120 120) u127 127),Z1370,Z1370⟩,⟨Z2207,Z6751,Z2207,Z2207⟩,⟨Z3376,Z7218,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5055 u120 120) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1580,(R Z5550 u127 127),Z1580,Z1580⟩,⟨(R Z2346 u125 125),Z6845,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3620,(R Z7448 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4132 u84 84),Z7727,(R u65 Z68 65)⟩,⟨Z984,(R Z5172 u84 84),Z984,Z984⟩,⟨(R Z1839 u52 52),(R Z5750 u120 120),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2645 116),Z6993,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4596,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1200,Z5319,Z1200,Z1200⟩,⟨Z2041,(R (R Z5861 u120 120) u127 127),Z2041,Z2041⟩,⟨(R u57 Z3030 57),(R Z7118 u74 74),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4967 u100 100),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1393,Z5438,Z1393,Z1393⟩,⟨Z2232,Z6770,Z2232,Z2232⟩,⟨Z3441,Z7257,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z777 12),(R Z5075 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1637,(R (R Z5597 u100 100) u127 127),Z1637,Z1637⟩,⟨Z2407,Z6869,Z2407,Z2407⟩,⟨Z3668,Z7502,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z164,Z4226,Z7749,Z164⟩,⟨(R u117 Z1067 117),Z5201,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R Z5771 u120 120),Z1924,Z1924⟩,⟨(R u117 Z2758 117),(R Z7045 u74 74),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4722 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1265 121),(R (R Z5362 u100 100) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,(R Z6166 u74 74),Z2083,Z2083⟩,⟨(R Z3120 u128 128),(R Z7142 u74 74),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z621,(R (R Z5001 u100 100) u127 127),Z621,Z621⟩,⟨(R u12 Z1414 12),(R Z5472 u127 127),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u12 Z2251 12),Z6793,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3493,(R Z7296 u80 80),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z856 65),(R Z5094 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),(R Z5646 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2452 u127 127),(R Z6894 u74 74),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3737,Z7534,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,Z7596,(R u65 Z20 65)⟩,⟨(R Z914 u84 84),(R (R Z5126 u84 84) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1762 u100 100),(R (R Z5686 u100 100) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2542 121),Z6926,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z284,Z4364,Z7808,Z284⟩,⟨(R Z1127 u94 94),Z5259,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1973,(R Z5801 u127 127),Z1973,Z1973⟩,⟨(R u117 Z2863 117),(R (R Z7070 u74 74) u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u12 Z453 12),Z4927,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5394 u120 120),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2163,(R Z6738 u74 74),Z2163,Z2163⟩,⟨Z3322,(R Z7192 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5033 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5509 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2295,Z6826,Z2295,Z2295⟩,⟨Z3564,(R Z7408 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4072,Z7689,(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z5151 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1816 u100 100),Z5715,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2599 116),Z6956,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4504 u100 100) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z5292,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2010 71),(R Z5835 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),(R Z7090 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4950,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1375,Z5421,Z1375,Z1375⟩,⟨Z2216,Z6755,Z2216,Z2216⟩,⟨Z3384,Z7238,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R Z5060 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1585,(R Z5569 u120 120),Z1585,Z1585⟩,⟨(R u126 Z2382 126),Z6850,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3642,(R Z7457 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4143 u84 84) u100 100),Z7735,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z995 u52 52),(R (R Z5177 u84 84) u127 127),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1871,Z5754,Z1871,Z1871⟩,⟨(R u116 Z2649 116),Z7001,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4618 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1207,Z5331,Z1207,Z1207⟩,⟨Z2049,(R Z5868 u127 127),Z2049,Z2049⟩,⟨(R u57 Z3034 57),(R Z7124 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z563 12),Z4982,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u12 Z1397 12),(R Z5447 u100 100),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2236,Z6775,Z2236,Z2236⟩,⟨Z3449,Z7262,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z817 1),(R Z5079 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5616 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2426,Z6878,Z2426,Z2426⟩,⟨Z3691,Z7512,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4260,Z7754,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1079,Z5208,Z1079,Z1079⟩,⟨Z1937,Z5777,Z1937,Z1937⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7050 u74 74),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4732 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1274 121),Z5371,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2112 121),(R Z6713 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7148 u74 74),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z629,Z5010,Z629,Z629⟩,⟨Z1433,Z5476,Z1433,Z1433⟩,⟨Z2256,Z6797,Z2256,Z2256⟩,⟨Z3501,(R Z7300 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z875,(R (R Z5099 u84 84) u120 120),Z875,Z875⟩,⟨(R u65 Z1704 65),(R Z5655 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,(R Z6898 u74 74),Z2461,Z2461⟩,⟨Z3757,Z7548,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,Z7568,(R u1 Z6 1)⟩,⟨Z889,(R (R Z5112 u84 84) u120 120),Z889,Z889⟩,⟨Z1729,(R Z5665 u100 100),Z1729,Z1729⟩,⟨Z2485,Z6908,Z2485,Z2485⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4292,Z7765,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5219 u120 120),Z1103,Z1103⟩,⟨Z1956,(R (R Z5787 u120 120) u127 127),Z1956,Z1956⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7056 u74 74),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4908 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1282,Z5377,Z1282,Z1282⟩,⟨(R u121 Z2123 121),Z6719,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7158 u74 74),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z644,(R Z5018 u120 120),Z644,Z644⟩,⟨Z1447,(R Z5487 u127 127),Z1447,Z1447⟩,⟨(R u12 Z2261 12),Z6802,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3512,Z7322,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,Z7605,(R u65 Z26 65)⟩,⟨Z924,(R (R (R Z5135 u84 84) u100 100) u120 120),Z924,Z924⟩,⟨Z1787,(R (R Z5695 u100 100) u120 120),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6935 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z291,Z4416,Z291,Z291⟩,⟨(R u7 Z1137 7),Z5268,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),(R Z5814 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R (R Z7075 u74 74) u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4936 u127 127),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1358,(R Z5402 u127 127),Z1358,Z1358⟩,⟨(R Z2186 u74 74),(R Z6743 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3352,(R Z7198 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5039 u120 120),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1560,Z5515,Z1560,Z1560⟩,⟨Z2332,Z6835,Z2332,Z2332⟩,⟨Z3572,(R Z7436 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4094,Z7698,(R u1 Z42 1)⟩,⟨Z972,(R Z5158 u84 84),Z972,Z972⟩,⟨Z1823,Z5725,Z1823,Z1823⟩,⟨Z2626,Z6975,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z321 71),Z4556,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R Z5304 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),(R Z5842 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7098 u74 74),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u12 Z552 12),Z4956,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1386,(R Z5428 u120 120),Z1386,Z1386⟩,⟨Z2222,Z6760,Z2222,Z2222⟩,⟨Z3415,Z7244,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z746 71),(R Z5066 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1603 u127 127),(R (R Z5585 u120 120) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2391 126),Z6857,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3651,(R Z7471 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4160 u84 84),Z7741,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z5190 u84 84) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1897 u53 53),(R Z5760 u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z7037 u74 74),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4654,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5349 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2058,(R Z6030 u74 74),Z2058,Z2058⟩,⟨(R u121 Z3059 121),(R Z7132 u74 74),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z570 12),(R Z4992 u100 100),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1405,Z5457,Z1405,Z1405⟩,⟨Z2241,(R Z6783 u80 80),Z2241,Z2241⟩,⟨Z3471,Z7274,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5085 u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),(R Z5631 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2434,(R Z6887 u74 74),Z2434,Z2434⟩,⟨Z3712,Z7523,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,Z7588,(R u1 Z13 1)⟩,⟨Z907,(R Z5117 u84 84),Z907,Z907⟩,⟨Z1746,(R Z5672 u100 100),Z1746,Z1746⟩,⟨(R (R Z2504 u80 80) u128 128),Z6913,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4332,Z7777,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,Z5237,Z1109,Z1109⟩,⟨Z1963,Z5791,Z1963,Z1963⟩,⟨(R u126 Z2818 126),(R Z7060 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4913 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5382,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2131,Z6726,Z2131,Z2131⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7169 u74 74),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z650,Z5022,Z650,Z650⟩,⟨Z1484,(R Z5496 u120 120),Z1484,Z1484⟩,⟨Z2274,Z6808,Z2274,Z2274⟩,⟨Z3524,Z7357,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,Z7623,(R u65 Z30 65)⟩,⟨Z940,(R Z5141 u84 84),Z940,Z940⟩,⟨Z1791,(R (R Z5701 u100 100) u127 127),Z1791,Z1791⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6939 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z296,(R Z4477 u100 100),Z296,Z296⟩,⟨(R u7 Z1145 7),Z5277,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),Z5818,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),(R Z7082 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z519,(R Z4940 u100 100),Z519,Z519⟩,⟨Z1365,(R Z5409 u120 120),Z1365,Z1365⟩,⟨Z2196,Z6748,Z2196,Z2196⟩,⟨Z3372,Z7206,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),(R Z5046 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1574,(R (R Z5531 u100 100) u127 127),Z1574,Z1574⟩,⟨(R Z2342 u125 125),Z6842,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3610,(R Z7444 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4126 u84 84),Z7707,(R u65 Z64 65)⟩,⟨Z978,(R Z5166 u84 84),Z978,Z978⟩,⟨Z1831,(R Z5740 u120 120),Z1831,Z1831⟩,⟨(R u116 Z2642 116),Z6985,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4584,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1193,(R Z5315 u100 100),Z1193,Z1193⟩,⟨Z2024,(R (R Z5851 u120 120) u127 127),Z2024,Z2024⟩,⟨(R u57 Z3021 57),(R Z7103 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z556 12),Z4964,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1390,Z5434,Z1390,Z1390⟩,⟨Z2226,Z6765,Z2226,Z2226⟩,⟨Z3433,Z7252,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z770 12),(R Z5071 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1611,(R Z5589 u100 100),Z1611,Z1611⟩,⟨Z2401,Z6864,Z2401,Z2401⟩,⟨Z3661,Z7491,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4182 u84 84),Z7745,(R u12 Z156 12)⟩,⟨(R u117 Z1056 117),Z5195,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1911 117),(R Z5767 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2749 117),(R Z7042 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4686,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),(R Z5353 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6146 u74 74),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u116 Z3105 116),(R Z7138 u74 74),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z609,(R Z4997 u100 100),Z609,Z609⟩,⟨(R u12 Z1410 12),Z5464,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u12 Z2246 12),(R Z6788 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3488,Z7287,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z851 65),(R Z5089 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R Z5640 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2449,(R Z6891 u74 74),Z2449,Z2449⟩,⟨Z3718,Z7530,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,Z7592,(R u1 Z17 1)⟩,⟨(R Z911 u84 84),(R Z5122 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1759 u100 100),(R (R Z5679 u100 100) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2535 121),Z6923,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z268,Z4344,Z7791,Z268⟩,⟨(R Z1123 u94 94),(R Z5246 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1969,Z5797,Z1969,Z1969⟩,⟨(R Z2849 u53 53),(R Z7065 u74 74),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4918 u84 84) u120 120),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1316,Z5388,Z1316,Z1316⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6734 u74 74),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3318,(R Z7188 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z654,Z5027,Z654,Z654⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5506 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6814,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3547,(R Z7403 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4060,Z7636,(R u65 Z34 65)⟩,⟨Z958,(R Z5148 u84 84),Z958,Z958⟩,⟨(R Z1813 u100 100),Z5709,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2589 116),Z6950,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4486 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R Z5282 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),(R Z5827 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R Z7086 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4946,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1372,(R Z5417 u127 127),Z1372,Z1372⟩,⟨Z2209,Z6752,Z2209,Z2209⟩,⟨Z3378,Z7220,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),(R Z5056 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1581,(R Z5558 u127 127),Z1581,Z1581⟩,⟨(R Z2347 u125 125),Z6847,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3632,(R Z7449 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4136 u84 84),Z7729,(R u65 Z71 65)⟩,⟨Z987,(R Z5173 u84 84),Z987,Z987⟩,⟨(R Z1842 u52 52),(R (R Z5751 u120 120) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2646 116),Z6995,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4610 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1203,Z5321,Z1203,Z1203⟩,⟨Z2042,(R Z5862 u127 127),Z2042,Z2042⟩,⟨(R u57 Z3031 57),(R Z7119 u74 74),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z560 12),Z4969,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1394,(R Z5440 u120 120),Z1394,Z1394⟩,⟨Z2233,Z6772,Z2233,Z2233⟩,⟨Z3443,Z7258,Z3443,Z3443⟩⟩,⟨⟨Z782,(R (R Z5076 u84 84) u100 100),Z782,Z782⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5607 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2413,Z6871,Z2413,Z2413⟩,⟨Z3670,Z7503,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4248,Z7750,(R (R Z188 u76 76) u84 84)⟩,⟨Z1070,(R Z5205 u120 120),Z1070,Z1070⟩,⟨Z1925,Z5772,Z1925,Z1925⟩,⟨(R u117 Z2761 117),(R Z7046 u74 74),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4724 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1268 121),Z5363,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),Z6202,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3204 126),(R Z7145 u74 74),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z625,Z5002,Z625,Z625⟩,⟨Z1421,Z5473,Z1421,Z1421⟩,⟨(R u12 Z2252 12),Z6794,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3495,(R Z7297 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z859,(R Z5095 u84 84),Z859,Z859⟩,⟨(R u65 Z1700 65),(R Z5650 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2453 u127 127),(R Z6895 u74 74),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3750,Z7535,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,Z7597,(R u65 Z21 65)⟩,⟨Z915,(R (R Z5127 u84 84) u100 100),Z915,Z915⟩,⟨(R Z1764 u100 100),(R Z5688 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6927,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z287,(R Z4376 u100 100),Z7823,Z287⟩,⟨(R Z1128 u94 94),Z5261,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1974,(R Z5804 u120 120),Z1974,Z1974⟩,⟨(R u117 Z2864 117),(R (R Z7071 u74 74) u80 80),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u12 Z456 12),Z4928,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5396 u127 127),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2164,(R Z6739 u74 74),Z2164,Z2164⟩,⟨Z3326,(R Z7193 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5034,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),Z5510,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2310,Z6829,Z2310,Z2310⟩,⟨Z3566,(R Z7412 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4076 u100 100),Z7690,(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z5152 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1817,Z5717,Z1817,Z1817⟩,⟨(R u116 Z2602 116),Z6961,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4510 u100 100) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R Z5295 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),(R (R Z5836 u120 120) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),(R Z7091 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4951 u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1377,Z5422,Z1377,Z1377⟩,⟨Z2217,Z6756,Z2217,Z2217⟩,⟨Z3385,Z7239,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),(R Z5062 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1590,(R Z5571 u127 127),Z1590,Z1590⟩,⟨(R u126 Z2384 126),Z6851,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3644,(R Z7458 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4150 u84 84),Z7736,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z996 u52 52),(R (R Z5180 u84 84) u120 120),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1873,Z5755,Z1873,Z1873⟩,⟨Z2657,Z7002,Z2657,Z2657⟩⟩,⟨⟨Z334,(R Z4620 u127 127),Z334,Z334⟩,⟨Z1210,(R Z5337 u120 120),Z1210,Z1210⟩,⟨Z2052,(R (R Z5872 u120 120) u127 127),Z2052,Z2052⟩,⟨(R u121 Z3046 121),(R Z7128 u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z564 12),Z4985,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1398,(R Z5449 u100 100),Z1398,Z1398⟩,⟨Z2237,Z6776,Z2237,Z2237⟩,⟨Z3454,Z7266,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z823 1),(R Z5080 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5618,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2428,Z6880,Z2428,Z2428⟩,⟨Z3696,Z7513,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4268 u100 100),Z7759,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1082,Z5209,Z1082,Z1082⟩,⟨Z1951,(R Z5778 u127 127),Z1951,Z1951⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7052 u74 74),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4904 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R Z5372 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),Z6714,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3221 64),(R Z7152 u74 74),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z631,Z5012,Z631,Z631⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5478 u120 120),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u12 Z2257 12),Z6798,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3503,(R Z7302 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z877,(R Z5100 u84 84),Z877,Z877⟩,⟨Z1712,(R (R Z5660 u100 100) u120 120),Z1712,Z1712⟩,⟨Z2463,(R Z6900 u74 74),Z2463,Z2463⟩,⟨Z3763,Z7549,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,Z7578,(R u1 Z7 1)⟩,⟨Z895,(R (R Z5114 u84 84) u127 127),Z895,Z895⟩,⟨Z1734,(R (R Z5669 u100 100) u120 120),Z1734,Z1734⟩,⟨Z2491,Z6909,Z2491,Z2491⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4316,Z7769,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5221 u127 127),Z1105,Z1105⟩,⟨Z1957,(R Z5788 u127 127),Z1957,Z1957⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7057 u74 74),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4909 u84 84) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R Z5379 u120 120),Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z6720,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7163 u74 74),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z646,Z5019,Z646,Z646⟩,⟨Z1461,Z5488,Z1461,Z1461⟩,⟨(R u12 Z2262 12),Z6805,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3515,Z7353,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,Z7607,(R u65 Z27 65)⟩,⟨Z926,(R (R (R Z5137 u84 84) u100 100) u127 127),Z926,Z926⟩,⟨Z1788,(R Z5696 u100 100),Z1788,Z1788⟩,⟨Z2560,(R Z6936 u80 80),Z2560,Z2560⟩⟩,⟨⟨Z293,(R Z4422 u100 100),Z293,Z293⟩,⟨(R u7 Z1139 7),Z5269,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),(R (R Z5815 u120 120) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),(R (R Z7077 u74 74) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z499 12),Z4937,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1361,(R Z5405 u120 120),Z1361,Z1361⟩,⟨(R Z2187 u74 74),(R Z6744 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3353,(R Z7199 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5040,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1566,Z5516,Z1566,Z1566⟩,⟨Z2334,Z6839,Z2334,Z2334⟩,⟨Z3574,(R Z7437 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4096,Z7700,(R u1 Z43 1)⟩,⟨Z973,(R (R Z5162 u84 84) u120 120),Z973,Z973⟩,⟨Z1825,(R Z5729 u120 120),Z1825,Z1825⟩,⟨Z2632,Z6978,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),Z4562,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R Z5310 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),(R Z5844 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7099 u74 74),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z553 12),Z4957,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1387,(R Z5431 u100 100),Z1387,Z1387⟩,⟨Z2223,Z6761,Z2223,Z2223⟩,⟨Z3417,Z7248,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z748 71),(R Z5067 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1604 u127 127),(R Z5586 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2393 126),Z6858,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3653,(R Z7479 u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4162 u84 84),Z7742,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1047 u53 53),(R (R (R Z5191 u84 84) u120 120) u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1900 117),Z5762,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R (R Z7038 u74 74) u80 80),(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4666,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5350,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2071,(R Z6114 u74 74),Z2071,Z2071⟩,⟨(R u121 Z3060 121),(R Z7133 u74 74),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z571 12),(R Z4993 u100 100),(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u12 Z1406 12),(R Z5461 u120 120),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2242,(R Z6784 u80 80),Z2242,Z2242⟩,⟨Z3472,Z7275,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z845 65),(R Z5086 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1674 1),Z5632,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2438,(R Z6888 u74 74),Z2438,Z2438⟩,⟨Z3713,Z7524,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,Z7589,(R u1 Z14 1)⟩,⟨Z908,(R Z5118 u84 84),Z908,Z908⟩,⟨Z1755,(R Z5673 u100 100),Z1755,Z1755⟩,⟨(R (R Z2505 u80 80) u128 128),Z6918,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4336,Z7778,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,Z5238,Z1114,Z1114⟩,⟨Z1965,(R Z5793 u120 120),Z1965,Z1965⟩,⟨Z2825,(R Z7061 u74 74),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z430 65),(R Z4914 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1312 u58 58),Z5383,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2136,(R Z6731 u74 74),Z2136,Z2136⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7174,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z651,Z5023,Z651,Z651⟩,⟨Z1485,(R Z5498 u127 127),Z1485,Z1485⟩,⟨Z2280,Z6810,Z2280,Z2280⟩,⟨Z3531,Z7367,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3903 u84 84),Z7627,(R u65 Z31 65)⟩,⟨Z942,(R Z5142 u84 84),Z942,Z942⟩,⟨Z1802,(R (R Z5705 u100 100) u120 120),Z1802,Z1802⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6941 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z297,(R Z4478 u100 100),Z297,Z297⟩,⟨(R u7 Z1146 7),Z5278,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),(R Z5820 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7083 u74 74),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z535,Z4942,Z535,Z535⟩,⟨Z1368,(R Z5411 u127 127),Z1368,Z1368⟩,⟨Z2198,(R Z6749 u80 80),Z2198,Z2198⟩,⟨Z3373,Z7211,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),(R Z5050 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1577,(R Z5541 u127 127),Z1577,Z1577⟩,⟨(R Z2344 u125 125),Z6843,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3611,(R Z7445 u80 80),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4128 u84 84),Z7708,(R u65 Z65 65)⟩,⟨Z981,(R (R Z5169 u84 84) u120 120),Z981,Z981⟩,⟨Z1833,Z5741,Z1833,Z1833⟩,⟨(R u116 Z2643 116),Z6988,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4592,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1195,Z5317,Z1195,Z1195⟩,⟨Z2030,(R Z5852 u127 127),Z2030,Z2030⟩,⟨(R u57 Z3022 57),(R Z7104 u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4965 u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1391,Z5436,Z1391,Z1391⟩,⟨Z2228,Z6766,Z2228,Z2228⟩,⟨Z3437,Z7253,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5072 u84 84) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1614,(R Z5591 u100 100),Z1614,Z1614⟩,⟨Z2402,Z6865,Z2402,Z2402⟩,⟨Z3663,Z7494,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4184 u84 84),Z7747,(R u12 Z158 12)⟩,⟨(R u117 Z1058 117),(R Z5196 u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z5768,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2755 117),(R Z7043 u74 74),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z343 7),Z4688,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),(R Z5357 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6150 u74 74),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u116 Z3106 116),(R Z7140 u74 74),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z615,(R (R Z4999 u100 100) u120 120),Z615,Z615⟩,⟨(R u12 Z1411 12),Z5465,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2247,(R Z6789 u80 80),Z2247,Z2247⟩,⟨Z3489,(R Z7293 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5090 u84 84) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),(R Z5642 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2450 u127 127),(R Z6892 u74 74),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3719,Z7531,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,Z7593,(R u1 Z18 1)⟩,⟨(R Z912 u84 84),(R (R Z5124 u84 84) u120 120),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1760 u100 100),(R Z5680 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6924,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z269,Z4346,Z7798,Z269⟩,⟨(R Z1124 u94 94),(R (R Z5255 u100 100) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1971,(R Z5799 u120 120),Z1971,Z1971⟩,⟨Z2850,(R (R Z7068 u74 74) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u12 Z444 12),(R (R Z4920 u84 84) u127 127),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R Z1336 u94 94),(R Z5389 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6735 u74 74),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3319,(R Z7189 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z657,(R Z5028 u127 127),Z657,Z657⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5507 u120 120) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6818,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3550,(R Z7405 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z4064,Z7639,Z35⟩,⟨Z961,(R Z5149 u84 84),Z961,Z961⟩,⟨(R Z1814 u100 100),Z5710,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2590 116),Z6952,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4494 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),Z5285,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),(R Z5829 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z7087 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4947,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1373,(R Z5419 u100 100),Z1373,Z1373⟩,⟨Z2210,Z6753,Z2210,Z2210⟩,⟨Z3380,Z7223,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),(R Z5058 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1582,(R Z5563 u120 120),Z1582,Z1582⟩,⟨(R u126 Z2377 126),Z6848,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3633,(R Z7453 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4138 u84 84),Z7733,(R Z87 u74 74)⟩,⟨(R Z992 u52 52),(R (R Z5175 u84 84) u120 120),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R Z1843 u52 52),(R Z5752 u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2647 116),Z6996,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4614,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1205,(R Z5324 u120 120),Z1205,Z1205⟩,⟨Z2044,(R Z5866 u120 120),Z2044,Z2044⟩,⟨(R u57 Z3032 57),(R Z7120 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4978 u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1395,(R Z5442 u127 127),Z1395,Z1395⟩,⟨Z2234,Z6773,Z2234,Z2234⟩,⟨Z3446,Z7260,Z3446,Z3446⟩⟩,⟨⟨Z811,(R Z5077 u84 84),Z811,Z811⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5608,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2423,Z6874,Z2423,Z2423⟩,⟨Z3689,Z7505,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4254,Z7751,(R (R Z189 u76 76) u100 100)⟩,⟨Z1076,Z5206,Z1076,Z1076⟩,⟨Z1928,(R Z5773 u127 127),Z1928,Z1928⟩,⟨(R u117 Z2764 117),(R Z7048 u74 74),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4726 u120 120) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),Z5365,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),(R Z6322 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),(R Z7146 u74 74),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z626,Z5005,Z626,Z626⟩,⟨Z1424,Z5474,Z1424,Z1424⟩,⟨Z2253,Z6795,Z2253,Z2253⟩,⟨Z3498,(R Z7298 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z864,(R Z5096 u84 84),Z864,Z864⟩,⟨(R u65 Z1701 65),(R (R Z5651 u120 120) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,(R Z6896 u74 74),Z2454,Z2454⟩,⟨Z3754,Z7542,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,Z7598,(R u65 Z22 65)⟩,⟨(R Z916 u84 84),(R (R Z5128 u84 84) u100 100),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1765,(R (R Z5690 u100 100) u120 120),Z1765,Z1765⟩,⟨(R u121 Z2547 121),Z6928,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z288,Z4388,Z7827,Z288⟩,⟨Z1129,(R Z5265 u120 120),Z1129,Z1129⟩,⟨Z1975,(R Z5806 u127 127),Z1975,Z1975⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7072 u74 74) u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z459,Z4930,Z459,Z459⟩,⟨Z1341,Z5397,Z1341,Z1341⟩,⟨Z2173,(R Z6740 u74 74),Z2173,Z2173⟩,⟨Z3328,(R Z7194 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z687,(R Z5035 u127 127),Z687,Z687⟩,⟨Z1553,Z5511,Z1553,Z1553⟩,⟨(R (R Z2318 u46 46) u61 61),Z6831,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3568,(R Z7413 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,Z7692,(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R (R Z5154 u84 84) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1819,Z5718,Z1819,Z1819⟩,⟨Z2605,Z6962,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z318 71),Z4518,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R Z5300 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),(R Z5837 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),(R Z7092 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z549 12),Z4952,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1378,Z5424,Z1378,Z1378⟩,⟨Z2219,Z6757,Z2219,Z2219⟩,⟨Z3386,Z7240,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),(R Z5063 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1600,(R Z5576 u127 127),Z1600,Z1600⟩,⟨(R u126 Z2386 126),Z6852,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3645,(R Z7464 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4152 u84 84),Z7737,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z5181 u84 84),Z1023,Z1023⟩,⟨Z1893,Z5756,Z1893,Z1893⟩,⟨Z2665,Z7004,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z335 7),Z4624,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,Z5342,Z1222,Z1222⟩,⟨Z2053,(R Z5958 u74 74),Z2053,Z2053⟩,⟨(R u121 Z3047 121),(R Z7129 u74 74),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z565 12),(R Z4988 u120 120),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u12 Z1400 12),(R (R Z5451 u100 100) u120 120),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2238,(R Z6779 u80 80),Z2238,Z2238⟩,⟨Z3456,Z7267,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z825 1),(R Z5081 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1659,(R Z5622 u120 120),Z1659,Z1659⟩,⟨Z2429,(R Z6884 u74 74),Z2429,Z2429⟩,⟨Z3707,Z7515,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4276,Z7760,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1088,Z5213,Z1088,Z1088⟩,⟨Z1952,(R Z5780 u120 120),Z1952,Z1952⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z7053 u74 74) u80 80),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4905 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1277 121),Z5373,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),Z6715,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,(R Z7153 u74 74),Z3231,Z3231⟩⟩,⟨⟨Z632,Z5013,Z632,Z632⟩,⟨(R Z1442 u84 84),(R Z5480 u127 127),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u12 Z2258 12),Z6799,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3505,(R Z7303 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z879,(R (R Z5101 u84 84) u127 127),Z879,Z879⟩,⟨Z1723,(R Z5661 u100 100),Z1723,Z1723⟩,⟨Z2472,Z6903,Z2472,Z2472⟩,⟨Z3775,Z7557,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3789,Z7581,(R u1 Z11 1)⟩,⟨Z897,(R (R Z5115 u84 84) u100 100),Z897,Z897⟩,⟨Z1735,(R Z5670 u100 100),Z1735,Z1735⟩,⟨(R Z2501 u128 128),Z6911,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4322 u100 100),Z7771,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,Z5222,Z1106,Z1106⟩,⟨Z1961,Z5789,Z1961,Z1961⟩,⟨(R u126 Z2815 126),(R Z7058 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4910 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,Z5380,Z1302,Z1302⟩,⟨(R u121 Z2126 121),Z6723,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7164 u74 74),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z647,(R Z5020 u127 127),Z647,Z647⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5491 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2269,Z6806,Z2269,Z2269⟩,⟨Z3519,Z7354,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,Z7608,(R u65 Z28 65)⟩,⟨Z932,(R Z5138 u84 84),Z932,Z932⟩,⟨Z1789,(R (R Z5697 u100 100) u127 127),Z1789,Z1789⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6937 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z294,Z4448,Z294,Z294⟩,⟨(R u7 Z1141 7),(R Z5274 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),(R Z5816 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),(R (R Z7078 u74 74) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4938,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1363,Z5406,Z1363,Z1363⟩,⟨(R Z2188 u74 74),(R Z6745 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3357,Z7203,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R Z5041 u127 127),(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨Z1568,(R Z5518 u120 120),Z1568,Z1568⟩,⟨Z2336,Z6840,Z2336,Z2336⟩,⟨Z3589,(R Z7439 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4113,Z7701,(R u1 Z44 1)⟩,⟨Z975,(R (R Z5164 u84 84) u127 127),Z975,Z975⟩,⟨Z1827,Z5732,Z1827,Z1827⟩,⟨(R Z2635 u52 52),Z6982,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),Z4564,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R (R Z5311 u120 120) u127 127),Z1182,Z1182⟩,⟨(R u71 Z2022 71),(R Z5846 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7100 u74 74),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z554 12),Z4959,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1388,Z5432,Z1388,Z1388⟩,⟨Z2224,Z6763,Z2224,Z2224⟩,⟨Z3425,Z7249,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),(R Z5068 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1605 u127 127),(R Z5587 u100 100),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2394 126),Z6859,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3656,(R Z7483 u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4168 u84 84),Z7743,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z5192 u84 84) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1902,Z5763,Z1902,Z1902⟩,⟨(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R Z7039 u74 74),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4668,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5351 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6134 u74 74),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3071,(R Z7134 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z572 12),(R Z4994 u100 100),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R u12 Z1408 12),Z5462,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2243,(R Z6785 u80 80),Z2243,Z2243⟩,⟨Z3473,Z7278,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5087 u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1675 1),(R Z5635 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2440,(R Z6889 u74 74),Z2440,Z2440⟩,⟨Z3715,Z7526,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,Z7590,(R u1 Z15 1)⟩,⟨Z909,(R Z5120 u84 84),Z909,Z909⟩,⟨Z1757,(R (R Z5677 u100 100) u120 120),Z1757,Z1757⟩,⟨(R (R Z2506 u80 80) u128 128),Z6919,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨Z247,Z4340,Z7787,Z247⟩,⟨Z1115,Z5241,Z1115,Z1115⟩,⟨Z1966,(R Z5795 u127 127),Z1966,Z1966⟩,⟨Z2830,(R Z7063 u74 74),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z431 65),(R Z4915 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5385,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2151,(R Z6732 u74 74),Z2151,Z2151⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7179,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z652,Z5024,Z652,Z652⟩,⟨Z1487,(R Z5500 u120 120),Z1487,Z1487⟩,⟨(R (R Z2290 u76 76) u100 100),Z6811,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3533,(R Z7398 u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3947,Z7633,(R u65 Z32 65)⟩,⟨Z943,(R (R Z5145 u84 84) u120 120),Z943,Z943⟩,⟨Z1805,(R (R (R Z5706 u100 100) u120 120) u127 127),Z1805,Z1805⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6942 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z298,(R Z4484 u100 100),Z298,Z298⟩,⟨(R u7 Z1148 7),Z5279,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),(R Z5822 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),(R Z7084 u74 74),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4943,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1369,(R Z5415 u120 120),Z1369,Z1369⟩,⟨Z2204,Z6750,Z2204,Z2204⟩,⟨Z3375,Z7217,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),(R Z5054 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1578,Z5542,Z1578,Z1578⟩,⟨(R Z2345 u125 125),Z6844,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3613,(R Z7446 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4130 u84 84),Z7723,(R u65 Z67 65)⟩,⟨Z982,(R (R Z5171 u84 84) u127 127),Z982,Z982⟩,⟨Z1836,(R Z5744 u120 120),Z1836,Z1836⟩,⟨(R u116 Z2644 116),Z6992,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4594,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1197,Z5318,Z1197,Z1197⟩,⟨Z2038,(R Z5860 u120 120),Z2038,Z2038⟩,⟨(R u57 Z3029 57),(R Z7107 u74 74),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z558 12),Z4966,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1392,Z5437,Z1392,Z1392⟩,⟨Z2230,Z6769,Z2230,Z2230⟩,⟨Z3439,Z7254,Z3439,Z3439⟩⟩,⟨⟨Z773,(R Z5073 u84 84),Z773,Z773⟩,⟨Z1623,(R (R Z5595 u100 100) u120 120),Z1623,Z1623⟩,⟨Z2404,Z6866,Z2404,Z2404⟩,⟨Z3665,Z7497,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4210,Z7748,(R u12 Z161 12)⟩,⟨(R u117 Z1064 117),Z5198,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1919,Z5769,Z1919,Z1919⟩,⟨(R u117 Z2757 117),(R Z7044 u74 74),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4698 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R (R Z5360 u100 100) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6158 u74 74),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u116 Z3117 116),(R Z7141 u74 74),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z620,(R Z5000 u100 100),Z620,Z620⟩,⟨(R u12 Z1413 12),(R Z5470 u120 120),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u12 Z2249 12),(R Z6790 u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3491,(R Z7294 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z854 65),(R Z5092 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),(R Z5644 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2451 u127 127),(R Z6893 u74 74),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3733,Z7532,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,Z7594,(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R Z5125 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1761 u100 100),(R (R Z5684 u100 100) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2541 121),Z6925,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z270,(R Z4358 u120 120),Z7799,Z270⟩,⟨(R Z1126 u94 94),(R (R Z5257 u100 100) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1972,Z5800,Z1972,Z1972⟩,⟨(R Z2851 u53 53),(R (R Z7069 u74 74) u80 80),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u12 Z452 12),Z4921,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5390,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6737 u74 74),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3321,(R Z7191 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z663,Z5029,Z663,Z663⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5508 u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6823,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3563,(R Z7407 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4068,Z7688,(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R Z5150 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1815 u100 100),(R Z5714 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2598 116),Z6955,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4502 u100 100) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R Z5291 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),(R Z5831 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),(R Z7088 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z545,(R Z4949 u120 120),Z545,Z545⟩,⟨Z1374,Z5420,Z1374,Z1374⟩,⟨Z2212,Z6754,Z2212,Z2212⟩,⟨Z3382,Z7227,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R Z5059 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1584,(R Z5565 u127 127),Z1584,Z1584⟩,⟨(R u126 Z2380 126),Z6849,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3635,(R Z7456 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4142 u84 84) u100 100),Z7734,Z88⟩,⟨(R Z994 u52 52),(R Z5176 u84 84),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R Z1844 u52 52),Z5753,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2648 116),Z6997,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4616,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1206,(R Z5326 u127 127),Z1206,Z1206⟩,⟨Z2047,(R (R Z5867 u120 120) u127 127),Z2047,Z2047⟩,⟨(R u57 Z3033 57),(R Z7123 u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z562 12),Z4981,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1396,(R Z5444 u100 100),Z1396,Z1396⟩,⟨Z2235,Z6774,Z2235,Z2235⟩,⟨Z3447,Z7261,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z814 1),(R Z5078 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5614 u120 120),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2425,Z6875,Z2425,Z2425⟩,⟨Z3690,Z7508,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4256,Z7753,(R (R Z190 u84 84) u100 100)⟩,⟨Z1077,(R Z5207 u127 127),Z1077,Z1077⟩,⟨Z1931,(R Z5776 u120 120),Z1931,Z1931⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7049 u74 74),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4728 u120 120) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),(R Z5370 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),Z6410,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3207 126),(R Z7147 u74 74),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z628,(R Z5009 u120 120),Z628,Z628⟩,⟨Z1427,Z5475,Z1427,Z1427⟩,⟨(R u12 Z2255 12),Z6796,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3500,(R Z7299 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z869,(R Z5097 u84 84),Z869,Z869⟩,⟨(R u65 Z1703 65),(R Z5652 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,(R Z6897 u74 74),Z2459,Z2459⟩,⟨Z3756,Z7543,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,Z7600,(R u65 Z23 65)⟩,⟨Z921,(R (R Z5131 u84 84) u100 100),Z921,Z921⟩,⟨Z1771,(R Z5691 u100 100),Z1771,Z1771⟩,⟨(R u121 Z2548 121),(R Z6932 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,Z4392,Z289,Z289⟩,⟨(R u7 Z1132 7),Z5266,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1976,(R Z5808 u120 120),Z1976,Z1976⟩,⟨Z2888,(R (R Z7073 u74 74) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z465,Z4931,Z465,Z465⟩,⟨Z1346,(R Z5400 u120 120),Z1346,Z1346⟩,⟨Z2183,(R Z6741 u74 74),Z2183,Z2183⟩,⟨Z3337,(R Z7195 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z5036,(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1554,Z5512,Z1554,Z1554⟩,⟨Z2323,Z6832,Z2323,Z2323⟩,⟨Z3569,(R Z7419 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4088,Z7693,(R u1 Z40 1)⟩,⟨Z969,(R (R Z5156 u84 84) u127 127),Z969,Z969⟩,⟨Z1820,Z5720,Z1820,Z1820⟩,⟨Z2611,Z6972,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z319 71),(R Z4542 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),Z5301,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),(R Z5840 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7096 u74 74),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z550 12),Z4953,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1379,Z5425,Z1379,Z1379⟩,⟨Z2220,Z6758,Z2220,Z2220⟩,⟨Z3388,Z7241,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z742 71),(R Z5064 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1601 u127 127),(R Z5580 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2388 126),Z6853,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3647,(R Z7469 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4154 u84 84),Z7738,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,(R (R Z5182 u84 84) u127 127),Z1025,Z1025⟩,⟨(R Z1894 u53 53),(R Z5758 u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 Z2694 116),Z7005,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4644,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),Z5345,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2054,Z5962,Z2054,Z2054⟩,⟨(R u121 Z3048 121),(R Z7130 u74 74),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z566 12),(R Z4990 u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u12 Z1402 12),(R (R Z5453 u100 100) u127 127),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2239,(R Z6780 u80 80),Z2239,Z2239⟩,⟨Z3469,Z7268,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z827 1),(R Z5082 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1663 1),(R Z5624 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2431,(R Z6885 u74 74),Z2431,Z2431⟩,⟨Z3708,Z7518,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4280,Z7762,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5214,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1953,(R Z5782 u127 127),Z1953,Z1953⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7054 u74 74),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z387,(R Z4906 u84 84),Z387,Z387⟩,⟨(R u121 Z1279 121),Z5374,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),(R Z6716 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7154 u74 74),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z635,Z5015,Z635,Z635⟩,⟨(R (R Z1444 u76 76) u84 84),Z5481,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2259,Z6800,Z2259,Z2259⟩,⟨Z3506,Z7308,Z3506,Z3506⟩⟩,⟨⟨Z882,(R Z5102 u84 84),Z882,Z882⟩,⟨Z1724,(R (R Z5662 u100 100) u127 127),Z1724,Z1724⟩,⟨Z2481,Z6905,Z2481,Z2481⟩,⟨Z3776,Z7558,Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30764 ok30764)
