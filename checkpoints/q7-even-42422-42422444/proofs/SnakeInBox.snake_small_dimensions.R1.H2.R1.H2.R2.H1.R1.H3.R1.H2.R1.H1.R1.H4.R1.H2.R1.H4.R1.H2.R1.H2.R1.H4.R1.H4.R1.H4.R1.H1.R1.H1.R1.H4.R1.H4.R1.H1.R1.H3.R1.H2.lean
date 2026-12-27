import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s24081 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126450682658827) (lf 90117) (lf 90117)) (node (lf 125906229436579) (lf 1144050653250650156) (lf 125906229436579) (lf 125906229436579)) (node (lf 1712209) (lf 882782499758440460) (lf 1712209) (lf 1712209)) (lf 1728691)) (node (node (lf 80999653353768227677749252) (lf 1144050653854679160) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307680295) (lf 1026922977138868282) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108003719927611542) (lf 82470352175126) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3187075)) (node (node (lf 47832446984211) (lf 8486511163792654336024) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015911309471) (lf 9371981937213971415130) (lf 105015911309471) (lf 105015911309471)) (node (lf 105785658228184424395685918) (lf 118759604682840) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244351)) (node (node (lf 119859250946194) (lf 1144031961552699420) (lf 119859250946194) (lf 119859250946194)) (node (lf 14564253833) (lf 1103512763877933126) (lf 14564253833) (lf 14564253833)) (lf 135805189808295) (lf 3309935))) (node (node (node (lf 1335431) (lf 1008906381149601846) (lf 1335431) (lf 1335431)) (node (lf 15503646887) (lf 954862084565925940) (lf 15503646887) (lf 15503646887)) (node (lf 5839151123) (lf 720657310548230164) (lf 5839151123) (lf 5839151123)) (lf 7986667575)) (node (node (lf 13825720454) (lf 963853888912719896) (lf 13825720454) (lf 13825720454)) (node (lf 9076626847213796245654) (lf 8043744303011894837332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 972878685319921696) (lf 123709622509781) (lf 123709622509781)) (lf 3178765)) (node (node (lf 7896026205551489900678) (lf 102258474057756) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 13356277955) (lf 1117018059967430756) (lf 13356277955) (lf 13356277955)) (lf 1153045214430691536) (lf 3195211)) (node (node (lf 6375612447) (lf 136347495825436) (lf 6375612447) (lf 6375612447)) (node (lf 13893214411) (lf 7674521149379438624776) (lf 13893214411) (lf 13893214411)) (lf 16040878251) (lf 3506553))) (node (node (node (lf 10000343173) (lf 1035944471588290644) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 9150611980239078457396) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522401300) (lf 828747003898052630) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 206716307046488)) (node (node (lf 10403111059) (lf 7527091320773662916632) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 9371972926716181774420) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 882806693175001126) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 10330573015638421438472) (lf 981883680853491740) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11953940561512599404548) (lf 1103472078591655956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15504007363) (lf 3539285)) (node (node (lf 53328528777233) (lf 1144014369366392876) (lf 53328528777233) (lf 53328528777233)) (node (lf 114912724082885) (lf 1071957875511640072) (lf 114912724082885) (lf 114912724082885)) (lf 69826572574767) (lf 810731504870522904))) (node (node (node (lf 1368199) (lf 1026943869403299936) (lf 1368199) (lf 1368199)) (node (lf 12550840499) (lf 9371909859828724056118) (lf 12550840499) (lf 12550840499)) (node (lf 52232641470487) (lf 936849887629803542) (lf 52232641470487) (lf 52232641470487)) (lf 1720444884563640414)) (node (node (lf 99516071190675) (lf 9150539907251877609496) (lf 99516071190675) (lf 99516071190675)) (node (lf 434221) (lf 9371972927815693402198) (lf 434221) (lf 434221)) (node (lf 15101305045) (lf 936853188446388286) (lf 15101305045) (lf 15101305045)) (lf 3162407)) (node (node (lf 7969714099905612644488) (lf 1035930175722176540) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12027664488512300269574) (lf 134701181108260) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 61029942616135) (lf 3375457)) (node (node (lf 3422871587) (lf 119854284357676) (lf 3422871587) (lf 3422871587)) (node (lf 5436465227) (lf 7674512144379207122956) (lf 5436465227) (lf 5436465227)) (lf 974947) (lf 100064618266652)))) (node (node (node (node (lf 155659) (lf 918833289090400308) (lf 155659) (lf 155659)) (node (lf 125906229436549) (lf 9371765743541136310324) (lf 125906229436549) (lf 125906229436549)) (node (lf 12396716465226540220432) (lf 76972794036236) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2007253)) (node (node (lf 13691363460) (lf 954846689523630104) (lf 13691363460) (lf 13691363460)) (node (lf 11437512784544503578662) (lf 954875278705459276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603545) (lf 972878684917268506) (lf 48934106603545) (lf 48934106603545)) (lf 3260675)) (node (node (lf 84023517546408279848181766) (lf 8486529178191163850776) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819308705) (lf 1026943867859796064) (lf 12819308705) (lf 12819308705)) (node (lf 53332690018337) (lf 972881979425620030) (lf 53332690018337) (lf 53332690018337)) (lf 3547567)) (node (node (lf 2214830107) (lf 1117012562409111580) (lf 2214830107) (lf 2214830107)) (node (lf 14564335753) (lf 134704133898320) (lf 14564335753) (lf 14564335753)) (lf 1108012517094375590) (lf 3441009))) (node (node (node (lf 1597603) (lf 1116992772206690358) (lf 1597603) (lf 1597603)) (node (lf 1515687) (lf 8265105214304626065460) (lf 1515687) (lf 1515687)) (node (lf 14295916691) (lf 7969741118750436147220) (lf 14295916691) (lf 14295916691)) (lf 16712130743)) (node (node (lf 2214731785) (lf 1116976278525018136) (lf 2214731785) (lf 2214731785)) (node (lf 12416639157) (lf 963886876006727764) (lf 12416639157) (lf 12416639157)) (node (lf 136904298930391) (lf 882793494874718240) (lf 136904298930391) (lf 136904298930391)) (lf 3326221)) (node (node (lf 13745439023113) (lf 119852807585820) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624729795) (lf 9372063008604333998182) (lf 13624729795) (lf 13624729795)) (lf 1153045214162190496) (lf 3457357)) (node (node (lf 4228112407) (lf 837768490630152236) (lf 4228112407) (lf 4228112407)) (node (lf 13893198019) (lf 828750301493461000) (lf 13893198019) (lf 13893198019)) (lf 130857723248810) (lf 3416479))) (node (node (node (lf 11074117765) (lf 981902375571374166) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 1116991671688364084) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 7969714098252183502870) (lf 119311307415701) (lf 119311307415701)) (lf 9445854497302812229816)) (node (node (lf 14161240211) (lf 7896125281440327368728) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 1117009263874408532) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224209946) (lf 972878685722574886) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408153)) (node (node (lf 119307280507029) (lf 98963563118620) (lf 119307280507029) (lf 119307280507029)) (node (lf 14295802051) (lf 1103490770289606676) (lf 14295802051) (lf 14295802051)) (lf 1876069) (lf 3490135)) (node (node (lf 10625756950164884652048) (lf 102262098051116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 121510062301381) (lf 74773770780680) (lf 121510062301381) (lf 121510062301381)) (lf 13503584176538181550126) (lf 963853892201398296))) (node (node (node (lf 9739988966106397196292) (lf 1144037459715145824) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282388643) (lf 1026920778115612726) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 1071957876451164182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204310388927)) (node (node (lf 117108257235077) (lf 8412679151501408124952) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823216705591) (lf 1117010363386036310) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 909834889216999492) (lf 53332690034775) (lf 53332690034775)) (lf 3309863)) (node (node (lf 7969822190145161560200) (lf 1008918473160097820) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 13893165251) (lf 1103496269055787046) (lf 13893165251) (lf 13893165251)) (lf 61029808365607) (lf 3514795)) (node (node (lf 15235063971) (lf 123152819290156) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 8781316788803793485836) (lf 5302214727) (lf 5302214727)) (lf 811059) (lf 117656804573212)))) (node (node (node (node (lf 548883) (lf 1008905281637974068) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 7822338320538517733428) (lf 56628540203047) (lf 56628540203047)) (node (lf 15101206733) (lf 7305586274501646270484) (lf 15101206733) (lf 15101206733)) (lf 8121147495)) (node (node (lf 385041) (lf 1026904284635299864) (lf 385041) (lf 385041)) (node (lf 105015777091735) (lf 9150593979034708475980) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 882790196339834906) (lf 66526963769429) (lf 66526963769429)) (lf 3547567)) (node (node (lf 100615985504407) (lf 1035911484695953432) (lf 100615985504407) (lf 100615985504407)) (node (lf 2105505) (lf 9150621011627589025888) (lf 2105505) (lf 2105505)) (node (lf 1585320401457315872) (lf 1071965570348073030) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3342661)) (node (node (lf 18143888187405) (lf 1117015860944044060) (lf 18143888187405) (lf 18143888187405)) (node (lf 118760544960648) (lf 134706147213416) (lf 118760544960648) (lf 118760544960648)) (lf 66528037642343) (lf 3359091))) (node (node (node (lf 2483101701) (lf 981886982408585274) (lf 2483101701) (lf 2483101701)) (node (lf 1351817) (lf 9371909858729212428340) (lf 1351817) (lf 1351817)) (node (lf 14698569923) (lf 936849887495585812) (lf 14698569923) (lf 14698569923)) (lf 16577781975)) (node (node (lf 1543675923) (lf 7822230218754297856024) (lf 1543675923) (lf 1543675923)) (node (lf 12416639129) (lf 981901274516242516) (lf 12416639129) (lf 12416639129)) (node (lf 15101272277) (lf 855785095276511268) (lf 15101272277) (lf 15101272277)) (lf 3260687)) (node (node (lf 48929945346057) (lf 7516553244) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235375299) (lf 134702523547656) (lf 15235375299) (lf 15235375299)) (lf 6778806339) (lf 3244369)) (node (node (lf 10805829783) (lf 981883680853491756) (lf 10805829783) (lf 10805829783)) (node (lf 1679437) (lf 7305658325498614562824) (lf 1679437) (lf 1679437)) (lf 1941733) (lf 3441023))) (node (node (node (lf 13221798021) (lf 117656804786262) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 8265096208204882935862) (lf 7449600047) (lf 7449600047)) (node (lf 9002984002601856041108) (lf 738672809240461334) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2105581)) (node (node (lf 29139004497941) (lf 918817894384107544) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911276699) (lf 9150566962934502342742) (lf 105015911276699) (lf 105015911276699)) (node (lf 120960977617098) (lf 7969885243834116915238) (lf 120960977617098) (lf 120960977617098)) (lf 3195163)) (node (node (lf 119307280507017) (lf 954863182198259740) (lf 119307280507017) (lf 119307280507017)) (node (lf 14295867589) (lf 134700241584150) (lf 14295867589) (lf 14295867589)) (lf 13134550210374361710628) (lf 3359067)) (node (node (lf 15100813471) (lf 963886874261880876) (lf 15100813471) (lf 15100813471)) (node (lf 121509793800333) (lf 6051198665889813790732) (lf 121509793800333) (lf 121509793800333)) (lf 140203773452495) (lf 83571944325144))) (node (node (node (lf 1122437) (lf 1117018059967332363) (lf 1122437) (lf 1122437)) (node (lf 1482805) (lf 9371981917422762115126) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 8781505945485701529622) (lf 135804250415303) (lf 135804250415303)) (lf 140754603065534)) (node (node (lf 954846693886673028) (lf 9371909843336049639448) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11732696719070832476190) (lf 8486511200076538052698) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825498701903) (lf 108863999950918) (lf 69825498701903) (lf 69825498701903)) (lf 3309867)) (node (node (lf 85232590831888008332066826) (lf 1026937269984591900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15503843527) (lf 134704134553680) (lf 15503843527) (lf 15503843527)) (lf 108203214782563847118798918) (lf 3457381)) (node (node (lf 1351717) (lf 125351842578476) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 828750301761896460) (lf 7449731143) (lf 7449731143)) (lf 2007267) (lf 126452897726492)))) (node (node (node (node (lf 1204357) (lf 1144013270459334708) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 7896161325630509187124) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6107603027) (lf 828747003763834900) (lf 6107603027) (lf 6107603027)) (lf 8523800663)) (node (node (lf 81605370723245044590002182) (lf 1143997876691763224) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802505322647) (lf 9371972922318135263308) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691792317210438565912) (lf 7305658338692754096160) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3227913)) (node (node (lf 118209782145171) (lf 1143997876692451352) (lf 118209782145171) (lf 118209782145171)) (node (lf 5033730115) (lf 9372063005305799114848) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961617) (lf 130849266532446) (lf 123709890961617) (lf 123709890961617)) (lf 3260743)) (node (node (lf 1302559) (lf 1117018059967332380) (lf 1302559) (lf 1302559)) (node (lf 99739700883462732043010058) (lf 7969660047360073564168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040960203) (lf 3408249))) (node (node (node (lf 4630618117) (lf 1117004866834595916) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 1008905280094470196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933972254741) (lf 1071957876316946452) (lf 48933972254741) (lf 48933972254741)) (lf 2039929)) (node (node (lf 10134659219) (lf 8486313005409049673752) (lf 10134659219) (lf 10134659219)) (node (lf 1515701) (lf 9150593983432754987092) (lf 1515701) (lf 1515701)) (node (lf 16711950553) (lf 1071957877390688292) (lf 16711950553) (lf 16711950553)) (lf 3227925)) (node (node (lf 48930482233353) (lf 837768490630152220) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042086981) (lf 1103463281961631756) (lf 55531042086981) (lf 55531042086981)) (lf 1876195) (lf 3391829)) (node (node (lf 12819095703) (lf 98963563118636) (lf 12819095703) (lf 12819095703)) (node (lf 44535388872717) (lf 891813890416492552) (lf 44535388872717) (lf 44535388872717)) (lf 69826572574823) (lf 123154362793995))) (node (node (node (lf 319495) (lf 1035947770123173978) (lf 319495) (lf 319495)) (node (lf 3557187619) (lf 9150539923744552026166) (lf 3557187619) (lf 3557187619)) (node (lf 52232775721031) (lf 7969741119849947774998) (lf 52232775721031) (lf 52232775721031)) (lf 1941725)) (node (node (lf 46732801122309) (lf 8265096191712208519192) (lf 46732801122309) (lf 46732801122309)) (node (lf 102816283967642) (lf 1008923971792142422) (lf 102816283967642) (lf 102816283967642)) (node (lf 120410617757850) (lf 1071947978162028582) (lf 120410617757850) (lf 120410617757850)) (lf 3244321)) (node (node (lf 119309428007061) (lf 954865381221548060) (lf 119309428007061) (lf 119309428007061)) (node (lf 15369543813) (lf 134700912590880) (lf 15369543813) (lf 15369543813)) (lf 1099004218327990436) (lf 3162463)) (node (node (lf 2885984291) (lf 1144030862041055276) (lf 2885984291) (lf 2885984291)) (node (lf 8707800064226900869260) (lf 7010429357724455305228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 202317723713640) (lf 2953019403))) (node (node (node (lf 352267) (lf 1144040758250029158) (lf 352267) (lf 352267)) (node (lf 1098979476296319140) (lf 9150539925943575281722) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 972895731106496662) (lf 891795196571336726) (lf 972895731106496662) (lf 972895731106496662)) (lf 17249018081)) (node (node (lf 954862087250813060) (lf 981868289167409176) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 17114325179) (lf 1026940569324912730) (lf 17114325179) (lf 17114325179)) (node (lf 69825364418639) (lf 111063023288394) (lf 69825364418639) (lf 69825364418639)) (lf 3359031)) (node (node (lf 120409073868947) (lf 1144030862041055260) (lf 120409073868947) (lf 120409073868947)) (node (lf 14564253893) (lf 134706147819630) (lf 14564253893) (lf 14564253893)) (lf 127008828350631) (lf 3228009)) (node (node (lf 10773348923200854310916) (lf 1117019159478976556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040730831) (lf 936849886958714892) (lf 16040730831) (lf 16040730831)) (lf 2023635) (lf 139647037456412))))) (node (node (node (node (node (lf 155653) (lf 136348502523948) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 7822239241346715402292) (lf 12148056197) (lf 12148056197)) (node (lf 62128917192781) (lf 909804096851623948) (lf 62128917192781) (lf 62128917192781)) (lf 1108019663920054450)) (node (node (lf 81000833945388945089052676) (lf 83565836730392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 30239992635415) (lf 9150611983537613340730) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 1071939182069088278) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 47832447049751) (lf 1008889886931681304) (lf 47832447049751) (lf 47832447049751)) (node (lf 140200551866551) (lf 1144034160576168026) (lf 140200551866551) (lf 140200551866551)) (node (lf 105785658223678075989245982) (lf 12348883038) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277119)) (node (node (lf 981886983952621714) (lf 1008926169741606940) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14564335813) (lf 134703731163210) (lf 14564335813) (lf 14564335813)) (lf 1108016365720846534) (lf 3342703))) (node (node (node (lf 1597575) (lf 1026920779659116598) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 9150539922645040398388) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430150867) (lf 828752501322055700) (lf 14430150867) (lf 14430150867)) (lf 17114800375)) (node (node (lf 1140957193) (lf 981868287690637336) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 8265105231896812109908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384981) (lf 101165807943712) (lf 14564384981) (lf 14564384981)) (lf 3195149)) (node (node (lf 7896026205551422750854) (lf 112155286667292) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624713411) (lf 1144039658134306916) (lf 13624713411) (lf 13624713411)) (lf 1013430876934635680) (lf 3244363)) (node (node (lf 2080595991) (lf 139646433361948) (lf 2080595991) (lf 2080595991)) (node (lf 120410282221763) (lf 7969669054559328321544) (lf 120410282221763) (lf 120410282221763)) (lf 16040681643) (lf 3539321))) (node (node (node (lf 11074084997) (lf 116557293158484) (lf 11074084997) (lf 11074084997)) (node (lf 3020201997) (lf 9371972909123995729972) (lf 3020201997) (lf 3020201997)) (node (lf 119311307530389) (lf 7010456384819777716246) (lf 119311307530389) (lf 119311307530389)) (lf 136905775325369)) (node (node (lf 12013723795) (lf 7822257240352062128152) (lf 12013723795) (lf 12013723795)) (node (lf 1515673) (lf 1035944470044786772) (lf 1515673) (lf 1515673)) (node (lf 52232909840411) (lf 891813892429758502) (lf 52232909840411) (lf 52232909840411)) (lf 3277079)) (node (node (lf 88520954929301) (lf 1008905279020367900) (lf 88520954929301) (lf 88520954929301)) (node (lf 11953940565910645915652) (lf 1103473178103300116) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15504007331) (lf 3359063)) (node (node (lf 53328528744465) (lf 954865381221548076) (lf 53328528744465) (lf 53328528744465)) (node (lf 114912724082829) (lf 882780300735184904) (lf 114912724082829) (lf 114912724082829)) (lf 69826438291535) (lf 819738704125280280))) (node (node (node (lf 1630343) (lf 1035951068658057312) (lf 1630343) (lf 1630343)) (node (lf 12148170915) (lf 9150566945342316298294) (lf 12148170915) (lf 12148170915)) (node (lf 47834326425623) (lf 972878684648833046) (lf 47834326425623) (lf 47834326425623)) (lf 1720444884563640382)) (node (node (lf 117108257235091) (lf 9371900836136794882072) (lf 117108257235091) (lf 117108257235091)) (node (lf 434205) (lf 1035945569556414550) (lf 434205) (lf 434205)) (node (lf 15101305037) (lf 972881985465417790) (lf 15101305037) (lf 15101305037)) (lf 3211559)) (node (node (lf 7969822190145161576596) (lf 102262098051100) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12027736546106338197510) (lf 1103512761596231716) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 61029942616103) (lf 3408225)) (node (node (lf 6644097059) (lf 1117012562409111596) (lf 6644097059) (lf 6644097059)) (node (lf 5436465223) (lf 7969660049559096819724) (lf 5436465223) (lf 5436465223)) (lf 974931) (lf 102263641554972)))) (node (node (node (node (lf 286731) (lf 954862086109429812) (lf 286731) (lf 286731)) (node (lf 1026919682161262724) (lf 7822257255745224917044) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12396716473473078771728) (lf 5903633724897170210836) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2007221)) (node (node (lf 13691363460) (lf 963853888912588824) (lf 13691363460) (lf 13691363460)) (node (lf 11437512784544503578646) (lf 9150539935839179931724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769431) (lf 101165405290522) (lf 66526963769431) (lf 66526963769431)) (lf 3318163)) (node (node (lf 84023517546408279781031942) (lf 1026904285441196056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564833) (lf 9150612004428334268512) (lf 1564833) (lf 1564833)) (node (lf 53332689952801) (lf 972885277960503364) (lf 53332689952801) (lf 53332689952801)) (lf 3178821)) (node (node (lf 15944730714125) (lf 1026943867054456860) (lf 15944730714125) (lf 15944730714125)) (node (lf 118761216065732) (lf 1103512764549021776) (lf 118761216065732) (lf 118761216065732)) (lf 1108016365720617126) (lf 3457393))) (node (node (node (lf 873787397950718084) (lf 1144014369970962486) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368201) (lf 8412679166894570913844) (lf 1368201) (lf 1368201)) (node (lf 14698602707) (lf 747678908312502292) (lf 14698602707) (lf 14698602707)) (lf 17114783975)) (node (node (lf 5435957257) (lf 1143997876691894296) (lf 5435957257) (lf 5435957257)) (node (lf 101717107974297) (lf 9150548947436481200212) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509721) (lf 972865486751203360) (lf 123709622509721) (lf 123709622509721)) (lf 3162383)) (node (node (lf 48929945346069) (lf 123151745122332) (lf 48929945346069) (lf 48929945346069)) (node (lf 14161600707) (lf 1144050653250650224) (lf 14161600707) (lf 14161600707)) (lf 9445746396616225063072) (lf 3490125)) (node (node (lf 6375596055) (lf 918833285130780716) (lf 6375596055) (lf 6375596055)) (node (lf 14698537163) (lf 7969714090555602108424) (lf 14698537163) (lf 14698537163)) (lf 130857723052202) (lf 3359103))) (node (node (node (lf 13221601413) (lf 1008923973335646294) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 9372062981116543303732) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 720658410059857942) (lf 121510330671253) (lf 121510330671253)) (lf 1121531563521802424)) (node (node (lf 7748434236364146507923) (lf 8043699234030272217112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 8412697199984778100822) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 101166210596902) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490073)) (node (node (lf 88520954929289) (lf 1116991671687872540) (lf 88520954929289) (lf 88520954929289)) (node (lf 15369543875) (lf 1103500665894404116) (lf 15369543875) (lf 15369543875)) (lf 57731139018789) (lf 3178841)) (node (node (lf 10625756950164884619280) (lf 1116994970222805036) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 130306155323589) (lf 5534689831825006821388) (lf 130306155323589) (lf 130306155323589)) (lf 17114718439) (lf 1008889888475185176))) (node (node (node (lf 1188959098322862084) (lf 1035953267681312868) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12282388627) (lf 9371972910223507357750) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 7305766419586253045782) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 140754603131118)) (node (node (lf 117110136316053) (lf 8486466127796380549144) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823216672815) (lf 1144031961552912470) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701915) (lf 936856486981271620) (lf 69825498701915) (lf 69825498701915)) (lf 3326247)) (node (node (lf 1269787) (lf 112157702848540) (lf 1269787) (lf 1269787)) (node (lf 14430036163) (lf 134701315325990) (lf 14430036163) (lf 14430036163)) (lf 56631493189671) (lf 3375461)) (node (node (lf 11476983971) (lf 1117015860944044076) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 5682272791614206427148) (lf 6375989323) (lf 6375989323)) (lf 679987) (lf 123154362794012)))) (node (node (node (node (lf 548899) (lf 1035926879402246196) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 7896125296833490157620) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 123159329751244) (lf 7969669061156398088212) (lf 123159329751244) (lf 123159329751244)) (lf 8121147479)) (node (node (lf 647185) (lf 1035911484024258584) (lf 647185) (lf 647185)) (node (lf 101717107859607) (lf 8486529206778466173004) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 972862188216320026) (lf 53332287332377) (lf 53332287332377)) (lf 3383707)) (node (node (lf 118208171548823) (lf 9150620972045170425880) (lf 118208171548823) (lf 118208171548823)) (node (lf 140750240546976) (lf 9371981940512506298464) (lf 140750240546976) (lf 140750240546976)) (node (lf 1585320401457250336) (lf 111057654497354) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162439)) (node (node (lf 2214830101) (lf 1144037459110920220) (lf 2214830101) (lf 2214830101)) (node (lf 118761216065672) (lf 5460866824533992112136) (lf 118761216065672) (lf 118761216065672)) (lf 66528037642341) (lf 3391859))) (node (node (node (lf 4630585349) (lf 1008908580172857402) (lf 4630585349) (lf 4630585349)) (node (lf 1515657) (lf 8265123228703135580212) (lf 1515657) (lf 1515657)) (node (lf 14698569875) (lf 972878684514615316) (lf 14698569875) (lf 14698569875)) (lf 16577781943)) (node (node (lf 1812111379) (lf 7896017195049270280216) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 9150566961834990714964) (lf 16711622839) (lf 16711622839)) (node (lf 123709622493337) (lf 972878685588357156) (lf 123709622493337) (lf 123709622493337)) (lf 3293455)) (node (node (lf 18143619751945) (lf 136347495268380) (lf 18143619751945) (lf 18143619751945)) (node (lf 8338874188302428700867) (lf 134699301978120) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 6778806307) (lf 3260753)) (node (node (lf 12819112095) (lf 1008905279020367916) (lf 12819112095) (lf 12819112095)) (node (lf 44535388921925) (lf 747672311242735624) (lf 44535388921925) (lf 44535388921925)) (lf 1941709) (lf 3506559))) (node (node (node (lf 1105927) (lf 1117010364392734806) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852390) (lf 8412670160794827784246) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9003002017000365523092) (lf 828753600967917590) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2105565)) (node (node (lf 46731190542357) (lf 9150503878454858579992) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911211163) (lf 9371927891819419615318) (lf 105015911211163) (lf 105015911211163)) (node (lf 120960977617050) (lf 891803991993270310) (lf 120960977617050) (lf 120960977617050)) (lf 3277083)) (node (node (lf 88520954912905) (lf 963870381587218460) (lf 88520954912905) (lf 88520954912905)) (node (lf 15369609413) (lf 134700509937690) (lf 15369609413) (lf 15369609413)) (lf 1603338648727093284) (lf 3391835)) (node (node (lf 15100813465) (lf 1035944469373550636) (lf 15100813465) (lf 15100813465)) (node (lf 130305886822541) (lf 6124985642184786214924) (lf 130305886822541) (lf 130305886822541)) (lf 139654017630414) (lf 1116976279532273688))) (node (node (node (lf 1253513) (lf 1144039658738401380) (lf 1253513) (lf 1253513)) (node (lf 3557072917) (lf 1144014369366868022) (lf 3557072917) (lf 3557072917)) (node (lf 119311441649815) (lf 7674737329858134196246) (lf 119311441649815) (lf 119311441649815)) (lf 17249067257)) (node (node (lf 954862087250813074) (lf 8265123213309972791320) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 96114251522628260181950494) (lf 1008926170815397978) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701855) (lf 108864000032838) (lf 69825498701855) (lf 69825498701855)) (lf 3391789)) (node (node (lf 85232590957989897477251082) (lf 1035944469373550620) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15503909063) (lf 134704671424600) (lf 15503909063) (lf 15503909063)) (lf 108203214782563847118798886) (lf 3506533)) (node (node (lf 55528357404707) (lf 1117018059967332396) (lf 55528357404707) (lf 55528357404707)) (node (lf 7449862223) (lf 828753600296828940) (lf 7449862223) (lf 7449862223)) (lf 2007251) (lf 126450682527755)))) (node (node (node (node (lf 1335429) (lf 837769595309211702) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 8043735278220454035508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5704933443) (lf 6125039689778361270292) (lf 5704933443) (lf 5704933443)) (lf 8523800631)) (node (node (lf 1302663) (lf 810731499300421656) (lf 1302663) (lf 1302663)) (node (lf 7010591510958326464662) (lf 1035940071998275660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900403601495457816) (lf 855785095008075808) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3260681)) (node (node (lf 6715326495144419672198) (lf 9372062965723380514840) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 5033746499) (lf 1035953266137808996) (lf 5033746499) (lf 5033746499)) (lf 123709890961569) (lf 3293511)) (node (node (lf 2214846491) (lf 1144039658134208540) (lf 2214846491) (lf 2214846491)) (node (lf 12175202411205714526218) (lf 666607517949919240) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 15906660523) (lf 3424633))) (node (node (node (lf 4630683653) (lf 963886877550231636) (lf 4630683653) (lf 4630683653)) (node (lf 10994520702000933650442) (lf 9371954894725486215220) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1531272257522516036) (lf 7969849205141493235732) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1693419988264484952)) (node (node (lf 10403094675) (lf 810731503327019032) (lf 10403094675) (lf 10403094675)) (node (lf 12416622745) (lf 8486529211176512684116) (lf 12416622745) (lf 12416622745)) (node (lf 15101272217) (lf 972867686445547556) (lf 15101272217) (lf 15101272217)) (lf 3326229)) (node (node (lf 84628054144109948558278664) (lf 918833285130780700) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 55530505150469) (lf 134699570413580) (lf 55530505150469) (lf 55530505150469)) (lf 15369789635) (lf 3424597)) (node (node (lf 855771900802187414) (lf 1116991671687872556) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1495239061920104516) (lf 972878683709308936) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 62129856897103) (lf 136348502523915))) (node (node (node (lf 581639) (lf 119855828041818) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 9371900852629469298742) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 747680007824130070) (lf 52232775720983) (lf 52232775720983)) (lf 140753864851676)) (node (node (lf 83417800140907063963435012) (lf 8412670144302153367576) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 483381) (lf 9150593984532266614870) (lf 483381) (lf 483381)) (node (lf 15101305051) (lf 972878685991010346) (lf 15101305051) (lf 15101305051)) (lf 3277089)) (node (node (lf 119307817394313) (lf 963872580610506780) (lf 119307817394313) (lf 119307817394313)) (node (lf 8412670172895966150788) (lf 134700912672800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1099008066820014244) (lf 3244383)) (node (node (lf 3422855203) (lf 981902372551442476) (lf 3422855203) (lf 3422855203)) (node (lf 8707854109071898132620) (lf 7231790286609372577804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 202317723713616) (lf 98959536390151))) (node (node (node (lf 614411) (lf 136348502524016) (lf 614411) (lf 614411)) (node (lf 1098979476296319124) (lf 9371900854828492554298) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108004270019068054) (lf 936831192845123606) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2105593)) (node (node (lf 30238247673875) (lf 9150566928849641881624) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819292319) (lf 9371972930014716657754) (lf 12819292319) (lf 12819292319)) (node (lf 105785658228184424664186958) (lf 114361558171728) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3408183)) (node (node (lf 102265185853586) (lf 1008923970718318620) (lf 102265185853586) (lf 102265185853586)) (node (lf 13356277897) (lf 134703328591940) (lf 13356277897) (lf 13356277897)) (lf 135805726941383) (lf 3309929)) (node (node (lf 10773348927598900822020) (lf 1144040757645852716) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893198023) (lf 972878683977744396) (lf 13893198023) (lf 13893198023)) (lf 2023603) (lf 98965106622508))))) (node (node (node (node (node (lf 286725) (lf 819754097288069172) (lf 286725) (lf 286725)) (node (lf 15369412773) (lf 8412535051706494795828) (lf 15369412773) (lf 15369412773)) (node (lf 53331750395921) (lf 972854491634925580) (lf 53331750395921) (lf 53331750395921)) (lf 2040053)) (node (node (lf 81000834017446539126980612) (lf 810731499300290584) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307581975) (lf 1116994970223247418) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 720660609754202138) (lf 53332287348821) (lf 53332287348821)) (lf 3227907)) (node (node (lf 84022336846697872777953286) (lf 9150593950447406153752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1144019321196298398) (lf 9372063002007264231514) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1843297) (lf 130854232637534) (lf 1843297) (lf 1843297)) (lf 3309887)) (node (node (lf 18143888236565) (lf 1035947767908483100) (lf 18143888236565) (lf 18143888236565)) (node (lf 14027366537) (lf 134703731245130) (lf 14027366537) (lf 14027366537)) (lf 1108016365720846502) (lf 3375473))) (node (node (node (lf 1335443) (lf 1035927978913873974) (lf 1335443) (lf 1335443)) (node (lf 1368229) (lf 9371900851529957670964) (lf 1368229) (lf 1368229)) (node (lf 14698586323) (lf 828753600833699860) (lf 14698586323) (lf 14698586323)) (lf 16712130791)) (node (node (lf 2214731789) (lf 1026904284635430936) (lf 2214731789) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 8412679184486756958292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764505) (lf 101165808025632) (lf 119311441764505) (lf 119311441764505)) (lf 3244301)) (node (node (lf 1253401) (lf 116553870049308) (lf 1253401) (lf 1253401)) (node (lf 14161584323) (lf 9372063007504822370404) (lf 14161584323) (lf 14161584323)) (lf 1153045214430691488) (lf 3342667)) (node (node (lf 4228112411) (lf 1144050653250650140) (lf 4228112411) (lf 4228112411)) (node (lf 13758980291) (lf 675614717204676616) (lf 13758980291) (lf 13758980291)) (lf 15235375275) (lf 3187075))) (node (node (node (lf 13221568645) (lf 1117009264881107028) (lf 13221568645) (lf 13221568645)) (node (lf 1351104630041640972) (lf 1035926877858742324) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 117112149942421) (lf 693636812295585814) (lf 117112149942421) (lf 117112149942421)) (lf 1153058410315284696)) (node (node (lf 14161207443) (lf 7896044216647034552344) (lf 14161207443) (lf 14161207443)) (node (lf 2039993) (lf 9150621005030519259220) (lf 2039993) (lf 2039993)) (node (lf 1558297154224275530) (lf 909828290939273254) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293463)) (node (node (lf 84122774184073) (lf 1026919677798285340) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953940565911115702276) (lf 134702523645972) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1859779) (lf 3408215)) (node (node (lf 10625473221738958618640) (lf 1026922976333217836) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 121509793849541) (lf 891787499318853640) (lf 121509793849541) (lf 121509793849541)) (lf 69826438291503) (lf 837753102634795032))) (node (node (node (lf 1122313) (lf 123154362925152) (lf 1122313) (lf 1122313)) (node (lf 12148170899) (lf 8486511180285328752694) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 101165136855062) (lf 52232641372183) (lf 52232641372183)) (lf 1720444884563509310)) (node (node (lf 117110136283283) (lf 8043744270026546003992) (lf 117110136283283) (lf 117110136283283)) (node (lf 368669) (lf 9150621006130030886998) (lf 368669) (lf 368669)) (node (lf 14832804045) (lf 104465953439806) (lf 14832804045) (lf 14832804045)) (lf 3227943)) (node (node (lf 7969822186296669536392) (lf 1116994970222805020) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12027736550504854511622) (lf 134702523793446) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 57731273252903) (lf 3440993)) (node (node (lf 11476967587) (lf 1144034160575987756) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 666609716973174796) (lf 6376005711) (lf 6376005711)) (lf 974899) (lf 112159246352412)))) (node (node (node (node (lf 548875) (lf 963869285364187188) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 8264979113515059462196) (lf 1368103) (lf 1368103)) (node (lf 14027448525) (lf 6124994653782087483412) (lf 14027448525) (lf 14027448525)) (lf 2023543)) (node (node (lf 1671309) (lf 981868287690506264) (lf 1671309) (lf 1671309)) (node (lf 11437512780695877238806) (lf 8412724216084984234060) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348761) (lf 101165405372442) (lf 53332287348761) (lf 53332287348761)) (lf 3482023)) (node (node (lf 100615582834835) (lf 9150611964845915668504) (lf 100615582834835) (lf 100615582834835)) (node (lf 2105535) (lf 9371972933313251541088) (lf 2105535) (lf 2105535)) (node (lf 53332287299617) (lf 972886377472131142) (lf 53332287299617) (lf 53332287299617)) (lf 3195205)) (node (node (lf 1946378261) (lf 1035951066443415580) (lf 1946378261) (lf 1946378261)) (node (lf 972891882010476680) (lf 134704670769240) (lf 972891882010476680) (lf 972891882010476680)) (lf 62129454243941) (lf 3482023))) (node (node (node (lf 872488965) (lf 954865384644313146) (lf 872488965) (lf 872488965)) (node (lf 12416508041) (lf 8486466143189543338036) (lf 12416508041) (lf 12416508041)) (node (lf 14430134467) (lf 855785094202769428) (lf 14430134467) (lf 14430134467)) (lf 17114783959)) (node (node (lf 5436088337) (lf 6862999526919656341528) (lf 5436088337) (lf 5436088337)) (node (lf 136901614297269) (lf 9371909876321398472788) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711885015) (lf 87967910314016) (lf 16711885015) (lf 16711885015)) (lf 3211535)) (node (node (lf 18143619768329) (lf 125351036813340) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235342531) (lf 1103463281693196296) (lf 15235342531) (lf 15235342531)) (lf 1859683) (lf 3178833)) (node (node (lf 6375858207) (lf 954862082686615596) (lf 6375858207) (lf 6375858207)) (node (lf 14698504387) (lf 720650713478463496) (lf 14698504387) (lf 14698504387)) (lf 129757540335786) (lf 3383707))) (node (node (node (lf 11074183301) (lf 1026938371845161046) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 7896161326730020814902) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406084) (lf 720658410730946582) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153058410180837560)) (node (node (lf 1220629) (lf 8265060162915189489688) (lf 1220629) (lf 1220629)) (node (lf 4228341787) (lf 8486484176279750525014) (lf 4228341787) (lf 4228341787)) (node (lf 12765570287405265141786) (lf 101166210678822) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522841)) (node (node (lf 101715631349911) (lf 1144013269854748700) (lf 101715631349911) (lf 101715631349911)) (node (lf 117111747289283) (lf 134700107366420) (lf 117111747289283) (lf 117111747289283)) (lf 1603338648727339076) (lf 3277145)) (node (node (lf 10805829785) (lf 112157702848556) (lf 10805829785) (lf 10805829785)) (node (lf 114912724033677) (lf 5682263784414951669772) (lf 114912724033677) (lf 114912724033677)) (lf 16040911055) (lf 1026904286984699928))) (node (node (node (lf 1188963496369373188) (lf 125353386180708) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12550824099) (lf 1035927977370370102) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 855766398881218582) (lf 119311441748167) (lf 119311441748167)) (lf 1153061708850118846)) (node (node (lf 117110136283269) (lf 963853890657894424) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216672799) (lf 9372062999808240975958) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690001999) (lf 936857586492899398) (lf 53332690001999) (lf 53332690001999)) (lf 3162411)) (node (node (lf 50031738724379) (lf 981901273039798300) (lf 50031738724379) (lf 50031738724379)) (node (lf 15503777987) (lf 1103512761730449446) (lf 15503777987) (lf 15503777987)) (lf 65428391780423) (lf 3391845)) (node (node (lf 12013887651) (lf 1144037459110920236) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 828744804203675660) (lf 7449731147) (lf 7449731147)) (lf 1666396739890462770) (lf 123151744991243)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965107114036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 918833287546896436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 675621314274443284) (lf 1728595) (lf 1728595)) (lf 8121147447)) (node (node (lf 385035) (lf 83570400133144) (lf 385035) (lf 385035)) (node (lf 105015642841239) (lf 1026932872743518284) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865689) (lf 84669375430682) (lf 66526426865689) (lf 66526426865689)) (lf 3178761)) (node (node (lf 118209782161559) (lf 9371981900930087698456) (lf 118209782161559) (lf 118209782161559)) (node (lf 1597507) (lf 1117015860944175200) (lf 1597507) (lf 1597507)) (node (lf 12986944728738332016672) (lf 114356189380688) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3211591)) (node (node (lf 2214830093) (lf 1035953265466703900) (lf 2214830093) (lf 2214830093)) (node (lf 118761216049288) (lf 5534653800828964536328) (lf 118761216049288) (lf 118761216049288)) (lf 1621361844068098150) (lf 3252619))) (node (node (node (lf 1409392645) (lf 1116994971229945914) (lf 1409392645) (lf 1409392645)) (node (lf 101166211170440) (lf 9371927873127721943092) (lf 101166211170440) (lf 101166211170440)) (node (lf 1744981) (lf 101165002637332) (lf 1744981) (lf 1744981)) (lf 16577650871)) (node (node (lf 1812127763) (lf 8043591147639215128600) (lf 1812127763) (lf 1812127763)) (node (lf 12416639129) (lf 8412724220483030745172) (lf 12416639129) (lf 12416639129)) (node (lf 16711885013) (lf 101166076379172) (lf 16711885013) (lf 16711885013)) (lf 3326223)) (node (node (lf 48930482233365) (lf 139646432804892) (lf 48930482233365) (lf 48930482233365)) (node (lf 1613893) (lf 134699302060040) (lf 1613893) (lf 1613893)) (lf 6913024067) (lf 3342673)) (node (node (lf 10671579287) (lf 1026919677798285356) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921869) (lf 855785093397463048) (lf 44535388921869) (lf 44535388921869)) (lf 15906676941) (lf 9059926027))) (node (node (node (lf 73735) (lf 1144031962157006934) (lf 73735) (lf 73735)) (node (lf 1466419) (lf 8486457137089800208438) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 7010510428015306260502) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2007277)) (node (node (lf 46732801155093) (lf 7896161310237346398232) (lf 46732801155093) (lf 46732801155093)) (node (lf 104466155454634) (lf 8412724221582542372950) (lf 104466155454634) (lf 104466155454634)) (node (lf 120960977551514) (lf 972868785286086694) (lf 120960977551514) (lf 120960977551514)) (lf 3326235)) (node (node (lf 119307817394325) (lf 1008906378532012060) (lf 119307817394325) (lf 119307817394325)) (node (lf 15369674949) (lf 1103473178908606496) (lf 15369674949) (lf 15369674949)) (lf 1099008066820260036) (lf 3440987)) (node (node (lf 123156108132504) (lf 116555749425196) (lf 123156108132504) (lf 123156108132504)) (node (lf 8707854109071898132676) (lf 6272559594774731063308) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856913489) (lf 1143997877296545816))) (node (node (node (lf 106507) (lf 126452897808486) (lf 106507) (lf 106507)) (node (lf 1387137825643986964) (lf 7896161328929044070458) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804116066455) (lf 7969885235038023893014) (lf 135804116066455) (lf 135804116066455)) (lf 17249067233)) (node (node (lf 7822230218758660702340) (lf 8412697165899917639704) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819325111) (lf 9150593986731289870426) (lf 12819325111) (lf 12819325111)) (node (lf 52232909938767) (lf 1071965575314260038) (lf 52232909938767) (lf 52232909938767)) (lf 3408175)) (node (node (lf 85232590957989897410068490) (lf 116555749425180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8486466157489704943750) (lf 16443179102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407143526599) (lf 3359079)) (node (node (lf 55528894275619) (lf 1144039658134208556) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027448523) (lf 882806691430170636) (lf 14027448523) (lf 14027448523)) (lf 2007219) (lf 9060614172)))) (node (node (node (node (lf 1597573) (lf 963870384875814966) (lf 1597573) (lf 1597573)) (node (lf 12282290339) (lf 8412670159695316156468) (lf 12282290339) (lf 12282290339)) (node (lf 5704933395) (lf 828750302298767380) (lf 5704933395) (lf 5704933395)) (lf 7986798679)) (node (node (lf 1695879) (lf 837753097467297816) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925158) (lf 9150621000632472748108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900407449987498008) (lf 882806692772347936) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3293449)) (node (node (lf 7895918115861830975622) (lf 98959536521244) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 5570617411) (lf 9150621013826612281444) (lf 5570617411) (lf 5570617411)) (lf 123709890896033) (lf 3342663)) (node (node (lf 2214846487) (lf 126451354222620) (lf 2214846487) (lf 2214846487)) (node (lf 12175256455500754599946) (lf 828744803935240200) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 15906463915) (lf 3449251))) (node (node (node (lf 4630814725) (lf 1008922873824018516) (lf 4630814725) (lf 4630814725)) (node (lf 12550758563) (lf 8486529193584326639668) (lf 12550758563) (lf 12550758563)) (node (lf 1531272257522515988) (lf 891794096388620308) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 206716307161192)) (node (node (lf 12013707411) (lf 9150395792063801491480) (lf 12013707411) (lf 12013707411)) (node (lf 16711622837) (lf 1026937270790029396) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 828755801064947750) (lf 16711884953) (lf 16711884953)) (lf 3162391)) (node (node (lf 10330573015638421454868) (lf 954862082686615580) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11953940565911115702338) (lf 1103464382010146836) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 15369789603) (lf 3473749)) (node (node (lf 1318945) (lf 1144013269854748716) (lf 1318945) (lf 1318945)) (node (lf 1495239061920104460) (lf 101164197330952) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 62129856897071) (lf 83571943637016))) (node (node (node (lf 1122439) (lf 1117012563415990362) (lf 1122439) (lf 1122439)) (node (lf 3691405331) (lf 8265105215404137693238) (lf 3691405331) (lf 3691405331)) (node (lf 48934106488855) (lf 882806692101259286) (lf 48934106488855) (lf 48934106488855)) (lf 2089087)) (node (node (lf 83418980732527781374738436) (lf 8486457120597125791768) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 483373) (lf 1026938370301657174) (lf 483373) (lf 483373)) (node (lf 14832853205) (lf 101166479114282) (lf 14832853205) (lf 14832853205)) (lf 3227941)) (node (node (lf 119309428072601) (lf 1008908577555300380) (lf 119309428072601) (lf 119309428072601)) (node (lf 1630279) (lf 1103473179177041956) (lf 1630279) (lf 1630279)) (lf 1892455) (lf 3277151)) (node (node (lf 6644080675) (lf 1117010363385823276) (lf 6644080675) (lf 6644080675)) (node (lf 8707854109071898083468) (lf 7305577262904345001996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1657386792662138960) (lf 98965106622492))) (node (node (node (lf 1155085) (lf 136347495825419) (lf 1155085) (lf 1155085)) (node (lf 1098979476296204436) (lf 8486466146488078221370) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076770979996205891734) (lf 972859989193064470) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2105569)) (node (node (lf 30238650343447) (lf 9371927857734559154200) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325175) (lf 1035947768579670106) (lf 17114325175) (lf 17114325175)) (node (lf 105784551419033653416149022) (lf 1071971072872398928) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522871)) (node (node (lf 119857371898002) (lf 1026938369496236060) (lf 119857371898002) (lf 119857371898002)) (node (lf 14564335815) (lf 134703462727750) (lf 14564335815) (lf 14564335815)) (lf 135805726941351) (lf 3260783)) (node (node (lf 12148056227) (lf 136347495825452) (lf 12148056227) (lf 12148056227)) (node (lf 16040714443) (lf 101164465766412) (lf 16040714443) (lf 16040714443)) (lf 1859795) (lf 98959536521227))))) (node (node (node (node (node (lf 548869) (lf 837768495797583924) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 819754095744565300) (lf 15369281669) (lf 15369281669)) (node (lf 12396644407632502292496) (lf 972854492306014220) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2007269)) (node (node (lf 1155204) (lf 837753097467166744) (lf 1155204) (lf 1155204)) (node (lf 11437260579116744491030) (lf 8412670172889455689804) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426882133) (lf 828753601236353050) (lf 66526426882133) (lf 66526426882133)) (lf 3252619)) (node (node (lf 84023517438318590189256710) (lf 9371954879332323426328) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564857) (lf 8486529217773582450784) (lf 1564857) (lf 1564857)) (node (lf 53332690018385) (lf 130854232637544) (lf 53332690018385) (lf 53332690018385)) (lf 3350935)) (node (node (lf 18143888236557) (lf 119854284357660) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564237449) (lf 134704133816400) (lf 14564237449) (lf 14564237449)) (lf 1071983720075411622) (lf 3408241))) (node (node (node (lf 1597587) (lf 100064618741814) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 8043744285419708792884) (lf 11208532105) (lf 11208532105)) (node (lf 14295916739) (lf 7305658332095684329492) (lf 14295916739) (lf 14295916739)) (lf 16712130775)) (node (node (lf 5435957261) (lf 1035911484024389656) (lf 5435957261) (lf 5435957261)) (node (lf 12416639157) (lf 8486466160781729382484) (lf 12416639157) (lf 12416639157)) (node (lf 15101272279) (lf 1071957877122252832) (lf 15101272279) (lf 15101272279)) (lf 3293453)) (node (node (lf 18143619768341) (lf 117653515894812) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235326147) (lf 1144040757645934694) (lf 15235326147) (lf 15235326147)) (lf 1153045214430625952) (lf 3391821)) (node (node (lf 6375596059) (lf 819754091852234796) (lf 6375596059) (lf 6375596059)) (node (lf 14698520779) (lf 675614717875765256) (lf 14698520779) (lf 14698520779)) (lf 130857723248842) (lf 3219847))) (node (node (node (lf 10000375941) (lf 1144030862645379156) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 9150620987438333214772) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237781) (lf 828750302432985110) (lf 121510599237781) (lf 121510599237781)) (lf 1153058410315284664)) (node (node (lf 12013756563) (lf 9150422813661565763608) (lf 12013756563) (lf 12013756563)) (node (lf 16711622809) (lf 9371981933915436531796) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224275482) (lf 936849888703545382) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326231)) (node (node (lf 101715094462613) (lf 1035926877187244060) (lf 101715094462613) (lf 101715094462613)) (node (lf 13758931139) (lf 1103486372243030036) (lf 13758931139) (lf 13758931139)) (lf 1859747) (lf 3424599)) (node (node (lf 87046200935750735069642768) (lf 1035930175722176556) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 112713566560397) (lf 972852292611670024) (lf 112713566560397) (lf 112713566560397)) (lf 110621361578709332299202606) (lf 954846692946640920))) (node (node (node (lf 9739988966106397196292) (lf 1117015861950873696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12550856883) (lf 8486529194683838267446) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151174) (lf 101165136936982) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1720444884026638398)) (node (node (lf 99516071190661) (lf 8265105198911463276568) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564735) (lf 9371981935014948159574) (lf 1564735) (lf 1564735)) (node (lf 1008927827197329612) (lf 104465953521726) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3260711)) (node (node (lf 7969822190145161576584) (lf 1144016568389681180) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 98531217821735768159698950) (lf 1103490771497566246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61029808365639) (lf 3490145)) (node (node (lf 12013838499) (lf 1026943867054456876) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 666609717644263436) (lf 7449747535) (lf 7449747535)) (lf 811091) (lf 116557292929052)))) (node (node (node (node (lf 286739) (lf 981883683873701940) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 837768494254080052) (lf 56628540137507) (lf 56628540137507)) (node (lf 15101206735) (lf 828744804740546580) (lf 15101206735) (lf 15101206735)) (lf 8523817079)) (node (node (lf 13691363460) (lf 1008889885857382424) (lf 13691363460) (lf 13691363460)) (node (lf 11437512784544503480342) (lf 1008918474234003532) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426882073) (lf 855768597904474138) (lf 66526426882073) (lf 66526426882073)) (lf 3514795)) (node (node (lf 118207768879251) (lf 9371972893730832941080) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515681) (lf 1035951067114553440) (lf 1515681) (lf 1515681)) (node (lf 1585320401457315920) (lf 108858631241798) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227973)) (node (node (lf 1946378253) (lf 123152819290140) (lf 1946378253) (lf 1946378253)) (node (lf 114362498449544) (lf 1103512765085892696) (lf 114362498449544) (lf 114362498449544)) (lf 66527500755045) (lf 3506545))) (node (node (node (lf 1409359877) (lf 963872583899070522) (lf 1409359877) (lf 1409359877)) (node (lf 1515685) (lf 963869283820683316) (lf 1515685) (lf 1515685)) (node (lf 14430134419) (lf 909828289731313684) (lf 14430134419) (lf 14430134419)) (lf 17114783927)) (node (node (lf 1204243) (lf 7527082313574408159256) (lf 1204243) (lf 1204243)) (node (lf 1515703) (lf 8486484175180238897236) (lf 1515703) (lf 1515703)) (node (lf 14564384921) (lf 828753601907441700) (lf 14564384921) (lf 14564384921)) (lf 3244303)) (node (node (lf 48930482233367) (lf 126450682658844) (lf 48930482233367) (lf 48930482233367)) (node (lf 14161633475) (lf 1103473177297993736) (lf 14161633475) (lf 14161633475)) (lf 6913040483) (lf 3211601)) (node (node (lf 10805829787) (lf 963869282075574316) (lf 10805829787) (lf 10805829787)) (node (lf 981897982156300482) (lf 828753600028393480) (lf 981897982156300482) (lf 981897982156300482)) (lf 130857051963562) (lf 3408255))) (node (node (node (lf 13221666949) (lf 1035945571099918422) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 8043735279319965663286) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406036) (lf 828752501456273430) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2105589)) (node (node (lf 46732801122323) (lf 8412634115505134338072) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638576050203) (lf 981902374027870294) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733373595) (lf 1071957877524906022) (lf 121510733373595) (lf 121510733373595)) (lf 3162395)) (node (node (lf 119307817394327) (lf 837769590141796380) (lf 119307817394327) (lf 119307817394327)) (node (lf 125908377182403) (lf 134702523662358) (lf 125908377182403) (lf 125908377182403)) (lf 1603338648727339044) (lf 3342681)) (node (node (lf 123705863954585) (lf 1144026463994478636) (lf 123705863954585) (lf 123705863954585)) (node (lf 121510062301325) (lf 5903624713299868942348) (lf 121510062301325) (lf 121510062301325)) (lf 17114718415) (lf 1035911486239457304))) (node (node (node (lf 1188963496839159814) (lf 1117018060974129252) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12550824083) (lf 9150620988537844842550) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 855766399552307222) (lf 119311441748119) (lf 119311441748119)) (lf 140754603131070)) (node (node (lf 810731505810817156) (lf 9150548914451132366872) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11732412989545260630046) (lf 8412724223781565628506) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 69825498701911) (lf 972886383511928902) (lf 69825498701911) (lf 69825498701911)) (lf 3195179)) (node (node (lf 85231410240267290920763402) (lf 1008922871206674460) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14430101703) (lf 134703463465030) (lf 14430101703) (lf 14430101703)) (lf 61029808136231) (lf 3424613)) (node (node (lf 15235113123) (lf 1035953265466703916) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 6272586616372495335436) (lf 6375989319) (lf 6375989319)) (lf 2023669) (lf 125353386082332)))) (node (node (node (node (lf 1106053) (lf 1116991672695062580) (lf 1106053) (lf 1106053)) (node (lf 10847144912192639614982) (lf 9371864822732938641460) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5839167571) (lf 675621314945531924) (lf 5839167571) (lf 5839167571)) (lf 8523800679)) (node (node (lf 647215) (lf 1116976278524887064) (lf 647215) (lf 647215)) (node (lf 105015642742935) (lf 9150611993433217990732) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 828753601639006240) (lf 66526963769369) (lf 66526963769369)) (lf 3211529)) (node (node (lf 100615985488019) (lf 1116976278525575192) (lf 100615985488019) (lf 100615985488019)) (node (lf 4765294659) (lf 1144037459111051360) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401054597152) (lf 1071975465952723032) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227975)) (node (node (lf 1946329101) (lf 125351842578460) (lf 1946329101) (lf 1946329101)) (node (lf 1663051) (lf 828743704423596040) (lf 1663051) (lf 1663051)) (lf 1621361844068098148) (lf 3375481))) (node (node (node (lf 2483134469) (lf 1144016568994218042) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 8412724202890844700724) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 101165002719252) (lf 46734814781461) (lf 46734814781461)) (lf 9372063017957162926262)) (node (node (lf 5570224147) (lf 8412526029114077249560) (lf 5570224147) (lf 5570224147)) (node (lf 16711622839) (lf 8486511196778003169364) (lf 16711622839) (lf 16711622839)) (node (lf 14564368537) (lf 101166076461092) (lf 14564368537) (lf 14564368537)) (lf 3195157)) (node (node (lf 48929945329673) (lf 819754091852234780) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042021443) (lf 1103512759717183496) (lf 55531042021443) (lf 55531042021443)) (lf 15504023779) (lf 3375445)) (node (node (lf 12819095707) (lf 1035926877187244076) (lf 12819095707) (lf 12819095707)) (node (lf 42336231399437) (lf 882806691161735176) (lf 42336231399437) (lf 42336231399437)) (lf 1957999) (lf 98965106622475))) (node (node (node (lf 188423) (lf 1008926172358901850) (lf 188423) (lf 188423)) (node (lf 3691421747) (lf 954863184077553718) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 7305658333195195957270) (lf 1761367) (lf 1761367)) (lf 2007261)) (node (node (lf 46732801187861) (lf 8043735262827291246616) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466155454618) (lf 8486511197877514797142) (lf 104466155454618) (lf 104466155454618)) (node (lf 990912328639266970) (lf 91266445197350) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178785)) (node (node (lf 119307280490633) (lf 1144014369366392860) (lf 119307280490633) (lf 119307280490633)) (node (lf 14295801989) (lf 134702523744288) (lf 14295801989) (lf 14295801989)) (lf 1099008066820260004) (lf 3473755)) (node (node (lf 2617548835) (lf 1117009263874179116) (lf 2617548835) (lf 2617548835)) (node (lf 8117504253868195217548) (lf 828743704692031500) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1657386792662138960) (lf 9060057116))) (node (node (node (lf 221195) (lf 1117019160485757030) (lf 221195) (lf 221195)) (node (lf 99517816152213) (lf 954865383100809274) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270019068102) (lf 891795195900248086) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2105599)) (node (node (lf 954862087049461892) (lf 8486484142194890063896) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325087) (lf 8486529214475047567450) (lf 12819325087) (lf 12819325087)) (node (lf 69825364451415) (lf 936859785516154954) (lf 69825364451415) (lf 69825364451415)) (lf 3391797)) (node (node (lf 120409073901723) (lf 1117009263874179100) (lf 120409073901723) (lf 120409073901723)) (node (lf 14027382981) (lf 16443179112) (lf 14027382981) (lf 14027382981)) (lf 131407143526567) (lf 3457383)) (node (node (lf 55528894341157) (lf 126451354222636) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027448519) (lf 909828289194442764) (lf 14027448519) (lf 14027448519)) (lf 2023651) (lf 136348502523932)))) (node (node (node (node (lf 1204359) (lf 981884783385329718) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 8486457135990288580660) (lf 15503515811) (lf 15503515811)) (node (lf 6107619411) (lf 7969714097152671875092) (lf 6107619411) (lf 6107619411)) (lf 7986798647)) (node (node (lf 1695903) (lf 954846689523761176) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925142) (lf 1117004865827897420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987481624) (lf 891813892027105312) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3326217)) (node (node (lf 7896026202252887867526) (lf 100059182366748) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 6644359235) (lf 9371981942711529554020) (lf 6644359235) (lf 6644359235)) (lf 123709622460577) (lf 3162443)) (node (node (lf 4228128799) (lf 1117019159478976540) (lf 4228128799) (lf 4228128799)) (node (lf 120410416455883) (lf 7231799291609604079624) (lf 120410416455883) (lf 120410416455883)) (lf 16040878283) (lf 3473785))) (node (node (node (lf 9463472261) (lf 1026937272333533268) (lf 9463472261) (lf 9463472261)) (node (lf 12483649698) (lf 1026919678603984948) (lf 12483649698) (lf 12483649698)) (node (lf 1531270608053633044) (lf 972858889681436692) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 206716307161176)) (node (node (lf 14161191059) (lf 9371756720948718764056) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 9150611997831264501844) (lf 12416622745) (lf 12416622745)) (node (lf 9150593986187843240088) (lf 855785095410728998) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3211543)) (node (node (lf 10330573015638421454856) (lf 963869282075574300) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11953868503918561476612) (lf 1103469879568367636) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1892579) (lf 3490133)) (node (node (lf 53328528777241) (lf 1116992771199516716) (lf 53328528777241) (lf 53328528777241)) (node (lf 1495239061920055308) (lf 101164197412872) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 69826572574799) (lf 83571943768088))) (node (node (node (lf 1237127) (lf 1144034161180262490) (lf 1237127) (lf 1237127)) (node (lf 12282405043) (lf 8486466144289054965814) (lf 12282405043) (lf 12282405043)) (node (lf 52232641470535) (lf 891813891356016662) (lf 52232641470535) (lf 52232641470535)) (lf 69826438225983)) (node (node (lf 83418980840616371454885892) (lf 954846691403137048) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 483357) (lf 9150611998930776129622) (lf 483357) (lf 483357)) (node (lf 14832853197) (lf 891817192172601406) (lf 14832853197) (lf 14832853197)) (lf 3309861)) (node (node (lf 6789122479188201341064) (lf 1026922976333217820) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 56630687883331) (lf 134701181026340) (lf 56630687883331) (lf 56630687883331)) (lf 57731273482279) (lf 3318163)) (node (node (lf 2886000675) (lf 1144031961552699436) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 7453151215494289850380) (lf 1695823) (lf 1695823)) (lf 202317723664464) (lf 98959536390155))) (node (node (node (lf 42334217805837) (lf 139647037456496) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 8486529196882861523002) (lf 1499191) (lf 1499191)) (node (lf 1108004270018969750) (lf 972859989864153110) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3162371)) (node (node (lf 47832447000599) (lf 8412724187497681911832) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325151) (lf 9150621008329054142554) (lf 17114325151) (lf 17114325151)) (node (lf 105785658228184424664121374) (lf 118759604600920) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211583)) (node (node (lf 119859250970779) (lf 1035945568885194780) (lf 119859250970779) (lf 119859250970779)) (node (lf 14027382921) (lf 134703462809670) (lf 14027382921) (lf 14027382921)) (lf 131407143297191) (lf 3285391)) (node (node (lf 15369281699) (lf 139646433361964) (lf 15369281699) (lf 15369281699)) (node (lf 16040714439) (lf 101164465848332) (lf 16040714439) (lf 16040714439)) (lf 1859763) (lf 100064618266668))))))
set_option maxRecDepth 524288 in
private def p24081 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c085410780ae041a084c0570211041602b8104873301ec1cc408380ea020a1ddc403077508ee03c823a873b01ec1ce47478f3a1d1a3b7c79d0edd1c9e3d487268de71ea437946858f2a1a123b4c7950ef11b763ca86dc8d731e5435c471f8f4a379233fc7a50cfd1c263d2871e8d9b1c2436647678ed21d9a39fc7690e7d1cae3b4872a8eeb1e343bb47298f1a1ca23b8c78d0ee117b63d685ec8ebf1eb43ba47078e0e1e0a3a7c7070e9d1cd638387348e231c1c388475d8ebe1e023a6c75f0ef51b7e3af86de8e1b1dfc3ae46f58efe1d3236dc77f0db51a0e3d386828d131e9c38645ed8f2217b2129c6f504a5005634480148d0b1a1400a46838d06005233fc67f0029019e054805500cd368e05a80571b45351e3028d468c9b181432645578c0e155a111c0610445113e304844e8237017c08d412180be0482091c05f0245047e02f811e823b017c08e45558c0e15522adc6070ab51566303855888ab182422a44518c121142226c6090899114e304845284f7182c13d427d8c1609f213cc60b04f1191e30286468c97181432546498c0a19226a6c60b1a9934760308d1c838b04e40e3414d80be06c40a6811a80cf071403346e78362017c0a186e69bb315140154d8f834a01641428dd889eb13dc27a8ddf05e50dd603183748e0b1d7c38246e5849a01640d28de11b1e1b943ca870093b713bc4ed47258e0e1c92367c7a50d9d3826013835a8ddf06c405046b18dde08ea10ac0590429026635880989c0f12ec2954e0587ee0282701c3ff0141380638986949bff1b4438a4dfd9ba6072a6fdc31b073937e638a87218f4e1c826fbc077049a1aae02a80990d561e9434a806b000a36426fac04b0111140e32f85029b5702646d58106852f0a5c1824df380c202826f8c1a500ee37c2374c2850dd137c605a82851b7d37be01680849b670f8402a8db2800f015400380688d6b1ad404c4de380aa378a6f6c65f05e537ae02580869bd3015409681069bcf1a64398468780aa1a1a6f2c6ab0131378e04c86ab0f4a1a540354d919b2208526efcddf01311e4e3d487930bd9378616782ee80df01540374daf80aa00cc0344d9d8a16102a374c0550d8a1d7c3748213001e00146ce46c580aa1a743628dae9bbf1ac4381c77f0e051ab600a80990d5a1a0a387c7950e1d1c76383871c9b3f0b3c04c8d9f02dd07166e081c49bbb0154051808100d2376e34c86a49bb302d40824239859e08e26ebc41f09d2131a6eac4e91619374e36086d88de31cd438386a88d4f1bc43af86a69b03106424a8d808d1f1a3c39f4dd19aae14426e7c60f0c7937363d787538f521d4a3cdc79d0f351ace35980988e931d243b487b28e731ea439c4dcb844a0a726e4c61909de19926e3c58f1a611eae3d687ab1af51ade35b87a70d2d37161fc80a08ddf026435686ee8ddb1e943764dc38f2a1b926e0c6d90d331e5434c4dbf80ae02646d5810a9b7b027c18246a38f4e1a8a6ddcd230ed536562a785ed1b2a1daa6dac049010d369e3d386ee8e2f01646da46e1807e021a345c92f128e07dc4ca46818dc21ba4340868b0d2a1c6c6d346af8d5e0262343c0990d561abc34086870d2a1c5c6d3cda700d536e63ca87169b6f1ba43af871a9b6b077c10a4db386360d8a6d8c31b08ca0d9a6d7c067000604126d6c3f5014136a66d480988d831e543604dab8d821e543574da98d62353c0824da7800e0d8a35ec7a50d7936960338d8b8132362c34a46d38efe1b4a6cccd990dc1368e0d181049b431e9437046d18f4e1b42389c7a50e25367e36886ad8f4e1ab2373c0b902351b0e361877f0dcd367608280671b371af46ccc7a50d29365e3d386b69b2b1eb43c84d938d161ba26c8c6e901321a2c3594d8f83be084a6c6c0c10305362e3d286aa8f17011c043468d8d1a1e2a6c4c60f0cc63496692863a9b0f081454e4d298c1e34a26c2c4830c7d1bf6304835109ca1132348c6910df9360e16f892c9b0310f439f863f0d1f1a3c3d046938d261eaa6bfc1bf0a2135f608a82a09af7183c33246f78f521bda6bcc60b1af11a4e34987970c7d35e612f827a9aef18a4302867b056619226bac60f0c7d35ce0f3802a9ae31cec21e461b8c36199237cc7ad0df135be39c87a90ec535b603983929ad7189c256867b0c891cee3ce873a8d971a3c3654d698e6e1d463d687509acf1d443d687968c8b18143224d658e6e1d0e3d687429ac718842468d6181fe11a26afc6610bae35763d587ad0f09356e31d8d598a1e355e3cd879d0ec9355620b843a953f0be416b447f865211fa54ec60b057209e254dc143152f02e40774a95952a2a5c2c6859315392a5e54f858f15352a5654b8a950b222a4a6a9c09f03a9354638c8d4f8efe1b0a6a6c26104f107a604e802a83cf079c0f486029a9717dc6a4c5fd08f530f661f8c1508ba30f2326c67b0c99351e312864a9a8b13ac2894d438362052c0ea47598f4a1d626a0c1431a7f02e40784d3d8972193269dc6050c46192269cc4070e261e94396447f87f60eba23cc47f0bf211e269bc37708f134d619183c104130fd41d74201841208040154d338c2a125c31f4d318c7a153c697c7990edb1ea43b64d2d89c6196a695c40f014134a631e8d278cc634963cb8d238f5a1eaa690c613091e18fa68fc427085200aa68ec1eb0445346e274841f0989) (q (ReplayFast.packedGroup 6 0x3d160a1811c9e87013c1ad844907250e7e26f839f1cb13d062538521051e34aa739c675094214842118e7308ed22de45b8f41112203544b84f4181a2035c46d48b7916e25140698a1c8f8f1ef43e380d70f813cfe79f87dd01aa1f9a79fc0d301a2202a79ec05f01413cee3cc876d0a993ce6308863a9e6f108c79ac6350c0538361c88e0d07293cce2f482749e6318bc17e8f029e5f183c31d4f2d858a3c62795c5370aa91cae39587729e5318d423b44c589d61312793c34b06b200aa704c0191c111dbe3b787889e4b189478c4f2386aa0e426cccd9900d53c863a184689e3f034c7824eff895a3bfa78ec67b0c46191a78dc0ff18c93c6633d8646895312a477f416383a6058a78bc7971a413c5603981669e2716dc3384f118e7e10ea787c073095e0dcc1c84f0d89621132785c4e109423a3a784c5c70eba1aca174c2e91a513c1e20c843c9e0b105c244843c9e0719dc3374e6787d2399a0a3c653028e1b9c18947a38c2a0a2c348c63f0d221e8a780c4eb098d3bfe313864883df36bc6cd810483db07b40f786029dfb01640eb867e87db0fb418d856f06cd3bee26f8eae9df309340d686ae81cf0aec073827c9def141c2804ef5836e0b4c0bd4ef38c2e198a778c1b301413bbe0f2823e8f571eac3cb4eed8832131a775c5931a5f154c697863c9dd30dac015428f80be0a3a773c5d91dcb1a343cf4ee38f321ce421e4ee186360fa472ece5d06c13b7e5f18131179537366e684c68bcb16bc2d983ae851f018c23c4287850e17941474edd805a0ed40414edb8ade0d9276cc4c307313b5e28284069c3300ec70c4ed58b6616a2769c43909311ade21c86b700d13b4605880b517991ade35b80dc9c83390403446838d061a5a6d5c0571b553b3e028802a9d9b0fc42b083629d9706d406081229d930bd413382d49d8f3af427787371d8b348c3304e6d85ce39b2761c1d309c21492760ceb9090a13bc75e82e70e720c4c3b181bd0a213afe297854e9d7b105c242843c8ebf15cc3af876a9d73105c75c4d958a5e365275dc7670f653ae62428dc9087a3ade39d87b09d6b0b143264eb381d60aec13d4eb189c21132757c42b09a503e605d817a81e703e400c80f29d5b109437e4eab884a1132754c68d0bbd3a9e26e8425089d3a960e9867d0a553a8e1a884529d431ce43b6854d0bce10ea74fc4170e7210ea74ec42508a53a6e31a829e9d330d5474bc42308a13a5616181689d27081413e4e918cfa1482747c423089d3a3631a8115053d3a2e33e860b0cb539de26f8e769d131d8c2874e87808e0222742c073072935c620c8d710ea93a0e3cc863e9d031d8c3b287390f3610f42f1863e9cff14f429d802a9cfb10942684e7b8bde196a73cc41f099939de1d384d09ceb12c42904e7386ee1132400c5390aad1fce3f982e5100139c617c866e9cdf375c73587549cdb06f41894e6b8f3618fa647c67d0cb531b620c84ca988b016438d8db91b261abc005821485e70b3c1794c439886068c6364c43988a310c0d58c8e988b06a40d281ad188931b60d381a518d939a635187149ccf0c6c732c3631c0201aa731c05708ca1e0c6a8810a9cc314fc2d34e5f80660d8c72ece0100d1396e01f80889cb310ac2684e57836a03040bd45298976148e29486530a453956063826102f537660d4828502091a1621584db09a10cde05d81af02f507ee2d88336819305ec0bf80c909a1037e35c86dd0d0a07ec06f45478a8e37626d3c027017a02fc1ba85758aea15ec30146e38e2e0b3c6d386e286570cb419586029ca70f2c7264e5180f2092435886b500261c741b04d9f80f209246cf46b180f2092416786b09b4f369c11d4d999b320852727c2851b1e1b0c10947a98f520852726c3110cb5392e27481c69b6f36dc10b4e4980be06e40504e478c5a19d43374e45805a0ee4721c0691bb7376c0414e418d3e1cd42054e3f8b6616b271ec5cf0cd538ee29c85548ddf017c3774e39814600b40344e37861a196a71ac4e50cb538ce17b80a09c6303c407c80bd04f138be2e9853f0b5938b625184230df938ae18b83609c5302e40914e278372017c6e243378a7216b20fdc33703f536de6db83649c4b14fc2c44e2380de379c2034e21805a061c0cd80669c3f0ee40414e1d8d2a01aa70dc6c3043500566a78014879f0f3c0444dd38a12116c0e38dd3020d386621c80dc9c2f0c841ba4e1583ce082a709c025023938462b28e0f862e0d8a706c3f706e9382e05c811a9c0b14bc6984dfb8b66196a6f8c025018609ec1054def8d2a01ba6f4c69900dd37960cd8185026600bc0334de19b3601a26efc327064a180a6eec1a70e3d34ee3398d3a9b6319d4316866a9b3b1d9c2874d918546047269ec12d1b451eb66c9869d00d50a8e31a829c85370a6c2fd82a2843308643d4cdb706c51e9e34c806a8f4b01646c8468180b61a0211cc07904711e7605584068f2b0f946ce479180f637ea281c3f30a051e361268df08f070fac6d8478180ea37723bfc0631c091dee0ce8de88ef301d46f747778c0a34f2035c05500d501b602a806c80d30154034416f80ee05ba109c0590425021603a808482e301dc0b8417580ee05d21b1c05b06c5020603a8080873701ec1cd436180b60d821b3c05b06cd0d9602d836482e701dc0b9421780b2085a10dc0590435086602c82188217) (ReplayFast.packedGroup 6 0x40de2c78f38a06b08842c450338e7e1102740ce810a2d40c67938554a05f0ce46aa4fdb9fb619ba373c6e708f140b603980eea05718ec79786130c2a29827f0c02b01de3f826b3cd6709952b2e2778acaa053183c7355027855e0a6a812c0bb01dd21fe43f886509de2142744c7531d11408e0128182a043095c13a501f885a00aa80ec0d51b01406e33b866aa0331cfc3b950178b223ce280ac5fd0bee11da809c3531e5536262dc85911b11404614f900f836a03040be500d8bd610f2805c5930bb13fb633b8feca0131e643204fed85f23fb2801c2e702d60b5a6b8cd712005401e30b85b90cc12bf62758afca00b035c06a8898a00710642625001805609bc6b4c42f0c0531b620c8c6d1ad210ea7ffc4f715ad3ff675087988ea31d443b04ffb81a636027fcc491088138a671481669aaf355c3204ff78f5618fa616cc2d1872197c61a4ff58b723bca7f9c1af014134962b28d249fe30ac414d4fef8f3218ea7f6c5a30ce13fae1be8586941f283c16f894891ab122c46a488785b6221a7f4c2e30fcd283650682e305b62572506ca0d05be250a505ca0b1fcf0b6c1718958941724f416f8a0a8f4f02ac3d34dd38342374a6cfc1a51b3d1ac60d286b09be302e46f8475f8b1a1d7a79dc58f1e75001e05580069df3016477c41c581520712763c6191d8d3bde1f28ef69cc706ac73142f384920bca727c24d1c9d369e1ff8da69f87184c7e14f9381663e4a0bac1a702e93cde3048f369db70fc476d4e1f814e387a722c0a71c8908e612482388f2b02b43ca4503835a140a3c1c05b0f053f962708f0c87330f841cc4f95806a3e527a2c1b11e8939ce3168e72852f06e414b4f4f81823d3a7f1c58d1d7d3a4e15c8e928ef3028c3bc47778cf21dda7a3c6771e8d12a633c84a8879f011c1e74fe18646114a7efc14f1aa53f762b786808ffb100c28747d98fb21ff27edc5fb05a91f6617182e10fb13f667828fd78d1e34827eac5fb153d3f4e133829c9e0b035478246e79e521b9a796c4a308991ff63fe82e50fbd18963128f2c9e8f0bf47a34fd1895e11e2732ce65042d3f3e2ff85889f9b14e42d885568bcb17942d44fcb8bbe3b943204fc98c020a827e3c26105ad38a60908e2902d11a0673286809f8b013407b4a7f8b26164453f4fc3890e105c23549bb85c60b944dd4fc189c2113a7dfc61d0c26186459448d19216234419c88de8f0300b43c04fbd808202e40a280f09f77248c496833912493ee621284d29f6f180c6ef8fb58a8600aa692c60f1a4a19821ccc31907660e627d9c03d0a960d027d8c25f01dd1d7e2978ebf0b721d7a06fc03b01bd3ebe244848d091e2ae2647cc8f03a93cee308852f1e7618f27d6cfad107a122c41d4fad8922121c4254fab8f96018c02f848508f21f227a6c56f1e993ea627284529f4f106421d4fa58d2619827d1c193038d3e86773863a9f3f0ad44104f9d850a20727cdc1ab1f3311940834f97845e155a7cac191014a020a7c9c035031603727c8c06300c218c42c44f8f8c621202109c1d704253e36031805f0bfa17dc24041e3825a078a7c5c6130c7d078e05481e29f1320343f4c2e30fd11c5e12387168ff71fec3ebc2e30fad3e1e16d88349f0b0b6c17c882e9efb03ac3f5c7eb05c620420f1c1871ef907860f181e10bd93e0e29b85569f0309343744f7f902e162e17187f68b0f162c2fb8586993b31740968c9c9efb00b47214f7b8c1e19827bcc3a70b4d3dde18d83989edf200c40b81f710dd3dae3b385109ccb004c0028e649a230b14688867b1ede191c3128f771ece01847b58cca9eef12f43e74f75806601a47b9c3411ec71a2434b4e698a5e153207ec05f00ba3d8a07dc0fd01f61ab26b2c6950e260d8268cce690105344633d8f6f1a221004031805d1ee212b425a838f066a0b147b784830c8e18343128f671a323dac4128841109e105c07f8d649ee318a41598f189edf34447b6c40100c601741c942ad8c520ab47ae4e5f862e397a688c2c51a2119163118644978b018c02f805d178e2e9422e8bc48c8b19cc3224d119a22017c031847900c233fc6788c65199611743258625109e3dae2b28d029ed32eec0978b9c9ec71b0c7b18b9700be01747b2c12717393d8e02f86c300ba2ea2361c6c3025a04cc60746c3983a04a4623410b84361b0c0854bad825a328a5cdc05f00ba2e945d68127173534467b18f61095a017c68882c51eca3da44128f1b109d3466092806100be017400f80171766316c0948ccb18560af407a4d11813a018c030855d0ba6343c66b8cd30ac23362687cd191a1e158c6884d198aca15bc68c4f63897a3d8a7b4c06300c218947124f6780c633c26cecd9d0cc93d8e7b084830f961f547b18f650f8619ec7b482e71ecd3da604d81d506253d9e30d8d9d9b3a1eca7b2c6291e313d8e3218f2c9ec3188c7964f5f802e00842da820a9eaf3d5c6b147c58f820b6c3e247c79e7e1f1a6b2c4691aca10ea64fc06300be017462f8bb9025a327a7aec06100be097c1504f5b80c601847acc5370b113d5e3a187609eab018402f82fd05353d4e20b8f511aca358a7a8c0d51d79001e34d8719000e0d82340c68104293d3e0da847302a204727a6c24f04291e9e20387a70e613d2e2e6853f0b053d2619183ae9e8f18bc3364175898605d26f6c1ad04a237b2198c3310c05))) (q (ReplayFast.packedGroup 6 0x7c0775101813607527beccef10ce017c7be87cb091e318a7beccef10ce115c02f8f7d1f5a318a7bec05f00ba3df40b2469180c2017c62982c300be018467788670c261f2c2478c530d220ae4408469199de219c34882af10411a0e341806a8d23095c348828c99df018c030805f003e005c68891012206212c6778c5708b2316425e84b50f9620f488282c1102203d406a8c0ca20b33bc030805f2202314a677cf7119de2082880d1011ee22082880d10119df344403191031096119422d80ff0f960b2425e8ceea20712b41475101858a018c02f8c6718be159431288629dc73b8c31d50ff88ca397274fce9f0f3143f6031806100be18cc83485ff054943ee3198f5ca1f30cd4200838ea0fb115c7d68845090a219a3afc6170ebd001e1f1800685e706941794f458cee41f2757c4db1d5d3aae26e8eaa9d8702e47a24e7389c239ca07dc05701f539460d28e509b53015c6d443d98cfa3b0a1ebc3d90cb20f5a72ec12d000e353c3bd80110006397287bc4b10a4943d67238db105fe3712879c55520c23c9a878c26504f543be17f80a0a0f709ac13486331eb614dc8598f2720f63e92876cc33177604a463147ab8f563cba30dc4eb0c3543ae7d28d68a1d30434150434f8a760d3c2aa50e7853608942ab90e58bfe17dc14f50e38da21a5a2bec57d0c0541a6319858895eb013c07a4ad1a0d22b4457a50cb885a0cca7dfc2671af93c0631a8f009ecb3efc8654cdd996e2ffc1208cdc8d871b0c5d48f65172d408e811823ea1c306d408e4e1f8072387a86fc26104f5307e0da80c102352e8e191802a97332e8c60f8b99025a304a624c10700121c7a5d5c0b1020d2e8e5d58ba3026631225d5c12702522eaa86ec2a1053a06e408e50918c0e3cd43038d692121433e332861b219d3cd612f8f349b23364414d50db8c663e943014eb79d6e110286cc32121a9435e15080c50c0535a631a8d68a1ab098c132802a9f4b09a4135802a9a4f183c6934ef38c1e3e92568c4ef15a1217e434885f09d2215257fc635085e09ac30146678cce3bcc57f84eb162135f631a8d7ca1a73ca431a90d18c020a72867c61714dd426e84d88f309ee239a866c8fd09d223c205ec0bd017e180a358c1df0d61432e3088ae6a19315ac2f649d193a2121c24a88e495d3005c011805d00c60d6c1c84aa1891e237a4e8c8d7091e2a82450cac9122e1224574489f913e121c24a88a0913f2744247889ea1770dac1c9476ba1761daa522c58f0b262912863c5f9089943164fc81f7148d430e2f78e709ac313dc6b050c1a10218ea567c419082e2b3a85fd0b504f142f6054806a9ac3107c6b050bb883e17b285cc2f91c8d42164fe81f714911d2630c87490cc140a615e83128e5f1c843974dcd8c3213dc20f8dcd0cc1381e2088e06a00718c43018fb58a823ed22a1c5432109131e27b84c69fef0d3422947498e9211a2263c7990f2e1d4c6919003098d3c863078ff68f63372481487b094973c843cb49c19382292a737c48b1cdd42de2518e8ea16b07f4101802aa16718cc110854106da1622858cd31215f07c454e50ad86e60e2a855c6f1080d42a60398390a14f1c2435050a59dc61902741c6151d05428e24a848711cd289e04c870d09f9276e4ed82e1144d428617089f6a13f12b4325509d89d613bc56749db89d6276a84dc4eb09de239284cc2c11e391d1e07f8621083e13a46eb874708d1425e20680a09ddb018c701473b8e763bb284ac231071d424e19583749a4f349c31f4e6f8c2639ba848c42d0401423e33b8670a11b031408f478f8f1e143a7abcf570a1d19b6315866ca11708142ac4f01885a180a735c4eb0c1e124473587550f623c046bd816b05ce3f1a39dc7550e763e9a844c4ef200d1e3e3b3878ea0db41b47729016a10f18ac73847518c621d42842c21f0b113a361588e8c8ea30dcc2c444cb8ea2132a6accd590c7d3c0620c8f00a107081c2ad50818c1e18543088a709d13375c2748e888ea305ac7ea44c98a1e1d442644a35944e28d42748a30944f13bc2758a26a0ff08bc189426d85ae09b4137802a9fab3f54738507d85f20c4a83dc2070ab141e63168e70a0ef17e4738c6771ce141d630085f906060a7a839c4b51d693cb62118f2c9abf183c2dc85911abd41c617a8267054a3f4c158811ca0df3b9c6e7506d8b7216442eb50138b6a404a1dec40300fe0ef27dbc02b04da3eda7f6c4ef1afd3b1630b85b909de3b123a3c7470ea93f6e7f686771fb52b2e2758acaa0d718cc2a18602a0d313dc2758adaa09341244db506785ca253279bc2671e6d419637083dc95ab13dc56a4dd19ba218fa831c2e11245418629e81ff0aad417e3188602a0bb1374212805120b701342295003a00635ea788cf110ee5416620c841715a124b6171892c98db0ce4636505785c224a2741c2570f263a0a81cc3391d41277e110903893830b8450048ab9382277c07f88aaa0ab034c45f50538bde17c42c1505188ca2f92827c9ad05ca24f27edc2f91fb540ce8198772a09b12f475a504b89de1982824c2e5128d411e17289449b8f14bc3088dc68c3f095c30f85eca08310ac82050458c660a82821c0ff0e821b3409e50418c620dcc23b42b78c520adc323432f865e0cc281fc2e1124924b6170892ca07b0ff4050503b84ce0bd416b50398c663f4a024c0490111) (q (ReplayFast.packedGroup 6 0x40c06780fb101a122c031805f103213bc21d8c7710961f0407f8f67055e2012425c06100c6334c02f8c771e4233c414282b1100910ee06780fb101a206427781030916018402f884b19aa316c66b880d08c62064277848b0c7210ec3e080ff100a3bcc3198561102510ee406881909de12dc21d880a9097018c03086611026161c2db8ef28cc315bc69246439e420a145258f8a82bb017c1428c64820703ec0678103102e2034688862309de2062081c86701f6212c32186610c5e20a442f812510a641f4422860d019e018c030805f10ae334462b810302ba330a42fc85320fa211402f801f002e1f4c07a84bf01fe03546094857882e018c161885f1d7a1cdc3a1846b050a215c66f415d80c601740308bb102b205746138c9901ae036403348679096190c07d885310ce1984315907d08ca305c25f82c3108a017c00f80170fee03dc06b8c0e982f21dc030805f18b2159463f48679096190c330862f105218ac43b80fb10a6211420b907d0c1a033c03088670e8a11a42338c1719aa0a142b78d090cd2345a60bc0fb1096190c429907d019e19843178829108a105c306862b10ee219c3a284670ec63d4c3e982570a2206f460d8737182e432433b860d00c230ac0ac85ed0626159c3348cd8982f06f43e9805f00ba305a60dc1bd1ea61f4c02f805d1d7a305e0668c0a976736bc5d94c0b8586057a434c33508020e32330c0cf1096190c44080fb10662114429907d00c6018402f8c0b19aa31f468688690c1a199433082850ade20a431988769817033c4258643110203ec4198853108a105c83e843b097d2e9e433876290d31ebc433c7391d7a217e06b87f68877018c02e885f0f5e1ecc39c8767087643e4287485f8c1a018c030805f0cca198417385b70b0e3fc431b464381f6033c04d801f002e34443118eb50c8612f407a886503aa03f2424c0cf10be13bc275884890cb1f5427787c8909741cc07d885310960abc16188290fa603fc431c7d3019e026c02f801f002e1fdc07781d5037e0344605486180c6018402f8c7118aa15bc635485785f23e1a425c0fb10a6033c04e806300be21ec4258881106633c4632845d19fe12dc3e980ff105218cc43b85d30b723412425c0fb10a617bc2fc805f0c5e19dc414884b0dfa139425b87d30cb603fc7af85b51ede313a425c62f105218ac43b887b019e0274031806100be20e4209840319da331c63082850ade33843348cfc907b10041c94833910213bc4294821903a13bc41540fb81f60a3e251828e81f703ec1474811892237423e3c2c302cd03ee3138f7f090618b431886350c1a10544028819102618fc3cc87a1095e1ce43658767003e005c07a87c1019e202c3db809b00c207543e387dd087a3fe46bf81bf083613c428b813d0282306c01980ab0422083c07d47eb85c61f823ebc2e30fe1105617087d6819f1fac20a85fb082a1804067884b00c6017c240441599de219c432841510c61644308863d0f321db46c38a9d10c207c47f14415819e212c7c68f9086bf3b9431e42818c660aa47ae40cf86be218c067882100c6018483482af0829033e067883305020a14408483380c20d7c43180630b96161a140c06106be218c03185870b6e033c677886710d2349c22d845d05023d9a408c0cf05021f2e03180610f73330c2a8c46519950d7e67788670c26115c2ae835f0c7a1e6439c87b910c2154429c85b10aaa0cd41aa8d5510791ee667788670c260d7c030805d0a5e34c40f8828104691a4610282bf04690d7e677835f10cd154602e802309063eb41aa8e0c882b018402f85ff0bee0a82174c25f15390a0606782c3055e1f2c07f8820819f018403180cf10c6161c2db8cef1efa0a0424188670c2618fc3cb8d230d22026c02f805d002e3894174862b18be2e744348d271ef613e41268681014602a404381d517e1033e6778867019e0d7e2c8886485d30ae43f542818586033c3488f7d090633bc43386130c7e1e5c3a184b7107a3f0c2b2886300c2018c2c385b7082e11a41f7805f00ba005c5ce82810c5621a4693824d0d02021c0518bec850333bc4338f5b10c2164c43240cf9efa120c3488cef10ce184c02f863b0f2e1d0c14084b7107a105c7e180cf1f3e319a067cba7096e20f46778867090618ec3cb87b900be014c63382bf02ba05640f08811189a305c74180a9005e033c18f8682850333bc4338691220e0ba443191050ade35841af828104b634a44198e7110d10d7e1748863220a0d7c348856b220e083c6778f7d08ae12fc3e588670906184c31d87a10d961e6437b876d00be1e4c20a8421083e215c26e8ba71dfa1544054813d019a114c1c18c7a8aa31ee402f80531c3a1a0c017803304ea15444088861040a314277ec7b900c601740298401027e387434180330aa221841aa838e9c3b00c477e8e1c974f017c02e8ba6827f02ac056813e9ac30ba443191050d2215bc2b5910704fe33bc4338f7d0906184c31d879908ae017c31b8c83990619a46378c810502117c3c942e9a20e33bc7be8457097e1f2c43384830c2618ec3cb874300c601842c385b71c4a17e42fd862b10d235841748d2910ae20cc17384dd09a2168c16a4e2580c2018c712510780be20841578c66a20b018c02f8c78a2030b0c62f4f7d9efa0b0c7be82b919de219c3e5848f00ba017c8808b99002e) (ReplayFast.packedGroup 6 0x1740b281610f92125c876416180be01740b2848b21da219467f4015850e033c031806100be0a0c00a860f02c235d43cb8d231f1213bc6e48bc51a1a335463e8c3d08be09342318661016206a4094810503c2386a0b0c015019e122c7c44015819e0a0c143805f00ba005416484ef091a12146888bc50fa6211440b81611d4e06f442e82f105ce3db428987630ea6375c0b5831f08a21fdc300816d05ae20d218fc5130ec61c9c19a835110720efc17082e30f010bc6031805d1b921ecc3b3883d1a890b2600a80cf050e214c68888491d4e20ec24982c91f550056141828700be017400a880d10a634444248ea710760b243e480d518262e6403087c901aa0c241598c3b1f3a30a200ac0cf00c6018402f805d00a613bc30c8d11178a343466a8c7d187a1eec0178463025202c43e98161037a0bc44228ea710ba14443b187610ea6348c0f08d1b1bae372418d80151b1d0bc6231861909de14443b187610e72348c0f08d551b920c5c00a8dd885070a1c02f805d10320bc40b081bd05060b24440428390aa033c031805d09163e2c3cc87a10e721d9c28888491d4e0a0c42342f190aa033c02f805d0faa12345cc81bd058a22047c587990f421ce43b38f51108e3a9c4248510850f0a1c18f8818850f007c00b80f7050e3e220aec15d19950a1e143884905e21084688858a88430bc41718619019e122c0308cd500be31f40318d0d08c6190c178809b003e005c077817d024a324c0d180b51b461afc36882db02dd0bc630c8d11019e018440b880f0916107c66a8643100a1f74407809b003e05f4649816d2076201a143c0cf00c6018402f801f002e109426e84d3084234447c4861905e2205c2458d0d19aa31f42318643100a0a1c07742f19a220224067858b0c32018c030805f0916343466a8c7d08c6190c1718061084a1374269809b00be007c0bd87e104ce0bc41524421819e13bc7c442839aaa21a428b41038162108423440fb98ca2eb45de40b7872e169a044c283019e040c07d808909161fa2044c089050602dc18f445f80c2017c66a828518f902de081845f016e3bcc2db8061020618e404480fb0c6e018c2c3445f816e040c030805f204e0bc61738f20850f026c00f828705ea05ea143c06100be3fc2044c28301120b6c17187e28113026c00f8fd502fa3f5405b8283019e040c07d860d0a6a137426f84cf1f5a18fc3cc87a10e721d9c2878fe90fd2005c0448ebd1aaa035c3f283b90766300a05bc283019e040c07d828705e21fa405b862b0fad02de306862f091618fc3cc846108ca15c405b857308be17ac16d882c8bd717e404d801f09ba05ec269445f85b6117a2b9c09b003e3f540be853509ba3fa229ac5f901b33f6c26840b78e72122c75e80b701ae1f843da80d8841f0b6c40d40d981b2183412b812500c6017402982c30f962ee4107806d0f261a5429a867e816f02dc058843c8ae318bc3f487eb01fe157e17187bc88bf20bc274883085e303ec17880cf09de0a0c18fc2e30ff10a1e14180cf020603ec143831f09de117c23582c310c911ae2458f8b0f421b2c23580d10ff113b616d883688d704f40df87f888bf0c7c08180cf09163e2c3cc873901f60a1c277828300be007c00b8c63087612dc43287f901de0344607443b819e211c75e80d70ff10c7e07d82f18fd20a0a143c283019e040c07d85f9050e0bc424184971f5a141c37e87c9013a017c161841318c10bc6317881d04ae18ac42786770cba1834031805f0c7e1e8c3cf879705ce1dd437c8671051a16dc10882f10ae60c7c2af8c7885e306b42f3831f07de0c741b087190e060b6c178431f8c1a15c42c88850850f18bc3158283019e040c306848b09d213b421d882510b2095c7c587a30f2e1be4146831f082e0a1c420431f849a1d0c23581e10bda0c7c3d4443b819e040c24582830c1a10ec31f87970df21d0c235845f04ae0a342b9c56b1d05117e31787ea8877033c2748103091618e407d806300be179c2f5845f18ea10ec1439101097d10ee067848b0c5e183440f8f8b0f461e7c1738775211e16dc2b8859110b50a1e2fc809b003e137426884d31fb605ea141c0cf01f617e404e806300be203442584e9101e0a0c20b846108be202c26e84d1102a0e9c4048413080631ca141c0fb101a033c425843b020619dc245860d0c7e1e643cf87970eea1be414188570c5e201431588130c1a0a3414385e905ce19c42db85730b22205242bc7430c1a122c235862f100a18ac409805f0ade15ac2b28c8285071834245862b102618bc402863f0f2e018c23280ff0f82217c14182c310ae19a42f6856919e9217e07f87c105861f2a425c43b0c5e201408180cf01f62034245860d00c6018402f884b10be334462b80ff0f823e2c25b879710161d0c20b846690bf033c07d81030876212c3178805101a122c306863f0f2e1be442f85eb08c60a3242fc60d0206033c07d880d091610ec31788050c7e1e843b387970e861e6439c805f00ba358c3e0885f10163af428880cd037a302a42fc0fb101a183408180cf091610ec31788050c7e1e5c3a18d630f82212c03084b719a9212e31788050c56204c406848b0c1a017c425856f0ad6159431d87990f2e320c23182830bd9212e317884b1009215e03180ff050a1f041618cde9097018c02f8c771ece03fc16187c08877)))) (q (q (ReplayFast.packedGroup 6 0x138487b47b188ba12623d4c0fd0f791e8e03c807717dd1dd649982e1129504160ce876f1bfa04123b7c12717ad1d8638886a88e8b0304870470380822a5a37ccb071576124458e46f387f60ca41ba46b7988a0d8c006c00d00261e92287c3f307ce143a0aec5b102b917261f985c88ce7136c26946618172047a322c1b90241190e39c8f048c4b074c87a85228bdb04540b345eb8c2238122dfc2e31355162e1f084088ae7108c251847680a3014410545578c4e427a160c2c1040a09e42fd85ff0c8e19442ab457189161ec22b5d0d50056038413d456781a6110229ac0eb096e114228ac6010bf611ea289c5b90acd13e62eb876f0a9908de11b84f90a260ae4276451392560b844a18d4d05ba257227cc659019e07c428a898b09f2263431289910c1e263c7758593066a16cc495896905c20ce44a1896f0572080c0fe8d1f011e11345ff848307723f2a27cc98f099b16e42b5428989f2026211bc5130f3e1a3411b8625131a0a244c5898f0b1a16e42ec4289858a3c642fd8d8709d908de11b85351315095610282e8846f2644289879f0d1a263c11b900a848b0eb426842379322183c2b8898f12560b844a182550572144c3cb86f91a461e7c34687990ea61bcc3b687ed0b6e16fc2e085b9131a14fc73085a9046e15cc4ae90df1a9a08f402681f10a9e179c29984cd0cca162c17a895505120a2c0d587a50bbe029c122458b8572339a266c397019e0b9c32f8fc702d602ec266802b075a260a2b9c2dd125509562f48255216115c64c885351316164c4c745359002145610284ed89da24aa289c92b0a26263c28a89911b9e14d42c9898d1f06262a28ac625058a3c644c685fb0bee2a742ab8943131607dc2c68cb68a27263c28a898d03e224ac2dc8513131615ae2c685679fc61db43c385d88a6b16446e74515819e18944c88dcf1aea120c4c7859313163cac1aa834b03fe081c4b7802b092a121c447897b021e0dcc318842f08f9144e10284ed85c2250a267cff51b763f8a235c2a71af111a62438e9f1ae911862618c8688bf15bc2b18cf288771db439c855304e610fa212c3f708ed108601780b3030a02a40b890e300d10c7e1d98fb285e306ac22d8baa85930fbc71542b387d20c6c1b042a5876e390a146c02f0d6d0a1e0d18106841f0c5c0b0c439067d057629c85a8827f13747dc4103861619ba029c0150cee0224029866f1f0a2032029c01502061914067816100a60054044813f01fe05720f0ccc9050a338a0b0c48b091a1f4a09fc01500be040c631867701120c1c337410380a6188400a8089019e040c0b080ff03c212d4405813f0df61ce479f8ebc83c3058407f8673011219bc17380cf0c42095c14586fb0e723d4425a8fe88207040c00a81618112057673887c48207014c3108015011203fc08188171a421e5c37c813f8cee19bc73882e7100e096c1454103802a022408182db1ce220d2081c05304ae005433b80ff090602243d182e70cdd014e00a80891ce23cc41078804802b033c00a848302c23e247c587a10ece04fc40c84ef00a61f046bf87dc80a7120c7c587971a4637242778ef304a21edc3d087670e861e6439c861300c201740298125096e202c20b8ebd1aaa2044287846908ce040c0ce80ad07c61abc6d486990c862eca09fc01502c23e24044815d027e0a1c24180cf1f161e5c691828d09de401c0f08826851b0abc41542878906033c15788211056209477982838b6e070a0f0c4831f161e5c691861300c6018402f84ef1b923bcc17385b7054a09546878282827f022400a81611f12057412b81e1058604fa141c06300c2017c6698c5b0ace118c2f6413f802a120c0b080cf1f1213bc77985b71f161e5c691806300be017409f81c30f9e401c3e841c380c601842c3413f9f161e5c6918dc905d613bc77987a10ece1b2c37c861301fe0a345d28c770cc20fc4340813f038614520f0c089002a05847c4815d03c20b0c3ea41e18506033a0aec483019e3e2c3cb8d230f321ce40f0815d087612dc3ea828381fe11aa0f0c483019e026c030801f03c220ac83884ec83c33e2c3cb8d2300c6018402f84ef1b923bcc6788ccb05ce16dc330829b0b0e20920aec06109de05746e4416182c2214c0448f1902c20b144294161819e058440b881909de34420b0c28302c2005404480cf00c6018402f81e10c42095c07f82871a2213bc25a8847082e03547a88c11181a1cdc2f6852d0ad6162443c428782c2078407f812510c5078614181610112033c159883310520b24030805f03c20c2414382a48593017c5cd82c9184204b460a42c9825204cc62542b3819e344441080cf1a2213bc15982f08507007c00b8161024a03ba0f0c05f03c23c6c41441e1902e018402f82c882c3005404480cf00c2017c0b081e102b20c7c6888817050620a4164c2a1050f099c7c3428382b20334241828711020a0c75c82c9050a1f2a18fc161002a033c25e883285e3018402f82a104ce13b20f0c16105860782164c4170c32018c030805f00ba11a43a48ba518b631dc3a283f10ade02a439c8e5f1aa907860b080150906033c02f805d02be06f40f08833102e0a0c143c4b710890a0e5d3851083c312f400a41618592033a00ac089019e017c02e8287002a05940b081e105060b263e988651a210a0e24690ec83c3192c429416180be) (q (ReplayFast.packedGroup 6 0x2f8411d82110b8e2f4c0cc8c61035e06cc5c98bcd1bee2f6211dc0ab19c10846670823b0b8e2f4c126821117b234246868cd6847708ec5f18cd9050e0004374423b84322f742e38bd303320de45f38bdb184e00cc5f48de300f301e403d86ed17a908662e38bd304322f2c0dc8bd9049a00145f081b1179e02b411d8b9307c61a042b78be9000a2f8410c8bcb03622f3c05683e3036a2f3403b81990b8e2f4c02c81b917b2093438f872d17ca142c11d8b93080e0ec404c870d013e15742e9865d09fe13042618bdf1bc63d240198bda847700145f083e304322f2c0da8bcd00ee06642e38bd300b206c45e780ad03722f6412680990e1a1abc6dc8be5013e08ec5f184591dee0d9476d865d0aba174c5f44219a0a2086211dc38717ce38445ed4219800a2f8410c8bcf07c602b472e8ce0843300145f083e30b8e2f4c63081af03662e4c5e68be517b202ac232878c800b33845f385c717a61adc0548bcf036206bc0d98bcb179a2f64142821919de393c6a780050d3601b210cc5c717a608ec35b80a9179e06c45e58be503662f6410c871717b90866142856508ca08640098db68d6f08ec2e38bd3033233f45ee85650d6e09345ec8d0919e234366cd806e9a1306cc0dc8bcf025a2f2a143c5c717a60a1c5f24cfd99fa2f7c03d85c717a62f9411d837d17c63364143c06f0d2a1a6435e8ef917b206e40db8bcb179a116c768828699fb171c5e9823b03320df41bb8bdb0066309c5f486e9048e168c5ea46e999b2171c5e980590332369403b8bcd036a06dc3744c27849e309a11dcc5117d2024c5f283ef17ba08ec34a806f0e2f0df466c46e98dd22f6211dcda10b8e2f4c11d855d0e2e2f545f283eb0ddb168c5ef423b8d7a1bb467e8bd904762f9267ec1b3037206dc5e78bcb1da22f943bd83eb08ae1bcc5ef423b8126025c2e38bd303320fac5ef837d0dd206d45e685a317aa077c11d4cf1833206e40db8bcb1da23e645f24cef836206bc5e58da31799335e0d981b9036e2f3c66b8bca99db3364670cc611725337e386871899b32f8c76f813903622f3a66bcd3d1799171e1148bd689e7093c1ef83f707f6171c5f28be117be02ac62784f3081533562b0897b06c9334e0558de299a30ffc1ba4c9d8372048a1cdc5651cc90c7e1f08319073508b61168bd684370e045ee410b86320c7a007c38117c5002e0d48057050a002c3578dbf1b86003c10d400b8012002c0854c9997ae0c1c5ec4c83824a04b408d8bca98931cc439686c1189131ee02e80a098f30f945f24c779bbe3b3a63ac03118d531ce1f78be498e30c3c5eb4c6b815601aa630c23317ad316e2b2821485270a4c5eb47a580b21ad43d2872500260e7262cc0c11de9315e0098f4c98a30fcc5f24c278ac631446134c55834e2f92628c00100163662627c07b07c21aaa374cbcb1dbe1ba20a6cc4f179e05340608bcd034a0c245ec4c4f83362f341618c1e956b09e46bc804d01e1199e331860f0ccd11c624a8497156911b6238846d0c052ea66508ba90262311a4ecca0113da12444ec4c4d9826238a28ac5151d35312e23a8602987b18d423d4bb7993a2eda11dc2cf047530ee18b8ecc9857067422e81089853013c07b458b8766162a613c24f0d5530860d18d4f0da61b6c0838e4b02e12e060558e4096cf2d9c2b1856517012d9e5b6856116cd1bc63788408983705dc7e34c1780220d8260ac89312e603544a34c13a00a41544a640c7818e05ea608c417090e10f2606c3551e59302e2588fc0980700b470087c88b0717ec2ff858297df38bc2d54bc58bfe15625dcc5fb1f9d135e26d84d69767061c0e347838f0637fc0ba4bb1885613625d6c5b50aa92e9e071810f094a05925d2ce2d15b12e6e015817904d92dee2f885ef06e640d2562c58f122129165228a3d0b2228fa4d5c0b10356041a10bc1d7042d1cae3b68552877f0efc395855293231c4c3a549839c020aca2f5c2730bd5211e42388631305263e1578b769307195c3278f40846f08dc4c9497b9c0201b24b7c3e312d334e4159495d879a37d24a5c37716f5223e05382b3076a3462433c0ab1b5d11f632b864f039e1492212c86308fa17bc2f984250141218e2f785f3036211ea423c6570c9e149241ec607108e125441e890910bf1644485485d956e125c46e485b917a07dc486485989221254480485792ee03544a5483d908e164c2c7883c90972afc564858d158920f624a8910906720f4419847d0141211e3038609108e16442c98aba908f181c3048845957a163c561483d8bde17cc089847a907712444ba447d8bde17cc02f806308f920de4cf858d134120d624a88e8906717bc2f9836f08ed083e01d820e9063426c8668906905f3334633828519cd20b60d781d4904f06bc7ea4821817a00aa40fc5cb0c56406a40dcea11fdd206631585cb0cd5205e2e58f46902b43ac01548138c56172c2c241c98a160722408c5931329203e2118635022a11f2406c4eb1ef5202630984e91ab5201e26d817c900b3c2c27084a10ff3013c22647ed8b6a156a3f5c0bb017e134a3f4c4cf12351f96572891309122b121d1c3a306651f8e2fc90d08433159412682188faf0fc47ee47cb80660c641db8f730f93028c035466f8cee43bc33747c589ca11521afc35f0bbd1eee7b48139025a318a3dbc0b5020d07b60f6823e8f6b) (ReplayFast.packedGroup 6 0x23f445a88f7114607dc3af40978eaa1d5c3cd87290c76025c54a8591077624020f5c8e511ce23b446484030991060e0bf8f7105360184116818304ce3b2474d81eb097e114c1ab8ba2850f05fc7b8829b00c208b4872809f035e11ac189864f0ca60a1c0c082671d923a6c0f584bf1fc20d5c2294287804e09ac6b483af1d4612fa0bfc67d053219f40be817f04d63b2414f83130bde146c2ce8e4c83df145414381ef060e0a4c0be43078cfa0a660d7831283df08b414384510a2a3dc413f8f3110620c1c14c8199035e07bc11dc23b120a238424288ee83df2f1c63e8d0b187e32ac05880a903dd0c1e1fa83fb07150a666f9829a8527009c135829f0c663832143c5151a6a0a1c14f86330de60e4a143c26704d60602123d0ed048e303c09b8b9c848f04c40958b96847708ec85188d88477124446a422d8bf2180414f421b905a0c4a10cc58d0a5e13e210bc7bb175108462528e8e83bf0d443e241c1883e131a0d4c487205d06260d7902302e2437a0bac5ff0bee0a720b8c0bb02f90416620818717d9025e4888917206e242a03cc5d307fa16b202cc0a921fd003e2858500801b00cc635400b829e0472000c00117cd00260eb803118d607e436f869c8003016400480010ac615945f48eed17b90026004805f00c22f2c5e9800b001a0414412400d801231845c9806117a601e413f800d17a208bc5eb400d842e00c43d6400b97ae00241838c61172601845e9805f00f22f2c006800117b243f40d48f811906003a004c05900162fa400080a1049e31845c9800107be025c3408bdd0efe0fec5f08be517be17546278009034e06b40ef8bcd17b22f541698eef03ae2f4204bcc61012d002e6308b93000237145f080a104760f7c1ff83fd17ba2f7c5f28db300f61c6c6dc871d1b261a7c733803117a208945e98c61172600340008ef9073601bc5ec827f1906002a0a6c3fd18f502661f18e0e812f2e4c03cc0a9001f31c45e7400d81322f746398be500b202645ee807917d215bc0078bcb029a02645ee807917d215bc0078bcb0356119404b800c80f3003c5e581ab01322f742328097015e070403c8dbf02e20a145e7830b17b105c60e0800f179606ac04c8bdd08ca025c0578dab025a1dbc1198b92801b31140068366829b041404c8bdd001e2f2c057801f000208ec0508be107ea2f947318bde813301640078bcb013204161428c988133003c5e58057012e02bc0c483df07f60fdc1ff8be517be2f845f481ab00f608ec35a8dbf0e6a116c5f1837917b62f9c2ea858a80b3171c5e9400f803e0004050800f01322f646308b930152002a007c09917b2003c5eb82910299003e1ef810517a601640608bcd00ee025c35986af0d6a364c6dc872502e22fa400783fb17ba15bc62b83df06c5003e0608bcd020a2f4c04c8bd917be0f7c03b809700b21ad439286af0d32003c2618be4801f0f7c1ce831b06322f745ed837b06f22e4c007806e82e30f7c1ff83fd17ba2f945ef84c30f2102660b881c101822f340d2810517a601dc06280c3012e2ce404c855d0aea2f740ba8bd50b462f945ef83ef09861e920bac09703be1b8a04cc171038203045e68077012e06940828bd300b2009c06180c504221ad439280990da602bc59c8be504322f7c2618175059e2f542d08603073a0c6c5ee847519a108665e680590b461ac45ea421196722f941f783eb17ba2f7c668859f189502660b881c101822f340d2810517a6016403b8097003e000404c83df0141070600f8001047602841fc8be082e303045e681a5020a2f4c04b80af003e00045f48211047602845f083f707ea2f745f28bdf0ade197c261821908b22f8c0b8877d0b9105c611d8be117ca0fd45ef84c301261b4c386817109fe14140e08fdf179d08661f68cdf0a0508465f480c1179a01dc04b81a5020a2f4c02c8c510d661d745f282110ac62f9a108c65f012e1722082c293018a030c0128b39044604145ee85790b02180a082cb39018a030c0128223020a2fa42ae80c1179a025c0c4821918aa084210cc3f104762f841fa8bdf17ca0c6c26183630e2a0856390839c84232ce4082822d17262fa41f8855d00ee1a1a0c4c01f0002028204bc5c7012d04162bb857c812f000404b801f0141025e00f8bd303122f841238bd5049a2f641278be9012202bc0008b3917ca084404b8305061609fc1358bcf060e168428590d7053204145e54097849e2fa41fe8bdf07fe2f7418d8be5048e2f541268bd9012e02bc16582d3179a130c0ba86d50e4a0e72108c24f0b9e2fa20c4c24f17d200046e240958cd617dc2d3400f97c604e4005cbd706122f3a004c563049e085437587350e0e13ca002c0a9027201a2000c00517c231e40028be104760a1c5e78001172600245ec81b9036e2f2c5e68ed117ca002c0078be30312374a007c0011726086410d400b84322f74097800e801300145f0823b042200045c98009050e2f3c10c8bdd0b8e2f4c02c8199049a026436d8be50a16072c1c08cec801300145f0823b04322f742e38bd300ee02545e681b5036e2f2c5ec8be50016116c0074001850e2f3c0028be10476171c5e986ab00ee00040048bcd036a06dc5e58bd9025a37846ec46ab850e2f3c0028be1047608442e38bd303321aac5f2824d17b206e40db8d0917962f34768806f0d3606246104287800a))) (q (ReplayFast.packedGroup 6 0x17c7e880148ceb1644031805d1e7621a41af466d8cea19b25d4c4b701d627125d2c1a1038d2e8e25184b100a52e4e02f805d176d2ce625e84ad0972014a595c5930cc718543314b2985ce018402f882e96330d5440d4b058bfa39da4dac92d208e26d2581c93105c626e2579c4b70a692bc63098615103914d607582bb0a6a271602e805f02c914d6759860105762bc429a41ed83da16b24afc9c505ca257a29ac71b0ad60d2429a4af184c63aca51ac0d3182128ce4d98491135901666818cf307de33cc6528cfb18ce01645df4a29946a28a45194aeb8c9e195c2904adb8cfa149256bd01b06092b566518bfd030e322a566c3f106c9235630988d4902b12c427084548dff347c229423b9e0220520c1c18304751b4621c857c85e7038c22841a5834a0bcc16786ff0da205ca1a1c43900760d0a29acd1f0a692ab63018433886610c40154aa185c628fa0bcc4871541032e0bc843301952a8e03b8ddc9477075c62d42d188b6068a063c1b705a2031a3ebc0a30fad28a651d84f71451298656a8b0c9497182471a4a2385f20b52410c05d0082208250dc6590b550116022835a940317e42fb84d30cb216a24edc9f313fa280426789f8917715141d685ae912b0eac4ed40d78532225406b88ba93870b8c493496585be0b944e145a18b42259416e8932941f2ca4595858d164927964fc89fd0b1a27ca4edc4db09a9260622e82b292f700bc054813300d125b6715803312f522e645c8df90565256e19c903307d90f6e2fd85ff0b090f561ed8deb07a9241e21480ee8c2f185c275866491fb100c2ef48f986a6206a47bc4911e0d23d62e58e6091af264c2488978916b304c626897901a22892149c29311ae035c45a48bd88463ac242bc8bd10ae034c0688a22917b238444b80d7117923ce2ff826b206109261268249197923c650782db05c6258a472c0c31939119e20f84f708cd236616d895a91ab18543078a6081d32b4458240e381c603a4015476f83361dba23ac20508e910860cd8420919704bc61548b987d23dda18fc3b3063d1c6e25b871a91470f8c715400b8362002a381c4e51fed05160a28702902714fc409447d895611f23e4c02d0f91203e252880e85e304ac17842c988b20b2242ec4a31d311eb631c87ac8b9319d42e4485989ba39f240dc5b11c751e8e03a87a2900b108c40247ed836a36323e2c05b1ca11eee6bd90ce896709ac86b43d989660f623dbc0191be11ece3058f348f5b183c7b247a589c6381a3c8c26920d51e3670185a68efb01346b9476f814a2eca0d1c1a30f6d1d861f583b30a160e64397879c8ebf17e47e4475d835a197c78443678cf60d9a374c52f0b1e121c37447578672124440d4755892e355c6bf47499ffa1902396c62d1e051ca62758d9c8dd31ba46aa4725872a385c1c9471b81d20d5c228471789723ad2383c34908991bb6525863a8cc73b9c31e45db8cc635742ed46eb89c239d2374d0190a991b8e0698fd718211b7e6538c69025a2f02064cd910235025605085cf01921964329809481931354268907701911b562e7901a8d6f2ab424a88f08d6b174c2d342198b720862359c4e508991ac664b8c53025a2eba1b3c2bd04f217ec32442fd85fa0d9a355c25f21211a1e1f184088d0300e419f8761010518661f18e5c884304cc21045d78cf640a22e4c62b0ba219aa2e3c3530fd9046661e8f2902323ba22d0c2e505be272a2cfc06321b1006e00d802501e1162e60a858b01a6035c45c458b91ba034450f4581857609e22bec3ef0a1211641b089910931024e38a869706c2024c03445798a9601b47b18342851b02cc146457787d63b622bacc6b07c6359228ac0bf203d05fe05d817e8a072b4458c45018b663de227fc5931a5113e630c904b0e923b1c3d981271ed513ce20185d689931db437b8f330a9d131e25790a8892743cc8308e7f1e4e420a23acbc51b0d0fb619c854c87bb0ba4026846a87770dcc11085868087013402181648557097c1558d7c87370dcc7ac436784be0ba41538dca860f009c00e80ee85330a6406980d512910a664ba80d114410a4e143896d01a2286a143c0d301aa25020c1cfaf0306125424b8aa2845b018481e41eb90b221720c1cfaf15b63ebc2498aaa82ff06bc0be409783d6025c0bf8183048d05fe0f5809702fe060c361828703a9086e2748aea841b2b342778af083d7060c05d80971ee205ac14d817d0302027c0d78f3104ce085c07d8e9b053e0c4c24186330cfa089437984bf05d211241c78401082607ac11b8a3520ae13ac744898083d707ac0f7820d05ca2792106cad113b641b457841ef95e6427458141eb83d607bc57584e9162d07be27b84eb174907ae0f784f709d607ac56b41ef83de0b8c51a41ef85ca27b20f5d06d15a1025e04b80bb03d6025c05d816b072e0a6c106822d02fa060404f81af1e62099c1898e9b053e194432988310c66089487382e90f160a4c07780f3003a013c22683af09060f7420084c9120e239c48189010b7237320f5c67d053205f204bc097030708ac14d409783de05fc10d81ef050e05fc2418f7102d60e5c14d8061045a439432786530cee060c00c802704d635a486d829f097e20c43068453066a0d441aa81eb012e39e446588f911e623f447d88f70806357a04bc757012e1ca448289170776234a149c8f511f2) (q (ReplayFast.packedGroup 6 0x14fc28a905e8a271964226442d885a144a348c0bb01e1128625088bc8ceb1734050466f8b9a3d2c1fd8e608bc705b43a340218042178a331c5b31495191e0558e668c8b06c40904625898622e20f2c1e50c4a0ed41d98bf48c4b33a41dc8bf683cb2fe467b83b719d503660dc848080870be45e8872d0085025683b80d880870be41308f3114463f1c15d85811d963d1486f804303ca0734070817f00560eb404a45e385f20ae42f18f4518360752010c0210bc70be47e38a23057206247a24015802a1bfa2f0c0151fe515d600a8aac88670054219423b802a08ea179c01505e515ae00a877c81c70054071455f802a1e322a3c01511e5025600a80948a2b005428a4535802a3ed2289c0152005046600a81188a2300546d644b9802a31da249c015173511d600a8e7e882b005480043ed802a19ba1b3c01521dd0d3600a862485fb00546e242c7802a15aa160c01509250ab600a86aa854f0054719428f802a4352141c0151f490a0600a909684df005485a426d802a09b2123c0151f6d091600a8f26847300547784201802a0802050c0150141078600a8d2a8057005401541c3802a347a087c745053d040e14886448113164c04440fd8bce0fb2067c3390eae17842f18f110a99032e81c8fee813b1254044409b8c5e0bf2044d03920110206137810f0195018e00a8433048a00aa030c60300bf00542a3405d89b61492029c0e1006f005485f402389be37ea010ce710bf2136c06c401f869a1aca00bc0370482076404086a70471005600a8023002e007c25c8366803f005433d910300a6017c00a910300a6005c33d82790bf6191a00bc015058a005c00a867b1dfe07c40108b39003e426442a401f802a19ec77f8f25109e0b0442884cd1099005e00a8eb5002e12d400a4017802a005c59c8eb4802f017400f801700c2018c04480f101f9022600a8f1d10c9018e06780151a2213bc02e808900c642644324089802a0ab484c882a80c700540678d1109de115c07f9099002a3444792809d10f20b0443f85d310e60c2c2c68b2910c1018602e80150cf6007c00b84b90c9217ec5ea405f81122ce4324405d802a12f4326801480a7005415e82c700a5008675a8015802a1ef401182b90042005400f801700ba0a3c078405d8136017c02e824701fa129c0ea40238ff6105417287dc80430054011855f00c2005c00f8015004603bc0298f89091e008403187dd1fb212c43f340639a421e6439c82e3146a2e8c40540619efe008e00a806300c2017c15c802308d63a4c13d8bb902061f4c43d8853105221bc07e80ff10d20c2c5948c6e82070ae4011827d00c2018c13d8bb903e23a4c2358af10206070c1858ce71652208c70288248387005407e87a905ca1efa011c2b9013a018402f802304aa409c17482a721f60b9c0f885d303c2040c0e18d0683c321ec4378881099e21da0e1c02300c2017c81382b905d207c418582e721f60a9c12a801500ba040c0e18483178a085c3e887cd0a261f3a0e1c017010e00543ea805d03c2327c5ff81c3177d0786030805f00ba1ac20e1c24f0fad008e00a801f002e03c421a82b9010e018c02f805d00461f4c40187f710a620a407f8c5f173a2fb401687c900fe1a5c41c868906a231740a0c317067d008e00a801f002e03c415c8af10046120c0a087d1179e1f3433a85930f9e0a0c33141418906018402f805d091e085c40e885106162f3c4268593105d008e578863f0f3e1e8434686cb0ece008c3f082e50ffd008e00a87bd002a007c00b80f1019a0ae402f805d0046050403081bd061604f425881e0828312c410b4023802a007c00b80f1019a0ae4043809b00c2017c02e80cf03aa085c3588c9f089211d45c98317004606fc6238bf10282145c07f802d0ae9008e3fa87ef201616dc2b781c30fe1008602f805d048e0c3c5cc4015802a2f4c401401580be017400a80230042182c15d853502ce018c02e839307222ba41e48e528043008c030805d002e0084161820b0469008e00a8023003e005c16189c5176e03da011c06100ba1a4200ac015179a033c25782bb1752120c031806100ba08d41028023019a144414085870b6e1d943cc879f0e721a343b18ebd178d1d965788d848ec72144805884c8a2308140f881030a221e643e18f2f1e720a9c43c45118eda1ce441f8ebd10a221347f1884e8207081443687c110da2eca011c2bb00c2017411a820517522f3406784af0906026c031805f0046005c235815f04f62bc40de86010bf62ee472a87630206145c288840110920e3c26984df06b51d8e10281f10eca1d8c3cd886d10d6405c3e0486d8b1e164c43a48438576210633e81d306251f06102886c820719dc081401580be01743e084bb002a022433b82c30206057a3e0c01f002e2e8c07b455f8abe1f023dec7bf05ca1ef23b1c7630eca1db43cd863b092220fe41f88431fc621025e6c2bb17992f5e2d984e31d152f56078827a974712dc5d14bd385ca1fda5e8c2bb21be05547a247d58fa61f443ea8d890f9d202624588088f872bc431d46638fa61f0c33187d0979f018c02e8f22979b12ec02f805d03a6059a153c2a71ea9288e1308a2289bb137474e4865819e3444881886497970f8c1b04bc79086402c41f4bc58faa123c42a4bb780c6017425b8f229767164443548698b26163443b401580c6) (ReplayFast.packedGroup 6 0x179c21f40fd81fa10ea252c4a508461aca444c4e11819121e44484871115235e2f38ee28c2f294452a8a5b0c2e293a06bc0d70532237a3fbc5fb0fee0dac14742a581460a92029c26100a51fd626d87f48043010c01040cf8922033a007c3e5001d072605681c88c3302a430c4703852a2392213c4270e051a0e02a86828af300c42bc484784be2ad23f2c05718910fc61f88cd4854b00e4152428d826e0a32007c1a1001d1f36253884689571f343f241c9834207221a6c4ab0699231625784769187013c71848bd92ca256416e892491731984878811e916722cc2438495118922ce461848f14e922c619985f90b11229e0c18d009127070c7f2489181da09bc13e4881890614ac0c144318a5a17fc857854e858f0dcc3188430857f0afc14782c6806f0ae43008429084e00da0e1c357069203b40e18c0a90ff12ec436487b92d60b944e6487992ea0b944ea47f992be0b746c1454380ca08d22a0c54112c60b74498454185be0b944e444318a861fe21d1c54106da0d1c21883a28ff31fdc15c8a9d04f6080c3fc459f895e0afc0398e851ada202c2cf82c7858e009401b4581840a09142c048779646163c59342458bfe098c1328245211521d608f866108523f02439cadd0b1e2b8a437cac51215215625388548b9318ac2e483ec80a70afc02990de90db0afc0e988430f8f38a40dc87c681cf080c07348559c8e0c24291481190aa1644408486b894e4102434c4bb1d491e9633e81d30f4905e60bc8aa9092a23b21a7c869069e2942434c49109162932432cb090b1e2c3a430c4410d1e34ca42ac99d0b1e265a429c59304e1214651982e5127a12444a1484f803629a42c78a6c909b074c74a484992e230444be4517837e145a41fc1bf1d0120e60a28478906b05a405c8166905f006c52b859314a520ae2518e968e0f161c7f5858506ee431a00ac1c3089e03bc01583490029113e25b844f096e1c1c07148299e0e3044569482595961df2411c6150c22299a1a7c48714b9085e10b834e8f0702d43c1481d87260e541b6835a886705dc21944d582ee1352089c1131fa11f862c788e888e318443f0420d841a13ac7ff41eb83d6163c238480b895e42ea401cac7092a2452400c801125e0b7c4e3480185ca0b744b047ff91ae0b944ec47c9958e1244589447188e21f223fdc35706920a3a2b9c63106e615ca3fcc51508ed1fde30084768feb07442934105820a04f23aec3f30eb91fc6171903e8fdf0b8444147e785c2247a1cdc63107351f86309861514bd084644982e5114d007e252842309ca007c07182108fbb2bec2748ae08fab262c17289e684e32c0c13887d48ab7156c16e82df05b624722adc55b13520b8c490455b85ca0b8449c415982aa0564189415d82ba07ec2e783ae8a2702f4078432189623f94289842708521f4200dc01b1f9a08142ad87dd0b220c8482447dd80363f34102855b0faa26e2190c3210035156e138859100360b84171892f064316c429c881b0c0e18cc1108f590642156c15784b28faf035424a855884e309c41708b028fab0b944a447d3961e2bf459347d1840e07fc015455b90024184103802a8ab318fc3cc87390dee403413a45138ab2156c2fe85128f9f181c29c8afe8aab3014649818719550c0612284750aa90bce1aa84b705e504460888301053514f615882fb02220a6a1a7c83119fd0bce1a785550bfa14f4179453b977630cc0998ca0855b080429d82ac8f7b1ef441a8aa48f9b1f34553848f11b91f3624a848711d51f2647f849111b510ce21984d88f7f136c32d477d94c22bba3a3cec305350a4614882a0822f18cc14f81171e791d0e1ab839500821152396c30101410a4612f8291023a02e413d40ed81da1f32087c267021e0b5a371c7f9089d1ade35b88b1091e286235bc487092a22ca233c6b7090e123c471442b869200aa00dc01b0b26163c21584670036163c2c9842b1339119e17289f6885742cc110801b0b2618cc15787a90efa23c215ac26705ea404481d42a985522b6424789028553125c24588ec80370aa423387bf0e8e265c15a801b09c23cb485b83490dc62a8200dcb1b0c220abc4cb8abd1216034c24a84a71ff630cc57c80f3003610ac1ee81188dc703943b142b5856a129c03981d30bd9119e3df84671e622c8a233c7bf15ba1cb4485848f0e8e2c6c15486e315f23c5c27b86131a461d0c7bd856108cd1b8e48589970dc62af43e48aa086570cac1c847cd81ca00aa396c7bf055219f415881d30f821cb23dfc5910e8e1efc4ca47c988d612c40728eab06921d8a3e1c2af03a612ec03981670222078429447c185ea0c4a3dec48f090e236a37fc26b21d117462e880a0860712e41c742a98dfe0c0c5848591160e0aa435547a985ea0abc4ef430386060eee4cb82e513e10aa615487a886071bfc3de8591132a0abc11089df05ce0c0c4cd857112fa0eec7df85b71122125c69347bd8dfe16443de82a90f521efe17289ee8f7b1bfc2c882f5055e277c1718a3c8f533534101860b04ce18cc11082a10f6e00dc29a832b20d11e3616f8a7e8efb097c235876301720a823b2c4b321b91d8e13782e88eaf0dcc40746ff8e5a1bfc3a3c9b505d211ac30586330a7e42cc05e826e8e5b2a0416f89968dff164453f82df13291aae4c582e3146d1a9e15c90df04c22a740fe82030c16))))) (q (q (q (ReplayFast.packedGroup 6 0x2af20f1c34705020e3a07dc5d90aa6110455e405984ca08c406681fd040a080c15c8db5065a09bc07687b7017e02ec02c836f06623f1c1e582e706160a9c3bf83fb06e2136422f8217057a0de41eb81e309d203ec394821111d2259475c890e83c7155c418864d1a2632045e48c95181232b468a83b303c5155e5df8ca5025a319a10bc4bf0306085a198c36f00b20cb415c83311e4a175c1ba433184ca3bbc1b78059065a09bc05d80bf057208140fe820301da08c4066860b097e369c19885570de613622abc3710aae137c3f5455788262072198c183097e0f24706833506610f261b8853f0bc90dbe132832d04de02ec02c836f01420f2c77783730ba60ae405f82050f6e0f2423d8d4b140217921e4c265065a09bc05d805906de02841e58373057208142ab82770c160f22256c9f308db0b944cc43cb85ee3f1a1e4c1f10d96120c236852d07921dc42a787f887931e7c86085a080b30994196826f01760ae410287b703fa080c07682310c1601641c8839306b60f2414083cb1c6e39340dd405984ca07f415c8203065a03b425684bf04de02ec05f82050f6e0894118866705963f1c173830b05ee0a9c02c83ab09b1016679280cd00b2117c27480fb0e52084448788e91d72236a108c58d04211ca647f858d120113a639484e90b1a2b2c3ee44e9841a2c042748ae68e531ca42c6877c8e530834589445f83de03ec476891911be3ae4481405980b20bf4288845f1271199e15c826503fa080c19680ed095a12fc78c85f71e4a08141188eef0bae174c333838f1daa3d0a333c5d31dde2242256c48304ca0cb413780bb017e0ae410287b703fa080c0768231019a07c42568f8f12b617dc3068729066a0e0c7a18efb06623f1c2d982e706160a9c1d085a70b6e1e0c4ed8059141e199c3d7873908820b944bb478380b21e0c2c885931a4e2c7a3c1c86f10ca2114430884e8e53099411282b9040a0cb413787b7017e3e3c0fe820301da02ec6da8231019a07c41c7840112e2259c1658fc705ce0c2c17b82fd0a220a043c189db107e283c17282370e52262241fc45f0c9a2434469833911c11e0e1658783102222744378865107e21123c1d0c10f3e1a342ef845f11a2193222fc0fb191a33cc67c845f0f06319a4b3ceef12cd25c605d8bb11df60eac209496780f216cc104841307f216ba4adc26505720814196826f0f6e02fc240492193b622ac172899f1332133c4d248ab85ca268244ec5910b262c7c55d8b071cd62bda410c44115810cce20085a10bc643043cf8ea90a810cc645e85a1210218fa196c265046209dc101860b004e03c401b834906623ad41c8836b06590cc61328203004e03c425184b5006e182c13b8331065b0db419686370c050cc601380f106920894118838f0a0618dc19885450665140e01385350b0e265c45840e995a2140c07484e915d90ef64cd89f515320ef458642dd8de60c8c1d484130715099615c82790bf61b5415c826500e209e413e8e310ff6182c2fd85ff04c620844908d4d047e180416e844d0f1b196403c42dd857209e4132860b04fa17ec2ff826305d220844908d4d019a091478c8065047e1b8403889711c621fec241860107020ccc03c83ad074a194416e86cb8b42178e408878d0a810b762f181bd0b42430416e879f0f4222742a088010d1a1b2c2ec85b9115604ea2f1c31305ce256c66e85e292b7430416e879f0a8220043468d890bbe273c20189ec92430db4490454d8b42430416e87990f3e15043fc88010eda1a3475f8e690bbe176401e83e70b7216f445589cf19a6256a132c2b904f217ec78c82b9046a0ba44b08d4d04f2098c11f85ff12ce099425f854d07220e541b8857f11233b54209426585720ba44b0827904c609942ff860111221fec1b6838f0b060ccc4cbc3f9074a104a4b3c2b905d225846a68279048a15cc1b982c70a9a120c1c7840112ce26562d085411317164c3fc497d93fe27a44ea8d7113c1227644e888292cf16847e585408dab0fb42fd86d485bb43043cf85410ff2200417282dd0d1a402c2dc896692eb420431e497184f209f43fb84a31c6125ae2d9807892cb0794543495f92be12024b0c279046a098c111495f829211da2ebcdbd1aa6175a4adcb9f17420ee45ca495987fe406a2ccc8b10b32161a499d03b05ea246e3a2829a8523088414844f791de23ec27b891a8bc722a44f189bf139627ac4ee85e3126503b614780ec927320c4681492184562ee236fc3a5057d04c6664813118a515862b085630aca33d22b0ccc30ac2333a22fc6df08be1ac248fc0ab00dd01e603c85a883d3017c2e980790a8a07a202fc05f0b5123ce02785128e0719a431b464d995232446008e2117850aee15d8703062509066578bf3048232f2142cce518ca0a1466542bd857a1932478c7c706250f7623583dd0d2240ea44ec2df113922f63cc8739088222f214ec60b04c215d2148c25f0c660a7417d825f0c660a42472c27b02d2059413281cd02451c0e13d870302bd086e017802d0001072e05481ca83df086c0f740ed81da09ea471caab01fe2962082cf1f01a61d0460786cd1d0e041246ec99905be2a0a461c9a105be2a120f7cad9162e13dc0f7421ba13a086c0f7478f8f1e177a445c27904f6013469f454d918609f221fc58d0a5e256a190c355064110ee3b687390a9a) (q (ReplayFast.packedGroup 6 0xafc01480730572017411f8119030223c40e680a100b2039c15f82b900e60ea423685cd12c1060602c80e7057e2a7402e81190a8a00a411f83a5019a120c0ac8dbd08260ae454e85fb1e32168402c8af30b0201cc15c80e7057e23542a0896106da0e3c19a88bd02f3262c31d41198bf618041b5895e80bb2a742fd860100b2039c15f8545004e01cc305865103da0ca419183ad07520604186805d0721036611f807880bb05540a481bb0141016615c805d00b209f4101846b21be09ec2fd8f191d2607f40e180d9051e04642d081f102f223540f880c78bc6186a05ec67d20fe0744050405d80b2031c0fe805d017a070c1ee40bd80b22f5c02e80c704ee08140fe82b90cfa02f41068847111638242f282fb047e02840f0838b07fe0fec50d8520841b016406381fd038502f6063820500b201747b881f10572120c25382910b42006c3d6861a80bb031c11880c7040601640fe81c301e202ec15c8db504ee222c102805d05ae0f2c5eb82a703c238243bb838f07f60dc41858245017a225c17288a8817b0ae4063820500b207f40e18277111619f46da805d17ae080c07880bb05b20f2c0f08e090eee0b5c153838f07f60dc418582450c1602f41ff85a7072a129c44a80cd2102083410b886e841b0e54241820c848b155c0f28a94841b18ec3cc876d0e7210c442482e5114902f632c859b1e8218dc05e4179895605e423384cd0f790176063820300b207f40e180f1004e0ae41028eef041a017413180270cfa09140e881e1072a1484271835a848b009c33e83130a4a148c6de85d30cb2138c10485aa80bb016433e82c703a2017412242c7814207841b88392848b016433e82b9062614942918dbd0cb2138c1048bee841b031c101805903fa070c07882050572083412284a7004e19f428c84e30a363824189838f1b7a0dd2122c4a70eee120c6da80f101763bbc3d1802704ee222c122830b03a2147c62180a1058e0e3c1fd83d703ca2a542a642c797ae0d6a122c777090619f41998526841b031c101805903fa070c07880bb057236d413b888b041a36f4185824504c7136c3f5424580b20ae47778225004e07f40e182050cfa0914293865909c60ebc5f74245894e120c3bb840108220e0c7f585b706550836112867d20fe074405083710b9a161a0e1c4e1038600dc78640c78c162a742ff80590c02098c15c8d4d05d2224c2fd851300e20074479867d047e031c1068dbd0616149402e865909c60ebc71785ae841b19f418981d1014207841c683ff07f616ba063c2b905d201646a6860b153a17fc3008263112617ec2898071041a08fc023801d11e60b1c063830b060a258415c82e9117201646a68a9d0c02098c44982450bf63c6433e823506620df42bf87f507910cc62418601071e160c20084110a3216dc269832b932a155c32688d10bba1e243cd902b112e13dc45488d300fe3022163c2b905d201643058a9d0bfe180413188930bf6144c03888f30cfa0c4c28f81d101420e3c1b88960844f05b4636420d85d20ae425382c712c1036625387f680b3036415c805921be11ac6de826504f6080c14781fd047e04642e985ff041a0ca42d7420d8572016413d80d921be11ac6de826504060a3c0fe823f0232174c2ff83a50b5e0c8c209909481b30ae402c80d904f60994101828f0bfe437c0fe823f041a04641d280790ca241fc1188d53097104662ff85fb06da0462106c2b900b2437c13281fd047e036413d85fb1e32080c14785ff0c0212fc21387fb08a61964329907f0462354c209838f065216b206cc2b904ca07f4101805908d609ec86f828f0bf60dac2ff8601041a0364182420d86d6046411f80790ca241fc6a986ef09010466112858880c31eb431d87971a461e6439c876d06620184414845f158101863d58d8904190166132805900c20f7415c8277111610bc08c82e71ee2060c25f8291040a07c430b82b91a01046615c85e504c9018602c8265040607f403082f5006e089c08c832a844f016413282b909460894499406180c2039415c8059085e0a44132820303fa089c2fc85f7047e1e34215844c8657039413282b90ec60d24226865320fe08943a342278572099413b8dcb05f604741508227065512e62098724865707f4305876309720caa1d2c3a51c7d1796112829a80c312d4221848301ca0ae402c842f0522099410280610c1a17940f885a10c3715042ebc63b0f321db43fc8fe310010186132820304ee182c030442f80b2099413b82b90bae211c445842f0c36120c61e461b857201642eb8847085e099431a827711160a8478c82210f66179413282050ff210c43b8879f0b4240dc40046178036230c4ed836f141d179600d85a0887f10fc58a45d780b2099410181fd0946108c08c44cf89460d241b5839088db15142d7433188da0cc475f87d30cc910fe55c8a91161610fc5884281850236d41eb446d957a3c1c57c432da1020cb21b7c36f099e11b222fcfe30a9e235c56343bd92e60b944e940cb90f221ec06583ba86df0b944cf4331964e3afc59142bda1821e5c69187990e721c9c3b682bd065a0ef42a78fe30bce10f4563432d9b120cb47718f070bce153c57b432d8c2e2adc30d8aae857b43043cc873912fa0b9443c8f07130d085e2c9859112122aec6c08af681f71e643cf876d0e721a3407d42118bb2) (ReplayFast.packedGroup 6 0x21cc07f8104817b1bcc1c7408f92ee29e44eb8a8b1566238c03f816d17d5018e2eb806315862aa452b8abd14ee2ac42978ebf04b61daa031cacf2149018633b80bd0b9e19c202ccf0307da0bfc02c404380a62a742fd86d480532344021401d80a60ae401b8029004e00740e180f104f617ec031405f8b1a27e2021c8ed1222237c374890a806f014c15c8061006e039c02182bf0a8a018c2fd8a9d04f6017c0478eef0749017e014805e811f19dc031862b02b20c4c0e68eef01420b742e7846c80c700a473883ed047e023a01bc2650406081403080530cee426415c860b0042018c2fd85f70c5609ec01b84bf01e2009c1188e0d1dde0d6c2d98e3f078a196a01bc26500a619dc15c820300c6021c0108037040a07f484c80ed0692198c315867700be2a541898d530462104c1c7832903c9018e02986771c7a0fb202fc669047e018c1b34037806e014c01090990b4100de1328053006e0084315860d040a07c4030909900be060c30d405f84ca014c33b82b9040600dc2fd827b004208140fe806101da03941a486630c5618342fc81f10a82032c334823f00be196422684830bad032e33b83131aa608c420986710e4a16dc2418fa0811f173c031c3a908d900de0298e7121321684029909900c200dc0c182651ce208140f880630cee206423885d680c739c42a0403780a60ae413281fd1ce2080c10281f100c2182c33b80ed006e0d242a2860304ee1144241881908e2186a030c0530cee18b478183670c5a38f202cc5cf15ad014e02c80530f86016415c8053108612ec03981d302ce06e4073886d03c2167a02ec4911581014e02c80e700e60ae402e80531a9a437c014802700c20bd4764903b011e032c03181430bc9018e3e0865300c5032e0c4900f02cd023e0a485e480c3017402c80530a8a009c014858115e6039c03980611d6a023c065829d075a18dc1d1881d00c610cc32c82fd1cc1032e02c8061011e017415c81e2811f018402e805900a600a415c90df01ce1a9c28a808f075a06ec06582d309b1032e013802903021964031408f80ba0164130805306d6044c305854501ce0ae486f80290a2a180c35380cb00c203346a681f1004e1604579817d05ae05e41738eb5011e2484173802702fa0dac75a80731016131c2008335061618343ff818f1022038456a418f831e176c2ef85b9077a1e1c21d86f8831f0eec0f481ed077e063c0ca8c8483db20ec11b41e9951e124454440cb80c23ad402e805900a61514013802901ce01cc06581e9053a0eb431b836d0726018c219865905fa169a0f4c0cb00c20ae402e805903c701cc0f1830b0f8d078e13082d505ae3b2c0c481668197018415c805d21be0164029802901ce14541b58113019606ec1b58545075a432c039880b05fa34dc26c8c59117506ee02982b921be0dac2a283ad2196039c0148515004e01cc4058d37028e018a065c05d00b2014c1b581130572353407380cb02f30d1c36f828081970174130805900a6009c1b5811302fa0b5c17386a700c23ad42c082b91a9a07c4490805900ba039c047826100a6009c1b5811302fa0b5c173860b0a8a0ae486f80290a2a180c30686a700c22bcc2c080cd1a9a07c4065881106161554070811990ee16442c98b1e81c30b9407085910b2627ba070c86509d62782065c2bd0c760e5c3cc879721961db439c80cb1a460cd419685531041031e6ea8afa80c3016425e8af300ba160415c90df029212bc24180cd1a9a07c402985450052098407380730c16089406386510b66056417382f7054e0da40708637053a377c1c7840100c203a421f89db11560dbc507878e80c32354030881101f60b9408c89fb0b2227fa08cc6930f7503ee27481ee81c319d42c340c78a8a00a4130860b018e038417b82a71c6e0da41d481e30b4e139c2e68703053903862a280270052098430582d701c218dc14e832f02fa027c35a40e184c20b5c0b5854506da16242c3860d0b6e168c33a88b102ee0cd41a380e101d20a1452c873b14c5038686f80cd1a9a07c407080fb023229cc0f782848233164c3ea8ae115f62a642018e8881f703ec1428f7b1d6e20ba07dc1ef0b262092070c0fb0c75031e16a80790b521734153405d80b20ae402e8d7901c20ba40fe80e700560464063805d05d205e402c41818a8a01e20bcc545216601cc1128eef12d614f416e80a108da0da41fc83928233016415c805d1af2038417481fd01ce00ac02e90b3057235e402c814909063dc412a82e903e2097c11282a10c1a168400d861a818f016402e82e903fa097c073860b0c6a12bc08a8d490475017602c8073057201740bc88e5090601740bc80590b020ae413d85fb1e3209f40f880e7057e01cc08c86510576073405083691e96168446a80c682f30ae413d85fb0c02016407382bf06d6231202ec05901ce0afc2c08af30572182c02e8277030206ec2a28073044a3bbc08c83a502f223c40e680a106d20ea46b682fd08d905e682680cd004e00a424181591b7a104c0bc863721260c0a0bcc54506da16242cc860d066a22f42d081790a8106ee02e805901ce0afc0398651023315141128eef023216b41b683230a060e3a0c0c27700b2039c15f80270c1610b40c085b301ce0afc777859f08260fd41fc846c8303016407382bf0233009c0148eef03d1017654e805901ce))) (q (ReplayFast.packedGroup 6 0x1e64264827d0e55033e01581f10202033c30a863d0f3203f410140cf92a2033c4aa4101820218546e381190c7a1e6407e897305023f9a08cc979067234ba080c95712a20ce416d8553129e1dcc85c873f0352254a05ec063129a00ac0f88dc7103e251a031c853005607c43078dcf1a621e642f4876d0dee154c19a833900c60b8413a80cd207e137440a882b0231018e0f88dcf0f321db42a9833906761e843b3860f1a6214cc29885e71b8e24dc3ef87db128e24f405e89430ae624fc245857109de356409d806305da0bac20281010d5902f619c893d066a02f440a8429009a07ea0f1c69700d904664958119080624c2015cfcd013a0224798881f011219dc00e802b1f9a078c161855b03da0be47388f45090617ec31681cd00e609c454f8ecb1fb605940b8867110b216dc595834e83db19dc00e855b05f239c43068271043218ec3cf868d1e2617620f1c01d005607b40f1421f84ee098a0f6c1ef092e07b20f1c01d1f9a086400e802b0c821e7c346827103da23f40f142198b1e164c8508a44813b00744da4089813a09940448147803a06e2044c2bb09060224304801d0056051c2ad828705c60b8413884970916249c44189230806108c16180730e362e9c10c892f0c623c3c2678246843308646af833509d63aac494414780560aec24180890c1200742ad828704e207f424b848b080607bc16a82c300e6108c5d3871b11fa1e1469182bd2092051c29a821f099e063a15ec5b90432203419a8eab04450aee13282bb057e0aec00e894d05ca26f215dc02b05760b8c17082371e5e1e7c346801d04e223f449142bb803a07f4044802b04df3cbc3d08767003a09c414384030ffa41b427782d50ae64122121c8fd13450226044809d803a090a044c089003a00ac1018491050d022604e801d05c60b8413882030112248a04ec09d04cb164c15e409d8056027400e8850813b0074015809d04c9051e0398234813b0aec101402b828e0ba433e802b03a609bc2ad407f8dfe03da015c02b028e0ba4121402b828e0ba416b809d028e006c174802b057e0b6403f42bf85c20afa03fc2e104e20b8c83785b9125d00ae157802b0962023400d807f05b20b7203fc9bd117e28c403f848f17f50b76138906f0b724122015c4b109c218d425088051d1e0d24077802500550b663d4855a813b051c174809d05af18bc738855a813b051c00d82e91f9a027410182e305c208147dd8748813b02741028dcf0f32080c81c81fc828f00740a342c783a60b0c33e8073097623c20a3cfcd136a214c0a342439f9a26d20ddc2e31021051e0dd83d90486051c0dd801d05c20b8c2b981ef042e249c24782c6848700740f78147037615cc16a848f011a090a16ac9af05ca24fa121c01d0962301c43a8cbb048631fc4d380ff135d0b1e07f84b110ea31fa15fc2e3126906ee7e682bf028e074c161801d0cfa156c0dd831305ee120c03982c6813b22fc512809d142d0af600e827085030be414042bb811207f20a3c1470cfa1ed437581d103c1051e15d82bf057a120c0e9807302ce213433e85290a4a103c724814685770b5415d82d705b219f43da42d983a2044a16bc2bb0586007415e82d705a50af67e682bc85af391c42a82ff03c10b567e682bb05aa19f433883090f690b566d882c3003a0b4c15ec01d03750aee1618fcd003a19f4840830f057a138425882bb0a550b4e44f82e10d6d0afe00e8fcd057b08140ddc271040626d4044874903763eec170893a857710041af8270857319f43fa411784d6045a153c58f0bd50a8600e8e14853b09443ae429384d2151a148c22305c20b8c49441b983720b8483341b9837224d20aec15d13650a1e0f4823684cb099450a4285936626bc73789b08503172c336427d866a033440a40fd8eda03f213bc2e3110d09be15887c084cb28e40678a2084c7221416f88ac82bb24740ae89b081fb0ce407e407f929a01fc50b426185ca0b8c4db425b8756216205bc5b7016d095634784411f4e0a1c122c2931119026e31a809a82d303dc0b4423b84420e6a113c2f51d9208f4249422393620b944a0421785c61f9a106c1e9128508160f7849504071fc482741fd837624ea0fdc3d901dd07be0f782e30fdd07be44d82e5110907b627681e985ca0b8c4d941e38376070e831893a83770b942df41b985c626f20cac5b10a723e5c7a2418f8c6210520c4c3a70a021ad41fc83d4830319f43df417992f2125444c415d89d61d520acc48d1fd904ee30986ec823324ac4948809124d044e2e780a0820b100c40440ed9256249c68d892881cf087406c40e595be2afc75e8b0a81c3057419181fa8197122455f40bd866a3f92015c02b0a2a02e423d409b92360b5a047c4bf114d018e28784f11de50186018864680b321145644053844608d2021c91712261fa448640378232283a014c58d122d008633c8648803b014c04d8053006e0074039834d10fd007602982b9006e17240108043040a080c00e826f03fa070c147827b00b218b430685f7017e02ec33980cd0f6e021c0f8867721322f5c704806105fe19a411f81e10b5216bc32c83970a4e06f405e8e9100ca120c0478029112e23ec47088c7121a089c469402980c6085c014408f8196230c46e808f20b210f439e87410ee21b347f1813b15ca03fc53740cb80c6204410b884f108a) (q (ReplayFast.packedGroup 6 0x70a063c4df019e031a044c097055e3cc43d482f51ee20c4c3288653019e169c00a83d5011203a600e815c819f17f42fb84d10569025e1578f310f523b2481d82f51ee20b2c2ce85a50b46025c32980e9062203f4067810f1f9a32e465b8cb10cbe00da067c2af20760bd4067410f803a09fc1158fcd021e006c0158d0719ce32945df8189035a37b4054900f0e0a155c3628c66821f27040878ca71782341c01880a900d61a743a6813b210a165a09dc4ad0b1a4312087c3f30cbe326c6738bb5034200c4054806b0d3a1d340878de310e221f42c687f2821f17042e2859481fb09fc6728d05196a328c0cf825105de1c0434c8dc30426332c1158bbd006242f2074c2af20760bd411280cf81360a6c088900f0756028204bc2f5055e0c4c81d81af01420eac0bf83a11d92167480782b5204e025c73d822b02ca210425b84e681370bd4133809b019d039610d806881af016c03d83e90d5d032e239811e80bf03a400f805f104a2b82063c4df0b66062205ec48509de105c27c40438cfa181c02140b78f321e5c3a98d23016d023e313864a80e30f841d9879c80cf1af4389846507de305c7cd405f904a031a021c5b51a5900863148020802b0fe42e94001855e00047988015064206a40e1801b01e630dc45a80d703d241ba00acf3116320abc7b8808f003604ea000c10f002a017c079822b00020bd41578f3104423dc4021801b05ce30dc45b88b501ae07a427f4043852e0b9c18586c300850006157800100ce006c1698d0080cf0abc1108f7110ae30cc2558225114230dc611858d0432032c56f4001855e088479884830002006c3d6863b0f3e1a3461b88b701ae07a48054001855e08847988f7110ae2e5c1128c37184600dc000809f0ba630b2000c0310a0a07840508c3107be02ac63a87a70d3e0ec439a808d081600042ea83b518720ff46174015855e017c33e86090962138400a806702321b8c07780b900e20a6a033c22b00ce017a038c2fb03c21baa021c2190085019e110821d055e12c400a83071ee203f470683510056057200ac4e1181620542fc842906ae02f400a405f80be0abc11580e480bf3cc47b882af00be18cc11087a9017a08d411f80fd0416019c00c807120ba437432c84e517720f6c1b8847f1c5d019e0c184bf177624cc619802f02ee0c2c650853b0336064c0334177999209fc14d8ce30e8a32243728de519b6328411f81b11c25017e02f810f855e0396499855a80bf3dc4157822503f603340878183097e3404659801b01ca017c0fb8104821f07ec157855b20760bd408787450bee0abc17a903b105a1f043288223013e05dc04b86b48447028412d81708433216c45441fb855e156c81d8745207620b436181ee823317e408c41f399860fbc665419b833a066c6318745191107b600d8d2883d3035c45a85b90b1503965858b1d164a039456f8b211d8a1cda071c80f06d6038a0acc1591d7642220efc6f310b106a630381a883873dc40ae41c190363f343e7834b0fa10386303862f10363f3429c85b106b20d4c0ff82c1052615d4086860301c241d411f41a98c6641ec11085370ec904ee303881b1f9a14e42d88359069607fc160813b01b218cc11084b2827712fc0c1822710ae03cc09d40df8c66037a0c6cebd1ade05620aec9bb0ee9017e02f89fc82773cc40748c3e823317f4300876480e30884319801900e20d5c86e82350c02416a082ca490b1a291a076c2210a7a14fc07641018442411207ec04d041503b631982210cea161206fd04501724372067c2f51fa502f60128269043a437204ac6fd120e077a037cde700dd008e2a59020803f0074429801d0046007c0dc80630cee198a011c01f00c6008c06781b90ab60b842d982e3040624ac24886410f321ce43a98095017a106447b84cb054e0e5c47a892e819f008c00f8063019e24744de89ad1366124432087990ab61ce404a89b111ee063483c8284819f008c428801f0046156c0dc80630b6619043cc879f0e721d4c34682e5041a09c410187df126e1f6c7508615012a250420c88f709960e5c47a90490a5e371c3c981f304ba177c06f8723063d025626f80948047156c031801f037219f427190c31bf5007e00e80cf0046018c2d98dcf0f2e348c3cc87530ab60a4413880ed03d20b8c172880d02ba16dc2dc889b04c214fc05b8ed5083e106411e82d5003e080a076c2911b9e1e5c69187990eda1524276880d0b7203b4296853f0d16153a076cdcf0f2e348c14884ed101a16dc2d987990ea602dc20f84190b4e080c1cb8e2d01da0b8416a40b7901a02dc26240cf80c6137c1d3855b09aa2c1426f85b30cba140433a81888047018c2d98dcf09c619f40118dfb14961e94208820303de0a442ad85f50c1e070480e82d5094e2baa05ed0570445008e01185f31ced018e2a4801d017a018c17181c2817b07f4031c85300c60b8c05e8063005607c41728dc7137a156c8439048817b018c01581f105c6373c6e387990eda154c19a8339017a080c82485730cba0834137848b05a902f6015820309422054163804d120e3f92031c063017a033c2c989a3102218ac16d8e7112c5033e01581f1017a018c06780fd042e371c30a863d0f321e7c264872b0d1a033419a84dd1056040440f899d131a25fc08289848203090c4c940fd805607c410b86150c7a) (ReplayFast.packedGroup 6 0x3d600686e1002e325c09281d50362314c0068baf010b04a404240df834e332a02bc00d0dc2003402b80858f16309202bcbaf00ae33040558017192e0494094813718a63324239800b0e8a009c6438ccd010a1bcc6688ccb198a333c26183b307321cbc0704085824a005c64b8baf0252314c0d88137199211cc090800b06e208e408b4057801a005c64b8b6500ae309409b819280af049474383d107a6323c0d88379026100360068cc1010a04045d7813106f22fcc00b8c9701be06bc6438ccb19860214629846501f233140d98cbf005a015c0538075199a03d465f8c870b461f1465e4101802e325c06f8ccb035e321c04f808518a600346608bf3024a0e1c664801d06f604ac22d8cc3184a03cc1a8813f1e92331407cc3b50c49037e0428c53001a33045f98017192e037c6648131175e33341bd80f9061632fa07cccc308ba00b402b8ccb1986029c03a850701ea053466283b512d103d666785610baa0a7206fc125001a33040428c53070e2ebc0948c250892032205ac12503a902160428125002e325c0d88097812e0482042c017192e06c40068cc1024a02147058c25016a11cc6648137033502d65f98085005a029c661805b002e325c0d881251c16309460f8c870316046c0578027003200941858cbf1b3e32f4136823e810b021405a40cb87fa1bba05acc25002e325c0d8812503aa12a4785846b10ae006c6664085801a33040278017192e021419283270f662a6a042c04f06160442009c0a70de2020a006cbf300262ebc1dc800d0d2e1a8c70f82e50ef100f60058c5280272fcc1dc8039014e33341188caf0a96004c66785d501c21cc46dc870f0ed230ec1a28597198612541c08cc8802733345f98231195e152c1dc8039007a1b743878fb30216004c66281f90b46090201ec3b90072029c3528e1f05ca0212016c3e51995005e00b8baf005a314c0978cc9070e0e246608cc7016a2fcc1dc803c816b00b46298127184a005c5d78041011600f60168c53024a049c6128017175e01040978cc9070e33041c48cc70702330c18b801d015a409464380b500ee33341f1819d00ae08c4657803d1f661c2c38787130d9e1c7c33f87311876228c04c81db03ba0764203861d08c606fc3c9816f059a094a045c3b1011503161dc8680805b3334092802d002e2ebc06580c50712331a065c125005a030400b8baf199204d46128041003a03ba062c0ad0e8a115c0da8f4f070e330c6608ccb03e6228c2858db90e621e5420385d50766333c0a68cc4805b005c5d78125005a309409a8cc9000300041c08cc30712331c1f180ad018a0e1c6608c87184a0614665850b04362fcc666801d070e33046128231195e152c72d8fa90b8e22da000c3871982321c6128ccb07120e046638cc3003a00040c2845711461c6436d81c8805b049400b8baf0082007454b40018002047a00bc1bd024a019409981390d62309466480b91996005c0168473019604743a280df013e321c70b86f3198233141be84c30ec2331a016c065037a04e46648ccb0266309435880b901520494661802d190e032421a8449027e33040198317003a03bc183804717e6061c0828681077233141d88209198d032600e80f2805b01940de8139199207cc00b8ccb034204cc61286b1017202a402a8125036a307c3a280c908ae03d45f98075005a06fc807817b1dea13043968cbd144e13f4125870d199e1ccc71383fd198e33141da840681eb03e40b8872d073e3a1a016c74508de115c60f8cc3017200b407a8cc502d6040466082b3076e34620b5c63516ca09e402682ad054103d63a2846f183e18d405c8b65065e15ac13c874508ae06d405c8101198238ac38a86a31c3e1444663401780ca06f409c8cc9199604cc61286b1017202a409286010bf617fc0d28bf3005a085413f829504ce09a412f8cbf0202330400b8cc303e603d472b8c8681eb332c0d080a9030e05ac65f8ccb00aa03d411f8cbd049205ca00bc0b916ca11cc3a28c87030e041466283290de615ac2c28caf0b46005c65e4215834a2fcc03281bd027233240998c250d6202e40928c1f0cc2032c22b8cc303e603d66438ccb043a3304027844901ea0a3c18a832306c2331438a84c30429087618b8c0306c106962ff85fb00ca06f409c8cc902663094358812516ca011c0d286610946144a0d2c04701723ec20b9c2cf00ee13d4167807702e60694369828884370ee48558e1e84330e0466141fb8842321a0fbc01d01ed070e1f08cc483830dec66141a988ae228a070c3e701c1067e2d18cce83370dec5d7419386f233220c4c15118a5060e1648cca82ef116466541758a12332a0b2c1a1199504ee5a6865a82230a0c151410f803a291c171899e821b22dc00f8856820b0c641db8577214e020a080c44915e903f60828a4081c3175420440d988ea2eb2067c5b10a720abc00e808903823f34160800101c207fc135810d02020362063c01d013702242ad4097803a0002044c2f5003a0abc04b80891082000431a8685056902267b8801d02ba022400d82af1a05022604b82af1e621ea481d82f50112089404d829b0fc605d4088900f09a2196432985a70abe0c4c00a814f1ad902261338f31055e007481d82f5011206bc4168e8d019e006c01580c702e228a465b8273186d031e04b82af1e621ea406340cf803a)))) (q (q (ReplayFast.packedGroup 6 0x3324283800f1982013c011800d01f2325c6a08c5308b604240828baf06f6054c23c88e6820b0034082410988b606ac00686bd0eb20b4427e8c87098205fa082c0ab1bdd03e6047802301f203240de8f1481f3003c6608063804602e40314017815a0034037400f811e33246638023001a332c28383e5002e325c0078c531f7a2ebc075c8670d3e1cd4082400f834202b41f28507001a116c088800f09fa13040758c8705a21b1c39a80f881d7003405d80eb02fa101c0db87310fca32fc36082eb02110446056870d0e6603e60758406802f331c66583e5011e3324283800d002e314c22d80f90356321c0bf81af0982075427e81530eb62ebc34c886681f3332c0478cc9198e005c629845b0a0e0cd4011800d05a21b1c6a7874f0d3612744338baf02a6239c66690ad103607aa00bc143002d023e663808f02aa055c64b8baf01f2330c1bc8cc119960034433869f0e6a142c1f2810581d61e7207cc08f02aa325c0a48c5302ae2ebc66385510c3103d65d7800d1bd103ae1d880f481c3015c629408f80460322043c00d079a0f045f980851989018e00e8c28809705dc00681288047008c664804b198e10d40068ccd010e0384716808f1d0e2fcc6b680eb0dea1a6c71c8baf06f6054c7558f2d192e196428682f300c503ae22b800d024d03860438023009635b458c80870046012c0708e8480c7396c23f81e515222a3400d806281c3021c0758ccd0046012c663800d06a2111422583491bea0dec5f98baf014e38e434f873501f21bcc6688cc5199e0ed407040f9975e003471c869b0dea113c664843516ca1e446658507093e018c3554087999a008c664804b198e0034043811106aa04ac07c8105021623fc48285930551041669d8d4703be041207cc0231992012c663800d198605dc07c412b8096008c04381111992331c21a812b0726007441c412b9bea2fcc22b800d06f62ebc094ce390d361bd4093c10b093104466648cc7001a3304755838b08fe33141d988cd0217141c66540878046012c27283510e86021a011c04b198e10d400684490886111c66084b7094612d401183b102162ebc1c08cc3199a044408f80290131047e18b87150d1204767d98231195d00a6014885f121904462da90648053163c014410b801a2d94055803310ce1a5c34f86890e6a050419f834519860c5418c8cc5199a1bcc070854b199e32bc6d3857b0ad5008e011804b198e003425b84a301f32324473840311d9008e241804b198e003425b84b501f2234c309863f0f321bdc00684b5096e234c2248cc1019a333400e801b115e206c4608023119d03e62248cc101eb0ee407a404b81f233040858cc50632012c21a800d0222332408e80eb1d0e2fcc01c83b7067e1c2c38887130d3e38e45d7837f028a330c4c08c52823b03e40858cc5023e0444755804b0239047e6608319086a003422b8f2d079e2fcc01c83b7067e1c2c38887130d3e0acc71c8cc306fe2eba08eccc9020a34ec0068ccd1036204c20980ef07ee332c22c8cc2822303e4660810b198a0c640258435001a0e2425b84a3096a2ebc6668579195e044440d8ccd198a204c54a8117876e01245f9411190b20412085c04b020104160068831199503e602580f902030fd420940f9870a2ebc0258377198611246648cc51996003422c808501eb3a1c5f940d99322126a042c9831c71012e1d8804b01b205540428c9681b3012c27283b1086a00345b28cc906a2330425286b31d5617e42fe8601081a03641bf9093175e1c1c01980f50286389c64b8ccb0fc6142400286970d361a2437a8345003e127a07acbaf006633240068c530ebe059c0bf8ccb190e116c0d186bf0d8e1a243a780f50689036666483511982012c35983b1086a0034661831701b2314c3af845d1996019c385874b067a03d600f849a81b300340a180b5992e15f4665404b8762012c64b808506a233240068b6519821acc2fc85fd084602fc08c811f18a602d45d7804106fe0364666864b1986162422e80ef91d61f8447740b599920ec421a8033000a1a5434b86bd0d120cfc008877b012b116c6654085886a0e242248baf198202a4019800d06fa01a466186970d120502025c3b1086a00341a88e2d19823b0c629804b07120df45d78cc300660504385805780ce332a025ce2d081a003437e8ead0bf2332c1f68830802f06c40ea400d802e325c02b8baf009604c40d8800d198e078400b8c9700ae2ebc0258131036202d2025c04b17e6015c5d7800d198e005c64b81250a3e07540d88ccb18a60df41c18cc303e63304232821c80af00346638389001a331c0928385002e325c02b851d010a11540208087803a021a042c00d198e015c6658cc9070a33041bf8777199a330c18b82c90e2a1a2400e812501e6309414c83430b26215a02bc00d198e049400b8c9700ae30940208084810f03cc07780bf0899021600e8d5301e6025420940579992005c64b812b1a86314a025c00d198e005c64b812500ae2ebc02581d50a3e332409b8c2508223a1a025c05700962eba02bc00d198e005c64b8125007e396c1c4801d0822332404a80f31a8630940958c528097005c64b81b1010a314a006c0f50a0a015c66183e3001a005c64b812503a21b845d780ab0f1602340438c25076200640258129080e33046298731062e04746dc845706c1) (q (ReplayFast.packedGroup 6 0x309401a800d00262ebc0388e388027004c1bd8cc700b633240018c25006a0034661804501ba1aec3a78ccb08b2141c24c404580ea004c1918083076210d402282311f99020e6638cc307c6016c66480a70006309401a80830d521cd4062c10b080d01d602d8cc7014e000c6128035001a33141da80830d4a1ae406e8013001a000c6128035198e332466283b5001e2ebc05380830d521cd41f08407090a223c0e0405b80b62ebc66380a70006309401a807d001a0394038c0710f01016e1c38013998e330470f86a50d7236e40068e45175e000c612803501de3324062843701e2036c10c8e1f0d4a1c3c6dc86a1077201d402d8013062e228c04c83410cfe18740fa858d04b23652078c003184a02c40598c53190e05447a787450352330a062ce1f0d4a1ae40538035018a004406e40ef9c3e1a9435c80a70872386400880c480270f8c1dc801281d7000c612800d08ae11cc4d58c5281930f1c6fa400788ae00341bc83870706330c5d78cc7199a38e41f186950e260d841b280110ac2001c1fe8c531996018c3778c9680c7000c61281910a16018a003c00d000e02fe6a780bb9f36332a05cc003184a00340d58bab0d7e17843518f95192d02d60018c25190e062c5d780a3001a3304722828d198e33241fa80958a3e104a038c6971b2e0b8406d406f80de0e245d7406f80063094054806d0d361b6c0378191011a2fca037c3f5082600342828165038d01b6001897b1849015e38981f31c550136757867306ea17e42c2404788ae119401c874518a500e622c846503123322019c40b0baa3bb4667402d809200aa011c8671bce01c2001c00301d6008c660803918a600cc66380471f7a2ebc0168094808f128476185228067011c6618023198201341bf8baf006601b2026c0471986000c2088e8717e61a6c36d803918a61414006804d192e1dbc643803918a6000c05c81b5100e03ac0238cc315b601361fb86ee8073008c66080eb1992003402680bb190e00e45d78033020e01b201cc04d000603ac01180bf1d6200e2027c37f198501360268c8700ae013c5d78041003a40b2027cc97004633040758cc900061414006804b0d361b6c3b7804e80af332c0268c8701d633240018505001a116c16886c71a9e1d3c34d8499086a015c5d781530191015e0068e39009f1e2c5f9404d809e0cdc01180eb02fe3aac02681d30005013e66581ab01d633240238cc3004633040018505001a325c291837f175e012c34d86db0395013607980f1009a3532025c0330009011e0758cc9000614140068047086a012c62987b100ae1d2a025c003008e008c07584a1086a330418b8cc9001a3b0c05a4047808e000c075802306ba10441c681270191011e7438bf306ba012c62981f3008d012e0758cc9004633040068fbd175e38e434a87130305011e0758cc9004633040018505001a117471587191a9e1bd40d1849d190e00ac05d8046804703ac664800d00de330c0258cc712ba2fcc0278cc5004603e45d740238096008a027c0eb0096331c1c28baf06460f044ae8bf300de330c0278cc9001a38e434a869b0d7a1bd4077843506b63f3407b80b90176314c643845d034503de10080f681df03ac66480030a0a00340bb8498809701bc0758401072601bc01c8435198604440778baf015604140758cc90212012c5f940ef886a330c0758cc907c610040018505001a05dc24c877706aa1d2c666871306ca1574077812782a614a2088c44501d6100400186e70a4501be0cd806f06ee331a037c06f17e6000c08883b1076a33141fd847f08020ae40504111801a38e434f87350146000c282802d080d01be006895d198e0dec5d780ab00de04264ae8cc71d0e000c28280ab00c9023e006837b175e02ac04741078d2a1af41688cca820b03d439840eb800612c425d80c8812b000c282800d01d5021e1c28bae80cb0ec41e381c3080d018e051800d1c721a6c66586db1749009e1c18cc880470e14663400f9c72028c6ed40038006003c01183c31d0d008e0118027175e00e603980c8804f2fcc0068e390d2a1af4007800307ea008c04380250032009c05c80bb18a6321c0d184570a8600740798413001a38e434b86a3014601940318cc100720ec404181870416325c80981551c19021e0118543008f00747e2400380c633040118cc5000602e47de8baf010e33240a48ccd01e2011c026809517e5021e082808717e50416666802300063ef4031848307222ebc6608cc50632003c00682a501460edc7ba854b195e01346a08c97030e321c0da877e810f011c0118003017207da001cc53198a018c6608ccd010e33240018047008201345f98baf012b32bc2a587ca810f018c660800f001a0e241be8baf19860fa44b6800f06fa1ee2001cc53012a314c6628087001a003c1bf8cc305661c646a781a3190e018c66080230d22054c64b819d1196041c13f8003020a0ec41db8e5b17e5041615987190dea1c54344806319820c640068341003e05d424e40878906314c0318cc1001e008c0068baf072200cc1fb806d0d2a1af40d18c870d2217840b3406d975e00340364063801e00341c1838506ee33245d78cc300c6314c22e8087198a0214080c95d17e5021e5d78cc31992314c22e8087020103e60bb8084801f003c665408f87620f1c66283e11c45003e66383e5011e) (ReplayFast.packedGroup 6 0xc612800d0002330c0058cc100760c641d98023080e2ebc39883810e1e0584664400b8002330c002800b17e6332c663850b011e37d2000c00500162fcc6658cc70a1602b40038cc5063600046608013199211645e58db9002100060038cc50636332c0028cc70a1602b41f5800d0766008c2038baf0e6200046dc8bca802700140058bf31996331c28580ad070e03d4008c7310021001666581a1000e33140018c25001a0014660803b0026005c1c4837d175e330c05480690d32035a00bccc9000e331403d80051982332c1f581a10026003c5d78003184a10e418c800d06fe15f466140139996005c0098019175d0006665800308b2011c23280390002332200cc37f0712330c22c8cc8802702440018c25000a330401d8007198a332c1f5800d002601a434a80271986397c0338c530032333417e8560804f000c612837d07ee33241788c53014200660038cc5036a118401a40178122005c5d78003184a0014660803b000e331466583eb001a01a434a869b0e261bd47158cc306fa33242848ed2802f001c662800519820c646658003184a00341bf838919861b4466440139a9e1a6c0364005804e004c66581a1000630942848087005e00146e081c48027000c6128191020100460328df4801f01540548d8b0095002e0018c2503220042003c01717e6002c64b8003184a06440088007198200ec009800d00de0ec41c4800f175d005e00c83c3198e002c64b8ccb0a160f9401e8cc3015a0ec400984070702005c5d7403d80320f0c663800719820f8c0058c97015a0ec40018c25001a332c01e81a10a16071c20381850e62005c6438db9175e011c45140198016325c00c8cc7015a000c612800d199606842858fa3007b001c6608013001a1b6434c8867175e086436b800d000e330436c869910ce2ebc6dc8ccb0016325c00980031146011c01c80670003000462940198016325c03780128017004c0228bf300160fd41e180948017001c660800d198e00fc5d780550156219c34a800b19860fec05085e10366332c6438cbf07ca2a8c128819f0491002e0068007198200fc5d788670d3e1cd434a87130d3202ac02a804f008a2fcc0098099007a314c005804d03620064643807701be0f8c35780a107fa333c2de808b0d0d00f6009804f007a00340038cc1007e2ebc43386950d7a02ea01ec003184a02bc058803c807f001c66080130702330c666831707c600fc08f80f106c6158402b86bd001a032c05d8c5280af0c5c385811c807f01145f9803f0115013e0038cc1001a015c34a8867009e2eba02bc457000e330400987130d7a228c66180eb1995013e22b804517e6001c6608013007e0e046618ccd1146022c08f4045800e33040098003184a011422b804f02b6015c6618389198e004405383b911460f8c0c58db9190e1cc476b882c80af013c1c08012809f011403e80071982004c0068baf0146013c66580eb1a9e1a6c6d7404f975e115c0038cc10006003466180e500ae1a52022c0030026001c6128045190e062c0088389175e330401d800d001e0ec405a4045800e33040098003184a00340268c530162332c027805b198607cc022405b86fa004a027c013009a314c6658003184a02c40038cc1001a331c0278cc307f61782027c3e3008b3e6c23286c70e3a38aa003c0130006309400680c917e6001c1bc8cc3008a331c00880a70322062c64b8c87070e2ebc072869501c20136060800a808b0e0c009403388b2000c612800d12ba00ac660843901b20b22009cccb008a331c0198bf3072e1b845d780ab002501160198bf307860232019c033192e01146654033872e01340198cca809b013c1bf804f06f633041fd8cc90006309466380110772062c643804d18a6332c22d80b8809f330c6648003184a003402783851982333421c805b18a6052c665845905921c5438c8d970dea3e4c24d8c870036307a02dccc30006309466582f11aa20b22027c003184a065c008404d835e350c06088071d2101161cb803300063094664800d014a06840c885090022071c1c286d9198236e4164804e80672ebc0518013999233140018c25175e00bc02a800d0026331c28383e500d22e0434a869b0dea01140198394808b1d6438983e50a0e331400683fb07fa330c66784590baa2b342b685b9179612742de863d09f60c745518d66806733240098cc70a0e2ebc1f2800d0006309401780690d3e1cd420383b11e9213045d78cc9198e000c612800d005e01a434a86bd05e2314c01a869f0e6a141c1f283930066333201ac003184a06c40da81fb192d004e5d783f50026104c1fa8003184a00bc00683b107862fcc00781910316325c2f08c868027000c6128baf005e003400983b107862fcc0cb800e802714141fa8cc9000630945d7802f001a01a434a869b0e261af43ac86f505e2314c0098cc108720b2424c849f1986115c23f83290de61304666853f00363b2c643804d0ce6108433a908d039e325a009c50519922ebc69a84c100063094017800d199a0ddc66181f308b20fc427e8ccf035a389c65f40118006309400980b118a602cc64381b5015e004403980c7023500465d78003184a004c0588c530166321c0da8011015e331c0538035001a028403486950d2e1c4c3518edd198a0fec6618ccb1796018c22b8459192e002c66440138006))) (q (ReplayFast.packedGroup 6 0x247c34a809f16de0e3c00a802502462d3c0338b74802b181c305805100a5001604f80030cae17c42f785f30aba0dc42c49053044a0bf42e8822d09a200145998b7d16be2e1c0308b8280130b0c09280030cae17bc32785f301420fb40e683131c9206dc0af84d3000a2d645998b531c421e2c59d40058c0e181402f4003800a000c11480090021000e00185f10ea1004632b86070c9e181430486550c1603cc02a400f8c0e1814304860b16a200e459e400596f6000e30386050c160014007800305c22792007c6570c9e182432a860b16ee0c3c5ad823305862cd4005800d826603cc09d4009895e20ca002c00d003e00240068609000e181c2f886550be62c7c55d8b1b00221e7c34687cd160e001447e8af71cee2a4a006c6070c1606ec52240098be2001c32a80790c0e181402b800f0b22006c01b8d1d002a169c5b383fb00122db400085c50b8608bc1198b5d165e00c40068049008a2da4054851106fa218c5aa400d83320282004c563001a002200ac6070c12001c3028037003621142f886550cae193c2e983fd013e39647a08af91612001402040098c16181c5228b79171608bc1198b63166e0b84004400d8be21824003865500f2006c68e8607002a169c5b3851106fa2e3c41e847d0019003e02b85f1000e195403c860700b2168c5c8805b16d6093c2b78b7f007e14444a5837d06fe10940cc8b8d166a2d6c00785bb0b862c8a01fcb89000e168c5c8824f0c0e18445bb863d0f2e0174031804f0ad2181c304860b03ae011c2dc8a3f157a187c119841b083a2cd4055803e808f181c304860b14862b04119861f166a106c20e80ab0062011a031ca6b0b7229a202ecb8904fe2ddc027823304262cd46d080310d2a31aa02dc22916ed01663038609000e015c30885f10caa115c2f785f30d6a2e142d383df0b6e00541ff8b8916fe11dc18d848300b218ec38a87990f3e1c8439c868d073a0c7c7d3821080b30acc5bf40578b1e007e4c7801e80ab0434013404f96c208bc5bb404d81a60632025c2071f99010600f88230c7e003631c86f9001a16442488b08806b001c01a4033906a05a2003c01d0ab600cc003819480673cc400f809c805b0b0c3e880731069004600889748047008c171897e8023010401680110c22184c01982db102e022453e40338022010400e802d0c22184c40b8a2c805b00b40198e730083006c6e78146806700b400d8dcf1e6200cc020804b0a6e3cdc00e8a0c808300cc798802d003619046e7849700821d5c014890e808308ec019cf31005a108c304801b0c820044308860d1b9e2c4c0148497163e24547e6885d03ce038a016cf31005a006c32080110c22373c3e4823b00520174025402d855e006c6e780110c223cc43208041100621ac01d8373011200b40bc816d003a120c07988b500663062020c01b0c82120c008860d03a60ac408a81630bda010411582ab00fd012e0148b0c805b29ec24a8012801f00b40074049805a334a023c02d0d0501160168de2807f00b470e403d81aa156201dc01d0521001e41382f90cee001a01cc8570036043201ac62301d100ce3f68478805f007475a84bd03dd00b600e87d88053007404d801e804f2d1432d4023803a28b2010c2d505c2270a00cc019003a000c0688811106e2662006c00d00b2212c00f85911575006601489111212164c0874017880612347ab4013803a087a008c01b0c79003600d884a801700740f74007822619c2002c419016d000e52280fc80030044660800106ee331c0038cc5002e00340028baf000630940178001002233041bb8cc7015601a434f8735000e33141f0800b018a3322008c003184a00145d7802f001a078c0018c250016332421c800d000a2ebc0038cc5063200bc6668579195e1a2419f83b1022d002e0028baf0002001c662800d06fa0de46638cc110ce004434a400580020dec0058cc9000a331c0038cc500063094660803b06320ecc21c833f0e160046384831e80170e04000400586fe000600580051986000464b8007198a000c612800d0022331c0098d43175e00bc0558ee080270044663800b1986001c662850500261b845f980a7076a25ba009c011198e001c6628cc307d200645d74011801600146618001192e001c6628003184a003400885050a3e14746648ccb002600840a58baf010a2fcc159895d0e32330437a8ed28043000464b81b1000e33140018c25001a048408d8c1f1d1e1a140618c8704f6130c12240138002325c008851f000a2d9401180130002325c00880231e62000c235851f0042147461290151d1e434c31a88b510ae0b9c0f6858903d1008e0008c970022332c28f8cc9001600146618007198a00340a58baf010a2fcc2088049006500460058001192e00140d88007198a330c18d8003184a00346a181d5175e053c0178cc9010a2fcc159809312ba1c643448cc10dea083c21c83b1005a126a005ccc30022002a009c119002500660038cc500063094006802f0156008c0348cc10d3e1cd4203801787620ed46fa8bf28027000c7e08cc90002325c0d88007184a00340908745207635dc2358c8709ae215c24389d102da22ca008c4570002325c00281b1029e025a005c177199100166618c530aa2314c0038cc519860acc0018c250162003405f87188003332c0028cc70a1602b40038cc507d6) (q (ReplayFast.packedGroup 5 0x6c00e904d03de1c5c10680151432002450984031d6a120c002893e8013003c47c8001003a41340f78717041a006c00a8a2b143a25140df80091ee2281200bc1bf009a0024504400f8002006c00e80150e2e413410681ef001e28bc5108949037e00247b88a06801f009400c80011e4a007482681ef002a03cc38b820d0036003c49f89470b1a3c7461b894d03d202f2007c0011e4a007482681ef002a03cc38b820d003619ec0df80d3183a0adc78e8c370c8a16346078c35002e003a012c001003a005449e8023858a000400e80150036286482681ef0e2e08347928a1f003e0564512401f9ec2000200dcd6b000100661628000802f03fc0114015a0e60002008c0010c4203fc12b8eb5090619ec06a86430d921bec09e8e6d0515003e0118a6509de29c2006c4ef002d001e38b8001803a0002002c5171ade159a000c15d000200a404e400196320014003800105c62492003c2e1000100160028491001a001c00e8286800b003c30a80010c7e00147e681f10ab2033401e801d03de1e6439c881b066a35547d3803b0b623f3410381ff003a156c01080810601003e00280cf042e0002006c005019e3f340f880110c1e002c00087d71f9a00740f782c3001d002e00e8202800b0004014892c8003007401489b50022007410185b10002010c002802b10360cd41a5800b040a09546ba4001803a080c008820d092235d43cf868d003a156c13885b10a72012c47c881b20c2003419a834b209211a400080208023001c0a3400f8976074c0398207058e2224019400d8b2216e427981fc8017074c25d802c8013034c78f848920850006000818e800b00040c04003806a39c2000c0030cae181c32786050c12182c0028015000208a411782330012002c079803916822d0c59f8b2d006202a4096813900d6003c5a58695020612fc6d08b47049a28ec5a4837d0a4d002e32b864f0c1219543058b5b001a2cd2004c60b03dd000600a80050002002c5988b570cae193c30486550c1604cc004400196ee000c2f885ef0456000400c8b6f0aca16243028011021d006632b864f0c0a18241bf838111022dca008c01b002100561878005002a17bc2fa81b303620a7c00840158caa18143058005061e2ddc32b86070bde193c30480a10cde0064004c0f3004d001603980030c9e0b0c00280a1039a0c4c17d82c70011001632b809f000a0784434400585862ddc0398125000617c43028655000a3cc40768089003600940878b6f0aca039c0004005813e2ddc00186570c0e17bc32785f3000a009400a82fd0a2219ac00f40258cae181c2f785f30de6256400fc4d101f62dd200acb3116e2) (ReplayFast.packedGroup 3 0x82c50002001400e867b0006001c6b5800900160354171823703723b04010400b805e0002004c0150015000e00282e30012000400a8003000a007416d8a0b1e62253c008904d002500260008d6b00062364002c001003a0034004904d03de1c5c10680151422001400f8a17009a24ea006c0011ec2000400c8f710002001420b8717003a41340f7820d001e005c4a6800d12910066000801d002a24f40118a20801f0004002801d209a07bc38b820d002a280c00b8936800b007400a801b143200245098005066a0ce440d8a2a800b007400d8a2f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24081 : (runProg 6 (evenMask 217) (s24081,get4 s24081 0) p24081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h88 h96 h100 h111 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24081 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4235 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z899,(R Z5312 u86 86),Z899,Z899⟩,⟨Z2030,(R Z7014 u116 116),Z2030,Z2030⟩,(R u121 Z2963 121)⟩,⟨⟨Z268,Z4730,Z268,Z268⟩,⟨Z1352,(R Z5574 u120 120),Z1352,Z1352⟩,⟨(R Z2241 u111 111),(R (R Z7290 u111 111) u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3318⟩,⟨⟨Z509,Z4884,Z509,Z509⟩,⟨Z1591,Z5831,Z1591,Z1591⟩,⟨Z2426,(R (R Z7764 u28 28) u116 116),Z2426,Z2426⟩,Z3609⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z5028 u78 78),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u100 Z1853 100),Z6650,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2659,Z3824⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4342,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z952 84),(R Z5379 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z2099 57),(R Z7079 u111 111),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),(R Z4775 u86 86),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87)⟩,⟨Z1391,Z5753,Z1391,Z1391⟩,⟨Z2269,(R Z7449 u28 28),Z2269,Z2269⟩,Z3372⟩,⟨⟨Z544,(R (R Z4923 u78 78) u86 86),Z544,Z544⟩,⟨(R u65 Z1689 65),(R Z5860 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2501 u111 111),Z3663⟩,⟨⟨(R u7 Z714 7),(R (R Z5054 u78 78) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u117 Z1900 117),Z6759,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2758 117),Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4570,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,Z5406,Z1082,Z1082⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7178 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4802,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1435 84),Z5778,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2295,(R Z7589 u28 28),Z2295,Z2295⟩,Z3425⟩,⟨⟨(R Z572 u28 28),(R Z4944 u78 78),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1735 u36 36),Z6114,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u121 Z2547 121),Z3715⟩,⟨⟨Z773,(R Z5221 u86 86),Z773,Z773⟩,⟨Z1951,(R Z6847 u28 28),Z1951,Z1951⟩,Z2834,Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4650,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1268 121),Z5480,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2202,(R Z7252 u28 28),Z2202,Z2202⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z469,Z4866,Z469,Z469⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5806,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2386 126),(R Z7736 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3498⟩,⟨⟨Z594,(R Z4974 u78 78),Z594,Z594⟩,⟨(R Z1787 u36 36),(R Z6394 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2619,Z3758⟩,⟨⟨(R u1 Z825 1),(R (R Z5289 u86 86) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1981 7),Z6896,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2939 57),(R Z4062 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4270,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z910,Z5326,Z910,Z910⟩,⟨(R Z2053 u36 36),(R (R Z7034 u111 111) u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R Z4741 u78 78),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R Z1363 u28 28),(R Z5714 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2246,(R Z7358 u28 28),Z2246,Z2246⟩,Z3323⟩,⟨⟨Z518,Z4889,Z518,Z518⟩,⟨(R u96 Z1638 96),(R Z5840 u120 120),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2461,(R Z7791 u111 111),Z2461,Z2461⟩,Z3620⟩,⟨⟨(R u30 Z655 30),(R Z5034 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u100 Z1862 100),(R Z6682 u116 116),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R Z2663 u116 116),Z3828⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4362,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5383,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u121 Z2119 121),Z7103,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z339 7),(R Z4782 u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1422 84),(R Z5758 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2274,(R Z7466 u116 116),Z2274,Z2274⟩,Z3380⟩,⟨⟨Z548,(R (R Z4929 u78 78) u86 86),Z548,Z548⟩,⟨(R u65 Z1698 65),Z5868,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2505 u111 111),Z3675⟩,⟨⟨(R u7 Z722 7),(R Z5194 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u117 Z1909 117),(R Z6783 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R u117 Z2767 117) u125 125),Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4590,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R Z5415 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z7198,Z2177,Z2177⟩,Z3120⟩,⟨⟨(R u65 Z431 65),Z4850,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1440 84),(R Z5786 u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7593 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3433⟩,⟨⟨Z576,(R (R Z4949 u78 78) u120 120),Z576,Z576⟩,⟨(R u100 Z1740 100),Z6142,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2560,Z3722⟩,⟨⟨(R Z782 u32 32),(R (R Z5232 u86 86) u120 120),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1961,(R (R Z6881 u111 111) u116 116),Z1961,Z1961⟩,(R Z2851 u53 53),Z4014⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4670,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u121 Z1276 121),(R Z5496 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,(R Z7256 u28 28),Z2212,Z2212⟩,Z3255⟩,⟨⟨Z481,Z4870,Z481,Z481⟩,⟨Z1566,(R Z5814 u120 120),Z1566,Z1566⟩,⟨Z2402,(R Z7742 u28 28),Z2402,Z2402⟩,Z3505⟩,⟨⟨Z598,(R Z5005 u78 78),Z598,Z598⟩,⟨(R u100 Z1792 100),Z6430,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2626,Z3763⟩,⟨⟨(R u65 Z847 65),(R (R Z5295 u86 86) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),Z6900,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2946 57),(R Z4086 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4286,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,Z5363,Z935,Z935⟩,⟨(R u100 Z2067 100),Z7046,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z305 7),(R Z4745 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1373,Z5736,Z1373,Z1373⟩,⟨Z2254,(R Z7375 u116 116),Z2254,Z2254⟩,Z3339⟩,⟨⟨Z525,(R Z4895 u120 120),Z525,Z525⟩,⟨(R u96 (R u88 Z1652 88) 96),Z5845,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7831 u111 111),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3641⟩,⟨⟨Z663,(R Z5040 u78 78),Z663,Z663⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z6710 u116 116),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2671,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4390,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z5389,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u121 Z2126 121),(R Z7132 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z389 1),Z4789,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1426 96),(R Z5765 u120 120),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u100 Z2279 100),(R Z7522 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3386⟩,⟨⟨Z555,(R (R (R Z4934 u78 78) u86 86) u120 120),Z555,Z555⟩,⟨(R u65 Z1704 65),(R Z5990 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2515 57),Z3691⟩,⟨⟨(R u71 Z736 71),(R Z5200 u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1924,Z6811,Z1924,Z1924⟩,(R u126 (R u117 Z2803 117) 126),Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4610 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),Z5466,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2186,(R Z7213 u116 116),Z2186,Z2186⟩,(R u126 Z3201 126)⟩,⟨⟨Z452,(R Z4856 u120 120),Z452,Z452⟩,⟨Z1485,Z5794,Z1485,Z1485⟩,⟨(R (R Z2342 u111 111) u125 125),Z7614,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3443⟩,⟨⟨Z581,(R Z4956 u78 78),Z581,Z581⟩,⟨(R u100 Z1749 100),(R Z6226 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R Z2584 u58 58),Z3733⟩,⟨⟨(R u96 Z794 96),(R Z5268 u86 86),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1968,Z6887,Z1968,Z1968⟩,Z2868,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4687,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1288,Z5502,Z1288,Z1288⟩,⟨Z2223,Z7264,Z2223,Z2223⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R Z488 u78 78),Z4875,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1577 u32 32),Z5818,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2409,(R (R Z7751 u28 28) u111 111),Z2409,Z2409⟩,Z3524⟩,⟨⟨Z621,(R Z5015 u78 78),Z621,Z621⟩,⟨(R u100 Z1797 100),(R Z6550 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2634,Z3780⟩,⟨⟨Z864,(R (R Z5300 u86 86) u120 120),Z864,Z864⟩,⟨(R u7 Z1996 7),(R Z6936 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2951 121),(R Z4102 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4310,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),Z5373,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 Z2089 57),(R Z7058 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z317 7),(R Z4750 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1386,Z5742,Z1386,Z1386⟩,⟨(R Z2264 u36 36),Z7416,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3353⟩,⟨⟨Z535,(R Z4902 u120 120),Z535,Z535⟩,⟨(R u1 Z1666 1),Z5852,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2491,(R (R Z7852 u111 111) u116 116),Z2491,Z2491⟩,Z3647⟩,⟨⟨Z705,(R Z5045 u78 78),Z705,Z705⟩,⟨Z1893,Z6744,Z1893,Z1893⟩,(R u117 Z2748 117),Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4546,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,(R Z5400 u120 120),Z1044,Z1044⟩,⟨Z2151,(R Z7136 u28 28),Z2151,Z2151⟩,Z3071⟩,⟨⟨(R u65 Z415 65),Z4794,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5772,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u100 Z2285 100),(R Z7530 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3415⟩,⟨⟨Z564,(R Z4938 u78 78),Z564,Z564⟩,⟨Z1729,Z6030,Z1729,Z1729⟩,(R u121 (R u117 Z2538 117) 121),Z3708⟩,⟨⟨(R u71 Z748 71),(R (R Z5205 u86 86) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1937,(R Z6841 u28 28),Z1937,Z1937⟩,Z2830,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4630,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1244 57),Z5471,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2194,Z7223,Z2194,Z2194⟩,(R u126 Z3207 126)⟩,⟨⟨Z460,Z4861,Z460,Z460⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5799 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z7631 u111 111),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3471⟩,⟨⟨Z588,(R Z4969 u78 78),Z588,Z588⟩,⟨(R u100 Z1754 100),(R Z6338 u111 111),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2610 u116 116),Z3750⟩,⟨⟨(R u1 Z817 1),(R Z5276 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1973,Z6892,Z1973,Z1973⟩,(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R Z4055 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4706,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1336 u94 94),Z5549,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2237 u111 111),(R Z7276 u116 116),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z492 u78 78),(R Z4880 u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u96 Z1583 96),(R Z5825 u120 120),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2418,(R (R Z7757 u28 28) u116 116),Z2418,Z2418⟩,Z3572⟩,⟨⟨Z644,(R Z5020 u78 78),Z644,Z644⟩,⟨(R u100 Z1846 100),(R Z6566 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2655,Z3795⟩,⟨⟨(R Z887 u20 20),(R Z5305 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2013 71),(R Z6996 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2956 121),(R Z4118 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4246 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z904 84),Z5317,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2044,(R Z7024 u111 111),Z2044,Z2044⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z269,(R (R Z4734 u78 78) u86 86),Z269,Z269⟩,⟨Z1355,Z5575,Z1355,Z1355⟩,⟨Z2242,(R Z7292 u116 116),Z2242,Z2242⟩,Z3319⟩,⟨⟨Z512,(R Z4886 u120 120),Z512,Z512⟩,⟨Z1592,(R Z5836 u120 120),Z1592,Z1592⟩,⟨Z2427,(R (R (R Z7766 u28 28) u111 111) u116 116),Z2427,Z2427⟩,Z3610⟩,⟨⟨(R Z651 u69 69),(R Z5029 u78 78),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u100 Z1855 100),(R Z6662 u111 111),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R Z2660 u116 116),Z3825⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4346,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z969 u87 87),Z5380,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u121 Z2112 121),(R Z7085 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z335 7),(R Z4776 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1392,Z5754,Z1392,Z1392⟩,⟨(R u100 Z2270 100),(R (R Z7450 u28 28) u111 111),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3373⟩,⟨⟨Z545,(R (R Z4926 u78 78) u86 86),Z545,Z545⟩,⟨(R u65 Z1692 65),(R Z5861 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2502 u111 111),Z3665⟩,⟨⟨(R u7 Z716 7),(R (R Z5055 u78 78) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1902,Z6760,Z1902,Z1902⟩,(R u117 Z2761 117),Z3864⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4578 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1093 30),Z5407,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2166,Z7179,Z2166,Z2166⟩,Z3107⟩,⟨⟨(R u65 Z427 65),Z4816,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5780 u120 120),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2310,(R Z7590 u28 28),Z2310,Z2310⟩,Z3427⟩,⟨⟨Z573,(R Z4945 u78 78),Z573,Z573⟩,⟨(R Z1736 u36 36),Z6118,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u121 Z2548 121),Z3716⟩,⟨⟨Z776,(R Z5225 u86 86),Z776,Z776⟩,⟨Z1954,(R Z6861 u116 116),Z1954,Z1954⟩,Z2842,Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4654,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1270 121),Z5486,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2204,(R Z7253 u28 28),Z2204,Z2204⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z470,Z4867,Z470,Z470⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5808 u120 120),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 Z2388 126),(R Z7737 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3500⟩,⟨⟨Z595,(R (R Z4976 u78 78) u120 120),Z595,Z595⟩,⟨(R Z1788 u36 36),Z6398,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2620,Z3759⟩,⟨⟨(R u1 Z827 1),(R Z5290 u86 86),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1984 7),Z6897,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2940 57),(R Z4066 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4274,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z915 u86 86),Z5330,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2055 u36 36),Z7038,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),(R Z4742 u78 78),(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨(R Z1364 u28 28),Z5715,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2248,(R (R Z7359 u28 28) u111 111),Z2248,Z2248⟩,Z3326⟩,⟨⟨Z519,(R Z4891 u120 120),Z519,Z519⟩,⟨(R u96 (R u88 Z1640 88) 96),Z5841,(R u96 (R u88 Z1640 88) 96),(R u96 (R u88 Z1640 88) 96)⟩,⟨Z2463,(R Z7812 u111 111),Z2463,Z2463⟩,Z3632⟩,⟨⟨Z657,(R Z5036 u78 78),Z657,Z657⟩,⟨(R (R u100 Z1865 100) u116 116),Z6686,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R Z2664 u116 116),Z3829⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4366,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5384,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u121 Z2121 121),(R Z7104 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z341 7),(R Z4783 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1423,Z5759,Z1423,Z1423⟩,⟨Z2275,(R Z7483 u111 111),Z2275,Z2275⟩,Z3382⟩,⟨⟨Z550,(R (R Z4930 u78 78) u86 86),Z550,Z550⟩,⟨(R u65 Z1700 65),(R Z5872 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2506,Z3677⟩,⟨⟨(R u7 Z723 7),(R Z5197 u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u117 Z1911 117),Z6789,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R u117 Z2769 117) u125 125),Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4594,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),Z5417,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2180,(R Z7199 u111 111),Z2180,Z2180⟩,(R Z3121 u116 116)⟩,⟨⟨Z436,Z4851,Z436,Z436⟩,⟨Z1447,Z5790,Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7594 u28 28) u111 111),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3437⟩,⟨⟨Z577,(R Z4950 u78 78),Z577,Z577⟩,⟨(R u100 Z1741 100),Z6154,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2576,Z3725⟩,⟨⟨(R Z783 u32 32),(R Z5233 u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1962,Z6884,Z1962,Z1962⟩,(R u117 Z2862 117),Z4022⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4674,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u121 Z1277 121),Z5498,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2213,Z7258,Z2213,Z2213⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨Z482,Z4871,Z482,Z482⟩,⟨Z1571,(R Z5815 u120 120),Z1571,Z1571⟩,⟨Z2404,(R Z7743 u28 28),Z2404,Z2404⟩,Z3506⟩,⟨⟨Z599,(R (R Z5009 u78 78) u120 120),Z599,Z599⟩,⟨(R u100 Z1793 100),(R Z6442 u116 116),(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2629,Z3775⟩,⟨⟨(R u65 Z849 65),(R Z5296 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),Z6901,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2947 57),(R Z4094 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4294,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),Z5364,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2080 u72 72) u120 120),Z7049,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z306 7),(R Z4746 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1375,Z5738,Z1375,Z1375⟩,⟨Z2255,(R Z7392 u111 111),Z2255,Z2255⟩,Z3341⟩,⟨⟨Z526,Z4896,Z526,Z526⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5846,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7840 u111 111) u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3642⟩,⟨⟨(R u30 Z664 30),(R Z5041 u78 78),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R u100 Z1869 100) u116 116),Z6713,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z2677,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4394,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5390,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u121 Z2128 121),(R Z7133 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z392 1),Z4790,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1427 96),Z5766,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2281,(R Z7527 u28 28),Z2281,Z2281⟩,Z3388⟩,⟨⟨Z557,(R (R Z4935 u78 78) u86 86),Z557,Z557⟩,⟨Z1706,(R Z6018 u111 111),Z1706,Z1706⟩,(R u57 Z2516 57),Z3692⟩,⟨⟨(R u71 Z739 71),(R Z5201 u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1925,(R Z6815 u111 111),Z1925,Z1925⟩,(R u126 (R u117 Z2806 117) 126),Z3885⟩⟩,⟨⟨⟨Z88,Z4614,Z88,Z88⟩,⟨(R Z1151 u24 24),Z5467,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2187,(R Z7217 u28 28),Z2187,Z2187⟩,(R u126 Z3202 126)⟩,⟨⟨Z453,Z4857,Z453,Z453⟩,⟨Z1487,Z5795,Z1487,Z1487⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z7615 u111 111),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3446⟩,⟨⟨Z583,(R Z4957 u78 78),Z583,Z583⟩,⟨(R u100 Z1750 100),(R Z6282 u111 111),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R Z2586 u54 54) u58 58),Z3735⟩,⟨⟨(R u96 Z803 96),(R Z5272 u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1969,Z6888,Z1969,Z1969⟩,(R (R Z2876 u87 87) u120 120),Z4042⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4690,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u30 Z1305 30),(R Z5507 u120 120),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2224,Z7273,Z2224,Z2224⟩,(R u126 Z3291 126)⟩,⟨⟨(R Z489 u78 78),Z4876,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1579,(R Z5820 u120 120),Z1579,Z1579⟩,⟨Z2411,(R (R Z7752 u28 28) u116 116),Z2411,Z2411⟩,Z3528⟩,⟨⟨Z623,(R Z5016 u78 78),Z623,Z623⟩,⟨(R u100 Z1799 100),(R Z6554 u28 28),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2635,Z3782⟩,⟨⟨Z871,(R Z5301 u86 86),Z871,Z871⟩,⟨(R u7 Z1997 7),(R Z6961 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2952 121),(R Z4103 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4314,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,Z5374,Z943,Z943⟩,⟨(R u57 Z2091 57),Z7069,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z327 71),(R Z4768 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1388,(R Z5744 u120 120),Z1388,Z1388⟩,⟨(R Z2266 u36 36),(R Z7444 u28 28),(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3355⟩,⟨⟨Z540,Z4903,Z540,Z540⟩,⟨(R u1 Z1672 1),(R Z5854 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2493,Z3649⟩,⟨⟨(R u7 Z707 7),(R Z5046 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1894 u53 53),(R Z6745 u111 111),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u117 Z2752 117),Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4554,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1049 u53 53),Z5402,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7141,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4796 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1432 96),Z5774,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u100 Z2286 100),(R Z7562 u116 116),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3420⟩,⟨⟨Z568,(R Z4941 u78 78),Z568,Z568⟩,⟨Z1731,(R Z6090 u111 111),Z1731,Z1731⟩,(R u121 Z2541 121),Z3710⟩,⟨⟨(R Z754 u111 111),(R Z5206 u86 86),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6844 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2831,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4638 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),Z5472,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,(R Z7224 u111 111),Z2196,Z2196⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z461,Z4862,Z461,Z461⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5800,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2377 126),(R Z7648 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3472⟩,⟨⟨Z590,(R Z4970 u78 78),Z590,Z590⟩,⟨Z1763,(R Z6342 u116 116),Z1763,Z1763⟩,(R Z2612 u116 116),Z3753⟩,⟨⟨(R u1 Z819 1),(R Z5277 u86 86),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1974,Z6893,Z1974,Z1974⟩,(R (R (R Z2902 u24 24) u54 54) u64 64),(R Z4057 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4722 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1337 u94 94),Z5550,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2238 u111 111),(R Z7285 u116 116),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z496,Z4881,Z496,Z496⟩,⟨(R u96 Z1585 96),Z5827,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2422,(R (R Z7761 u28 28) u116 116),Z2422,Z2422⟩,Z3574⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z5022 u78 78),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R u100 Z1848 100),(R Z6622 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2656,Z3799⟩,⟨⟨(R Z888 u20 20),(R Z5306 u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u71 Z2016 71),(R Z6997 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2957 121),(R Z4190 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4254,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z905 84),Z5321,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2045,(R Z7031 u111 111),Z2045,Z2045⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z270,(R Z4735 u78 78),Z270,Z270⟩,⟨Z1358,(R Z5584 u120 120),Z1358,Z1358⟩,⟨Z2243,(R Z7305 u116 116),Z2243,Z2243⟩,Z3321⟩,⟨⟨Z514,Z4887,Z514,Z514⟩,⟨(R Z1605 u87 87),Z5837,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2454,(R (R Z7767 u28 28) u111 111),Z2454,Z2454⟩,Z3611⟩,⟨⟨Z653,(R Z5031 u78 78),Z653,Z653⟩,⟨(R u100 Z1857 100),(R Z6666 u116 116),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2661 u116 116),Z3826⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4350,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z5381,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u121 Z2115 121),(R Z7097 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z336 7),(R Z4778 u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1393,Z5755,Z1393,Z1393⟩,⟨Z2272,(R (R Z7451 u28 28) u116 116),Z2272,Z2272⟩,Z3375⟩,⟨⟨Z546,(R (R Z4927 u78 78) u86 86),Z546,Z546⟩,⟨(R u65 Z1694 65),Z5862,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2503 u111 111),Z3670⟩,⟨⟨(R u7 Z719 7),(R Z5056 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u117 Z1903 117),(R Z6761 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2764 117),Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4582,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1099 u24 24) u54 54),(R Z5409 u120 120),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨Z2171,(R Z7185 u111 111),Z2171,Z2171⟩,(R Z3118 u116 116)⟩,⟨⟨(R u65 Z428 65),Z4817,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5781,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7591 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3428⟩,⟨⟨Z574,(R Z4946 u78 78),Z574,Z574⟩,⟨(R Z1738 u36 36),(R Z6130 u28 28),(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u121 (R u117 Z2550 117) 121),Z3718⟩,⟨⟨(R Z779 u32 32),(R Z5229 u86 86),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1955,(R Z6866 u111 111),Z1955,Z1955⟩,Z2843,Z3994⟩⟩,⟨⟨⟨Z141,(R Z4662 u120 120),Z141,Z141⟩,⟨(R u121 Z1271 121),Z5489,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,(R (R Z7254 u28 28) u111 111),Z2207,Z2207⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z476,Z4868,Z476,Z476⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5809,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2391 126),(R (R Z7738 u28 28) u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3501⟩,⟨⟨Z596,(R Z4977 u78 78),Z596,Z596⟩,⟨(R Z1790 u36 36),(R Z6410 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2623,Z3760⟩,⟨⟨(R u65 Z843 65),(R Z5291 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),(R Z6898 u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2941 57),(R Z4078 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4278,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z5333,Z917,Z917⟩,⟨(R u100 Z2057 100),Z7040,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3018⟩,⟨⟨(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86),(R Z4743 u78 78),(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86),(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86)⟩,⟨(R Z1365 u28 28),Z5732,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2249,(R (R Z7360 u28 28) u116 116),Z2249,Z2249⟩,Z3335⟩,⟨⟨Z522,Z4892,Z522,Z522⟩,⟨(R u96 (R u88 Z1641 88) 96),Z5842,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨Z2472,(R Z7827 u111 111),Z2472,Z2472⟩,Z3633⟩,⟨⟨(R u30 Z658 30),(R Z5037 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u100 Z1866 100),(R Z6694 u116 116),(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2667,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4382,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),Z5385,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 Z2123 121),(R Z7128 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z343 7),Z4785,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1424,Z5760,Z1424,Z1424⟩,⟨(R u100 Z2276 100),(R (R Z7486 u111 111) u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3384⟩,⟨⟨Z551,(R (R Z4931 u78 78) u86 86),Z551,Z551⟩,⟨(R u65 Z1701 65),Z5958,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2507,Z3689⟩,⟨⟨(R u7 Z725 7),(R Z5198 u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u117 Z1914 117),(R Z6790 u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R u117 Z2770 117) u125 125),Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4598,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),Z5464,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2183,(R Z7200 u116 116),Z2183,Z2183⟩,(R Z3123 u116 116)⟩,⟨⟨Z440,Z4852,Z440,Z440⟩,⟨(R u30 Z1450 30),Z5791,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2321 u61 61),(R (R Z7595 u28 28) u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3439⟩,⟨⟨Z578,(R Z4951 u78 78),Z578,Z578⟩,⟨Z1743,(R Z6162 u116 116),Z1743,Z1743⟩,(R (R Z2581 u54 54) u58 58),Z3729⟩,⟨⟨(R u96 Z790 96),(R (R Z5265 u86 86) u120 120),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1963,Z6885,Z1963,Z1963⟩,(R u117 Z2863 117),Z4026⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4682 u120 120),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u121 Z1279 121),(R Z5500 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,(R Z7262 u111 111),Z2217,Z2217⟩,(R Z3259 u125 125)⟩,⟨⟨Z486,(R Z4873 u120 120),Z486,Z486⟩,⟨Z1572,Z5816,Z1572,Z1572⟩,⟨Z2406,(R Z7749 u28 28),Z2406,Z2406⟩,Z3517⟩,⟨⟨Z609,(R Z5013 u78 78),Z609,Z609⟩,⟨(R u100 Z1794 100),Z6446,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2630,Z3776⟩,⟨⟨(R u65 Z854 65),(R Z5297 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),(R Z6907 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4095 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4302 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R Z5370 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2083,(R Z7050 u111 111),Z2083,Z2083⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z309 7),(R (R Z4748 u78 78) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1379,(R Z5740 u120 120),Z1379,Z1379⟩,⟨Z2258,(R (R Z7395 u111 111) u116 116),Z2258,Z2258⟩,Z3351⟩,⟨⟨Z529,Z4897,Z529,Z529⟩,⟨Z1659,(R Z5850 u120 120),Z1659,Z1659⟩,⟨(R Z2479 u64 64),(R (R Z7846 u111 111) u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3644⟩,⟨⟨(R u30 Z666 30),(R Z5042 u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6714,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R (R Z2691 u20 20) u36 36),Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4414,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5396,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2136,(R (R Z7134 u28 28) u111 111),Z2136,Z2136⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z398 1),Z4791,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1428 84),Z5768,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u100 Z2282 100),(R (R Z7528 u28 28) u111 111),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3390⟩,⟨⟨Z559,(R (R Z4936 u78 78) u86 86),Z559,Z559⟩,⟨Z1712,(R Z6022 u116 116),Z1712,Z1712⟩,(R u57 Z2521 57),Z3696⟩,⟨⟨(R u71 Z742 71),(R Z5202 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1928,(R Z6839 u28 28),Z1928,Z1928⟩,(R u126 Z2815 126),(R Z3899 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4618,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1235,Z5468,Z1235,Z1235⟩,⟨Z2188,Z7218,Z2188,Z2188⟩,(R u126 Z3204 126)⟩,⟨⟨Z456,Z4859,Z456,Z456⟩,⟨(R (R Z1495 u94 94) u125 125),Z5796,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z7627 u111 111),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3449⟩,⟨⟨Z585,(R Z4959 u78 78),Z585,Z585⟩,⟨(R u100 Z1752 100),Z6298,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R Z2607 u116 116),Z3737⟩,⟨⟨(R (R Z806 u72 72) u78 78),(R (R Z5274 u86 86) u120 120),(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨Z1971,Z6889,Z1971,Z1971⟩,Z2884,Z4046⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4698 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5542,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2235,Z7274,Z2235,Z2235⟩,(R u126 Z3293 126)⟩,⟨⟨Z490,Z4877,Z490,Z490⟩,⟨(R u96 Z1580 96),Z5821,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2412,(R Z7753 u28 28),Z2412,Z2412⟩,Z3538⟩,⟨⟨Z625,(R (R Z5018 u78 78) u120 120),Z625,Z625⟩,⟨Z1817,(R (R Z6558 u28 28) u111 111),Z1817,Z1817⟩,Z2651,Z3784⟩,⟨⟨Z873,(R Z5302 u86 86),Z873,Z873⟩,⟨(R u71 Z2007 71),(R Z6993 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2953 121),(R (R Z4110 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4334,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z945 84),Z5376,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u57 Z2093 57),(R Z7072 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z329 71),(R Z4770 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1389,Z5745,Z1389,Z1389⟩,⟨(R Z2267 u36 36),(R Z7445 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3357⟩,⟨⟨Z541,(R (R Z4921 u78 78) u86 86),Z541,Z541⟩,⟨(R u1 Z1674 1),Z5855,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2495,Z3651⟩,⟨⟨(R u7 Z710 7),(R (R Z5048 u78 78) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1897 u53 53),(R Z6754 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u117 Z2755 117),Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4562,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1067 117),Z5403,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7155 u111 111),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z421 65),Z4797,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1433 96),(R Z5776 u120 120),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u100 Z2288 100),(R Z7568 u28 28),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3422⟩,⟨⟨(R Z569 u28 28),(R Z4942 u78 78),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1733 u36 36),Z6102,(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u121 Z2542 121),Z3712⟩,⟨⟨Z758,(R Z5207 u86 86),Z758,Z758⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z6845 u28 28) u111 111),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2832,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4642,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1251 57),Z5474,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2198,(R Z7249 u28 28),Z2198,Z2198⟩,Z3211⟩,⟨⟨Z462,Z4863,Z462,Z462⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5804 u120 120),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2380 126),(R (R Z7650 u28 28) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3491⟩,⟨⟨Z591,(R Z4972 u78 78),Z591,Z591⟩,⟨Z1765,Z6350,Z1765,Z1765⟩,Z2613,Z3754⟩,⟨⟨(R u1 Z821 1),(R Z5283 u86 86),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1976,Z6894,Z1976,Z1976⟩,(R (R Z2903 u24 24) u64 64),(R Z4058 u78 78)⟩⟩,⟨⟨⟨Z247,(R Z4723 u120 120),Z247,Z247⟩,⟨(R Z1340 u94 94),Z5554,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2239,(R Z7287 u111 111),Z2239,Z2239⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z499,Z4882,Z499,Z499⟩,⟨(R u96 Z1586 96),(R Z5829 u120 120),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2423,(R Z7762 u28 28),Z2423,Z2423⟩,Z3579⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z5023 u78 78),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u100 Z1849 100),(R Z6642 u111 111),(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2657,Z3822⟩,⟨⟨(R u84 Z892 84),(R (R Z5310 u86 86) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2019 71),(R (R Z6998 u28 28) u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2961 121),(R Z4191 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4258,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z906 84),(R Z5324 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z2052 u36 36),(R Z7032 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86),(R Z4737 u78 78),(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86),(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86)⟩,⟨(R Z1362 u28 28),Z5711,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2245,(R Z7322 u28 28),Z2245,Z2245⟩,Z3322⟩,⟨⟨Z515,Z4888,Z515,Z515⟩,⟨(R u96 (R u88 Z1637 88) 96),Z5838,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨Z2459,(R (R Z7768 u28 28) u116 116),Z2459,Z2459⟩,Z3613⟩,⟨⟨Z654,(R (R Z5033 u78 78) u120 120),Z654,Z654⟩,⟨(R u100 Z1859 100),(R Z6678 u111 111),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R Z2662 u116 116),Z3827⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4358 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),Z5382,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2117 121),Z7100,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z338 7),(R Z4779 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1421 96),Z5756,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u100 Z2273 100),(R Z7452 u28 28),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3378⟩,⟨⟨Z547,(R (R Z4928 u78 78) u86 86),Z547,Z547⟩,⟨(R u65 Z1695 65),(R Z5867 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2504 u111 111),Z3672⟩,⟨⟨(R u7 Z720 7),(R Z5193 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u117 Z1905 117),(R Z6762 u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R u117 Z2766 117) u125 125),Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4586,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),Z5410,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2175,(R Z7192 u28 28),Z2175,Z2175⟩,(R Z3119 u116 116)⟩,⟨⟨(R u65 Z430 65),Z4824,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1439 96),Z5782,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7592 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3430⟩,⟨⟨Z575,(R Z4947 u78 78),Z575,Z575⟩,⟨(R u100 Z1739 100),Z6134,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u121 (R u117 Z2551 117) 121),Z3719⟩,⟨⟨Z780,(R Z5230 u86 86),Z780,Z780⟩,⟨Z1957,(R Z6878 u111 111),Z1957,Z1957⟩,Z2850,Z4010⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4666,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u121 Z1274 121),Z5494,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2210,(R (R Z7255 u28 28) u116 116),Z2210,Z2210⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z480,Z4869,Z480,Z480⟩,⟨Z1553,Z5810,Z1553,Z1553⟩,⟨(R Z2396 u78 78),(R (R Z7739 u28 28) u116 116),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3503⟩,⟨⟨Z597,(R Z4978 u78 78),Z597,Z597⟩,⟨Z1791,Z6422,Z1791,Z1791⟩,Z2625,Z3762⟩,⟨⟨(R u65 Z845 65),(R Z5292 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),(R Z6899 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2945 57),(R Z4082 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4282,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,(R Z5337 u120 120),Z932,Z932⟩,⟨(R u100 Z2061 100),(R Z7043 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u57 Z3019 57)⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R Z4744 u78 78),(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨(R Z1366 u28 28),(R Z5735 u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2252,(R Z7367 u111 111),Z2252,Z2252⟩,Z3337⟩,⟨⟨Z523,Z4893,Z523,Z523⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5844 u120 120),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7830 u111 111) u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3635⟩,⟨⟨(R u30 Z660 30),(R (R Z5039 u78 78) u120 120),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6698,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2668,Z3831⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4386,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5387 u120 120),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u121 Z2125 121),(R Z7131 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3057 121)⟩,⟨⟨Z387,Z4788,Z387,Z387⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5763,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u100 Z2277 100),(R Z7491 u28 28),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3385⟩,⟨⟨Z553,(R (R Z4932 u78 78) u86 86),Z553,Z553⟩,⟨(R u65 Z1703 65),Z5978,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2509 57),Z3690⟩,⟨⟨(R u71 Z733 71),(R Z5199 u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1919 u69 69),(R Z6808 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R u117 Z2771 117) u125 125),Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4602,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),Z5465,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2185,(R Z7205 u28 28),Z2185,Z2185⟩,(R u126 Z3200 126)⟩,⟨⟨Z450,Z4853,Z450,Z450⟩,⟨Z1461,(R Z5793 u120 120),Z1461,Z1461⟩,⟨Z2330,(R Z7596 u28 28),Z2330,Z2330⟩,Z3441⟩,⟨⟨Z579,(R Z4952 u78 78),Z579,Z579⟩,⟨Z1746,(R Z6194 u28 28),Z1746,Z1746⟩,(R (R Z2582 u54 54) u58 58),Z3732⟩,⟨⟨Z791,(R Z5267 u86 86),Z791,Z791⟩,⟨Z1965,Z6886,Z1965,Z1965⟩,(R u117 Z2865 117),Z4030⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4686,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u121 Z1280 121),Z5501,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,(R Z7263 u116 116),Z2219,Z2219⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨(R Z487 u78 78),Z4874,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1574 u32 32),Z5817,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2407,(R Z7750 u28 28),Z2407,Z2407⟩,Z3519⟩,⟨⟨Z620,(R Z5014 u78 78),Z620,Z620⟩,⟨(R u100 Z1796 100),(R Z6542 u28 28),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2632,Z3778⟩,⟨⟨(R u65 Z856 65),(R Z5298 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),Z6920,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2949 121),(R Z4098 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4306,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z941 u20 20),Z5372,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u57 Z2086 57),(R Z7051 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z316 7),(R Z4749 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1384,Z5741,Z1384,Z1384⟩,⟨Z2261,(R Z7413 u28 28),Z2261,Z2261⟩,Z3352⟩,⟨⟨Z531,(R Z4901 u120 120),Z531,Z531⟩,⟨(R u1 Z1663 1),(R Z5851 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7850 u111 111),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3645⟩,⟨⟨(R u30 Z669 30),(R (R Z5044 u78 78) u120 120),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1871,(R Z6738 u28 28),Z1871,Z1871⟩,(R (R Z2692 u20 20) u36 36),Z3858⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4418,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z5397,Z1023,Z1023⟩,⟨Z2145,(R (R Z7135 u28 28) u116 116),Z2145,Z2145⟩,Z3069⟩,⟨⟨(R u1 Z402 1),Z4793,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1429 84),Z5769,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u100 Z2283 100),(R (R Z7529 u28 28) u116 116),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3413⟩,⟨⟨Z561,(R Z4937 u78 78),Z561,Z561⟩,⟨Z1720,Z6026,Z1720,Z1720⟩,(R u121 Z2535 121),Z3707⟩,⟨⟨(R u71 Z745 71),(R Z5203 u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1931,(R Z6840 u28 28),Z1931,Z1931⟩,Z2825,Z3911⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4622,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5470 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z7220,Z2189,Z2189⟩,(R u126 Z3205 126)⟩,⟨⟨Z459,Z4860,Z459,Z459⟩,⟨(R (R Z1496 u94 94) u125 125),Z5797,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2346 u125 125),(R (R Z7630 u111 111) u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3469⟩,⟨⟨Z587,(R Z4965 u78 78),Z587,Z587⟩,⟨(R u100 Z1753 100),(R Z6310 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2608 u116 116),Z3738⟩,⟨⟨(R u1 Z814 1),(R Z5275 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1972,(R Z6891 u28 28),Z1972,Z1972⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4054 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4702,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1322,(R Z5548 u120 120),Z1322,Z1322⟩,⟨(R Z2236 u111 111),(R Z7275 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u126 (R u96 Z3294 96) 126)⟩,⟨⟨(R Z491 u78 78),Z4878,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u96 Z1582 96),Z5823,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2413,(R Z7754 u28 28),Z2413,Z2413⟩,Z3564⟩,⟨⟨Z641,(R Z5019 u78 78),Z641,Z641⟩,⟨(R u100 Z1845 100),(R (R Z6562 u28 28) u116 116),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2652,Z3789⟩,⟨⟨Z882,(R (R Z5304 u86 86) u120 120),Z882,Z882⟩,⟨(R u71 Z2010 71),(R Z6995 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2955 121),(R Z4114 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4338,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z947 84),Z5377,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u57 Z2095 57),Z7078,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z331 71),(R Z4774 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1390,(R Z5750 u120 120),Z1390,Z1390⟩,⟨(R Z2268 u36 36),(R Z7446 u28 28),(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3359⟩,⟨⟨Z543,(R (R Z4922 u78 78) u86 86),Z543,Z543⟩,⟨(R u1 Z1675 1),Z5856,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2498,Z3661⟩,⟨⟨(R u7 Z713 7),(R Z5049 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1899,Z6756,Z1899,Z1899⟩,(R u117 Z2757 117),Z3862⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u87 87),(R Z5405 u120 120),(R (R (R Z1070 u69 69) u86 86) u87 87),(R (R (R Z1070 u69 69) u86 86) u87 87)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7167 u111 111),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4798,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1434 84),Z5777,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2291,(R Z7588 u28 28),Z2291,Z2291⟩,Z3424⟩,⟨⟨(R Z571 u28 28),(R Z4943 u78 78),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1734 u36 36),Z6110,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u121 (R u117 Z2544 117) 121),Z3713⟩,⟨⟨Z771,(R Z5220 u86 86),Z771,Z771⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6846 u28 28) u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2833,(R Z3982 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4646,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1265 121),Z5476,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2200,(R Z7250 u28 28),Z2200,Z2200⟩,Z3231⟩,⟨⟨Z465,(R Z4865 u120 120),Z465,Z465⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5805,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2382 126),(R Z7734 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3495⟩,⟨⟨Z593,(R Z4973 u78 78),Z593,Z593⟩,⟨Z1779,(R Z6390 u111 111),Z1779,Z1779⟩,Z2617,Z3756⟩,⟨⟨(R u1 Z823 1),(R Z5284 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,Z6895,Z1977,Z1977⟩,(R (R (R Z2904 u24 24) u54 54) u64 64),(R Z4059 u78 78)⟩⟩,⟨⟨⟨Z267,(R Z4726 u120 120),Z267,Z267⟩,⟨Z1341,Z5572,Z1341,Z1341⟩,⟨(R Z2240 u111 111),(R Z7288 u116 116),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3317⟩,⟨⟨Z503,Z4883,Z503,Z503⟩,⟨(R u96 Z1589 96),Z5830,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2425,(R (R Z7763 u28 28) u111 111),Z2425,Z2425⟩,Z3608⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z5024 u78 78),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R u100 Z1851 100),(R Z6646 u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2658,Z3823⟩,⟨⟨(R u84 Z894 84),(R (R Z5311 u86 86) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2022 71),(R (R Z6999 u28 28) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2962 121),(R Z4194 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24081 ok24081)
