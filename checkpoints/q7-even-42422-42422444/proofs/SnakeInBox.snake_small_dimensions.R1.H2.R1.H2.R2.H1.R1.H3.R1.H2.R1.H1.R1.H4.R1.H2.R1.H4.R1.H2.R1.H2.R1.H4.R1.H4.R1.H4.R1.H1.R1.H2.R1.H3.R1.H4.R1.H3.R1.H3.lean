import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s40661 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7584211025) (lf 7969741122048971030554) (lf 90117)) (node (lf 8043618172539944263818) (lf 810740300963545128) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 135801968320663) (lf 7822230227550390878248) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775721031) (lf 8486484176279750525014) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 92919001391241) (lf 3260675) (lf 7674638259462424887334) (lf 92919001391241)) (node (lf 1008894837821472912) (lf 1053944576715079738) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1144019321196232862) (lf 8855464068462118993960) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1794139) (lf 7674521149379438624776) (lf 1794139) (lf 1794139))) (node (node (lf 10805715085) (lf 3309873) (lf 7969930297422576746566) (lf 10805715085)) (node (lf 3288670247) (lf 6641584554839210524696) (lf 3288670247) (lf 3288670247)) (node (lf 14027382921) (lf 8633895980591412068404) (lf 14027382921) (lf 14027382921)) (node (lf 123709622460577) (lf 7969732107153134878732) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 118207768879251) (lf 3457383) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 9150611964845915668504) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 9150503894947532996662) (lf 14027448519) (lf 14027448519)) (node (lf 2040049) (lf 8781587009179482718228) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1204359) (lf 1859795) (lf 7969885237237047148570) (lf 1204359)) (node (lf 10537361557) (lf 1080956278874701864) (lf 10537361557) (lf 10537361557)) (node (lf 434201) (lf 8412535045109425029160) (lf 434201) (lf 434201)) (node (lf 135804250415255) (lf 8855464095949909688410) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 80999653353768227677749252) (lf 3162383) (lf 8781505956480817807402) (lf 80999653353768227677749252)) (node (lf 1351717) (lf 1144030862645379156) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 7822239236948668891180) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 7674593206973476683784) (lf 1826911) (lf 1826911))) (node (node (lf 10134659219) (lf 3195205) (lf 10134659219) (lf 10134659219)) (node (lf 11342749833) (lf 8412490000317058220056) (lf 11342749833) (lf 11342749833)) (node (lf 58829979623499) (lf 8633995059783214399540) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772442819) (lf 5682272796012252938260) (lf 15772442819) (lf 15772442819))) (node (node (lf 18143619768329) (lf 3408249) (lf 18143619768329) (lf 18143619768329)) (node (lf 91882494582086001678942224) (lf 8855211860285916020764) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396716473473078771728) (lf 8855473083357955145782) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 130857656139978) (lf 7969714098252183502870) (lf 130857656139978) (lf 130857656139978)))) (node (node (node (lf 2483134469) (lf 16712130791) (lf 7305703374689027883040) (lf 2483134469)) (node (lf 10805829783) (lf 918833289090400308) (lf 10805829783) (lf 10805829783)) (node (lf 12550824107) (lf 8412634124301227360296) (lf 12550824107) (lf 12550824107)) (node (lf 66526426882133) (lf 9372063005305799114848) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 385031) (lf 3244315) (lf 7969876242132420296752) (lf 385031)) (node (lf 8412526040113757855906) (lf 1117012563415990362) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377182403) (lf 8634031084182186917932) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202833862875) (lf 5903624713299868942348) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 46732801155093) (lf 3211601) (lf 46732801155093) (lf 46732801155093)) (node (lf 8633913991695816810634) (lf 7896026202248525037592) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058124478159274122) (lf 9371909858729212428340) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13208400242012121219110) (lf 7674539170375017906196) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 84122774184073) (lf 136348502523915) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959857203) (lf 7822257242551085383708) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906966672) (lf 9371972912422530613306) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856929895) (lf 8191147084731138834454) (lf 62129856929895) (lf 62129856929895)))) (node (node (node (lf 73735) (lf 1720444884563509310) (lf 7969903254934091546656) (lf 73735)) (node (lf 6509830173) (lf 1144013270727770164) (lf 6509830173) (lf 6509830173)) (node (lf 8523341883) (lf 8855401018067335692328) (lf 8523341883) (lf 8523341883)) (node (lf 136904298930391) (lf 5460866824533992112136) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 1433759) (lf 3162407) (lf 7674755366246876266558) (lf 1433759)) (node (lf 100616656707747) (lf 1144040757645852683) (lf 100616656707747) (lf 100616656707747)) (node (lf 12027736550504384708614) (lf 8634103141776224976940) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9371954918371161194654) (lf 6051225687487578062860) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 7822122132367603810436) (lf 3440987) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879686309) (lf 8855392002071987912728) (lf 11879686309) (lf 11879686309)) (node (lf 936861435992506508) (lf 9371972909123995729972) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 135805189808295) (lf 7305703368091958116372) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 32437539397651) (lf 1026904287253135384) (lf 32437539397651) (lf 32437539397651)) (node (lf 1387137825643986964) (lf 6641602578033813061672) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 46734814781461) (lf 8412679184486756958292) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735759) (lf 8781623039076013375510) (lf 140203907735759) (lf 140203907735759))))) (node (node (node (node (lf 155659) (lf 16175194289) (lf 7969759136447480545306) (lf 155659)) (node (lf 18143888236565) (lf 918826692020633640) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107986125593821334) (lf 8412526037910170271784) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 65427317907527) (lf 8486511197877514797142) (lf 65427317907527) (lf 65427317907527))) (node (node (lf 6198790635083801870468) (lf 3350935) (lf 8191210143922015158310) (lf 6198790635083801870468)) (node (lf 2885984291) (lf 1026932874555457612) (lf 2885984291) (lf 2885984291)) (node (lf 516129) (lf 9150620980841263448104) (lf 516129) (lf 516129)) (node (lf 1558297154224209946) (lf 5903651732698609958920) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 11879456905) (lf 3391803) (lf 8781623065464292442182) (lf 11879456905)) (node (lf 26940786647049) (lf 7822176175558769311768) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564335813) (lf 7527109350565335220276) (lf 14564335813) (lf 14564335813)) (node (lf 1013431976446263456) (lf 7010555458514021908492) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 100615985488019) (lf 3260783) (lf 100615985488019) (lf 100615985488019)) (node (lf 11745452199) (lf 9372062965723380514840) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 8486466144289054965814) (lf 14966972619) (lf 14966972619)) (node (lf 1117024664420122792) (lf 6493947550754970746902) (lf 1117024664420122792) (lf 1117024664420122792)))) (node (node (node (lf 1335435) (lf 2023543) (lf 7969930273233320935450) (lf 1335435)) (node (lf 1302559) (lf 819749699509993516) (lf 1302559) (lf 1302559)) (node (lf 991273) (lf 9150404808059149271080) (lf 991273) (lf 991273)) (node (lf 135804653068487) (lf 9372026973210245202010) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 112711552868493) (lf 3293455) (lf 8781541985277836836906) (lf 112711552868493)) (node (lf 95119098552483) (lf 1008923973604081750) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161633475) (lf 9150404810258172526636) (lf 14161633475) (lf 14161633475)) (node (lf 69825498701911) (lf 7674638242969750470664) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 10403111059) (lf 3211591) (lf 10403111059) (lf 10403111059)) (node (lf 58827831877675) (lf 6715425574329711493144) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 8043735278220454035508) (lf 113813212455107) (lf 113813212455107)) (node (lf 6778806341) (lf 7231799298206673846292) (lf 6778806341) (lf 6778806341))) (node (node (lf 48929945346057) (lf 3539321) (lf 48929945346057) (lf 48929945346057)) (node (lf 97318390276241) (lf 7822230220953321111580) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101206735) (lf 9150666024534118629430) (lf 15101206735) (lf 15101206735)) (node (lf 1071985919098699946) (lf 7231871356900223533078) (lf 1071985919098699946) (lf 1071985919098699946)))) (node (node (node (lf 4630814725) (lf 17114783959) (lf 8781442900588476366880) (lf 4630814725)) (node (lf 12819095707) (lf 981883683873701940) (lf 12819095707) (lf 12819095707)) (node (lf 855786745484361882) (lf 7896161319033439420456) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426882073) (lf 9150639028225121796196) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 81605370723245044590002182) (lf 3375389) (lf 8191246178216592326704) (lf 81605370723245044590002182)) (node (lf 8412526040113757855876) (lf 1053965467436007520) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15369674949) (lf 8265105209906579554348) (lf 15369674949) (lf 15369674949)) (node (lf 123710025162911) (lf 6493920523659648335884) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 83418980732527781374738436) (lf 3391829) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 26941055131685) (lf 9150404799263056248856) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996997) (lf 8855419039062914973748) (lf 5167996997) (lf 5167996997)) (node (lf 16577847527) (lf 6493974571253223391252) (lf 16577847527) (lf 16577847527))) (node (node (lf 119307280507017) (lf 756688302966505483) (lf 119307280507017) (lf 119307280507017)) (node (lf 12282405043) (lf 9150539909450900865052) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 8412670172889455689804) (lf 6107619411) (lf 6107619411)) (node (lf 69826438324327) (lf 7674701301061115166742) (lf 69826438324327) (lf 69826438324327)))) (node (node (node (lf 1122439) (lf 140204310257855) (lf 8781623044573571514400) (lf 1122439)) (node (lf 87046200935750735069642768) (lf 1008906381149601846) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823216705591) (lf 8412697174696010661928) (lf 69823216705591) (lf 69823216705591)) (node (lf 136903762043033) (lf 5682263782215928414216) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 1187857) (lf 3309863) (lf 8781587032269226901566) (lf 1187857)) (node (lf 100617059360931) (lf 1117024658312331376) (lf 100617059360931) (lf 100617059360931)) (node (lf 14430036163) (lf 8855473077860397006892) (lf 14430036163) (lf 14430036163)) (node (lf 1843297) (lf 7010456379322219577356) (lf 1843297) (lf 1843297))) (node (node (lf 7822230220957885309060) (lf 3162463) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 792728653582860428) (lf 8412679151501408124952) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 9150666023434607001652) (lf 1695823) (lf 1695823)) (node (lf 16712081639) (lf 7969849205141493235732) (lf 16712081639) (lf 16712081639))) (node (node (lf 85231410240267290920763402) (lf 1116976279532273688) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 99517749035156) (lf 7822194198753371848744) (lf 99517749035156) (lf 99517749035156)) (node (lf 1531270608053633044) (lf 8412724220483030745172) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 131407411994799) (lf 7010483408616565243930) (lf 131407411994799) (lf 131407411994799))))) (node (node (node (node (lf 548883) (lf 974931) (lf 7969786158045244817434) (lf 548883)) (node (lf 10477894764999764770828) (lf 1026913083077722152) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 3691421721) (lf 9150395800859894513704) (lf 3691421721) (lf 3691421721)) (node (lf 103367511432038939215151126) (lf 9150611998930776129622) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 352267) (lf 3211529) (lf 8191327237512327004198) (lf 352267)) (node (lf 12013838499) (lf 1117004867103031372) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 9372026945722454507560) (lf 1597507) (lf 1597507)) (node (lf 122610245066907) (lf 6051252706886319079432) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 14027202705) (lf 3162431) (lf 8191327257303536304202) (lf 14027202705)) (node (lf 97318121824421) (lf 8412471985918548705304) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564237449) (lf 8412553066105004310580) (lf 14564237449) (lf 14564237449)) (node (lf 7181492323) (lf 8781442889593360089100) (lf 7181492323) (lf 7181492323))) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452263) (lf 7527028272577902870556) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 9150566945342316298294) (lf 16040845519) (lf 16040845519)) (node (lf 7181262891) (lf 7674539171474529533974) (lf 7181262891) (lf 7181262891)))) (node (node (node (lf 1597603) (lf 8121147447) (lf 6493992592248802672672) (lf 1597603)) (node (lf 6375612447) (lf 1053936880133685292) (lf 6375612447) (lf 6375612447)) (node (lf 34638576115755) (lf 8264979106917989695528) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002144061571270) (lf 8855464099248444571744) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 7526974222789667537028) (lf 3162391) (lf 8781623050071129653290) (lf 7526974222789667537028)) (node (lf 125906229436579) (lf 1080981565829988363) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940561512599404548) (lf 7822338316140471222316) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 69825364451359) (lf 7969849198544423469064) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 14161240211) (lf 3342663) (lf 14161240211) (lf 14161240211)) (node (lf 96218878664867) (lf 8043591147639215128600) (lf 96218878664867) (lf 96218878664867)) (node (lf 129206375243971) (lf 9150539922645040398388) (lf 129206375243971) (lf 129206375243971)) (node (lf 125909316706469) (lf 7969669061156398088212) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 48929945329673) (lf 3359103) (lf 48929945329673) (lf 48929945329673)) (node (lf 797232803100295312) (lf 8486313007608072929308) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027432081) (lf 9150539925943575281722) (lf 14027432081) (lf 14027432081)) (node (lf 876589) (lf 7674611229068567592982) (lf 876589) (lf 876589)))) (node (node (node (lf 10000375941) (lf 16577650871) (lf 8191210140623480274976) (lf 10000375941)) (node (lf 14966841503) (lf 1026919680147488820) (lf 14966841503) (lf 14966841503)) (node (lf 1482925) (lf 8634031081983163662376) (lf 1482925) (lf 1482925)) (node (lf 66526963769369) (lf 8855491124144743727206) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 1433745) (lf 3490077) (lf 8191327243009885143088) (lf 1433745)) (node (lf 56628540153895) (lf 1035953265466703883) (lf 56628540153895) (lf 56628540153895)) (node (lf 117111747289221) (lf 9150548925446248644652) (lf 117111747289221) (lf 117111747289221)) (node (lf 140202699612375) (lf 7453151215494289850380) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 99516339658901) (lf 3539285) (lf 99516339658901) (lf 99516339658901)) (node (lf 3020251149) (lf 9150422813661565763608) (lf 3020251149) (lf 3020251149)) (node (lf 44535388872717) (lf 8486511179185817124916) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 7674566191972782178324) (lf 16577781927) (lf 16577781927))) (node (node (lf 720660063086346376) (lf 819738704125280280) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12282388643) (lf 8634085118581622439964) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 8855464088253328293964) (lf 14295916691) (lf 14295916691)) (node (lf 110621361578709332567638062) (lf 7305793441184017317910) (lf 110621361578709332567638062) (lf 110621361578709332567638062)))) (node (node (node (lf 1122313) (lf 140204243140798) (lf 7010528450110397169700) (lf 1122313)) (node (lf 88521223381137) (lf 1035927976698888203) (lf 88521223381137) (lf 88521223381137)) (node (lf 140200551866551) (lf 8412724196293774934056) (lf 140200551866551) (lf 140200551866551)) (node (lf 16711885013) (lf 7453151213295266594824) (lf 16711885013) (lf 16711885013))) (node (node (lf 5435957261) (lf 3195179) (lf 7674737355146901635140) (lf 5435957261)) (node (lf 8486285992611741450374) (lf 6641530511643681980440) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909063) (lf 9372062976718496792620) (lf 15503909063) (lf 15503909063)) (node (lf 53332287299617) (lf 8191048000041778364428) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 47832447000599) (lf 3342687) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228259887) (lf 9150566928849641881624) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 8264979114614571089974) (lf 7449747535) (lf 7449747535)) (node (lf 16711999657) (lf 7674737328758622568468) (lf 16711999657) (lf 16711999657))) (node (node (lf 102814874558611) (lf 810733704162213916) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691307031) (lf 8412490009113151242280) (lf 3691307031) (lf 3691307031)) (node (lf 117112149942421) (lf 8855464092651374805076) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773452463) (lf 7969714100451206758426) (lf 140203773452463) (lf 140203773452463))))) (node (node (node (node (lf 1138821) (lf 1666396739890462770) (lf 7969849208440028119066) (lf 1138821)) (node (lf 1279039888305586188) (lf 1035920282600914984) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 991287) (lf 7822239234749645635624) (lf 991287) (lf 991287)) (node (lf 122610110881991) (lf 9150666042126304673878) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 1400971) (lf 3326217) (lf 7969786166841337839658) (lf 1400971)) (node (lf 15235080355) (lf 1008922874092453972) (lf 15235080355) (lf 15235080355)) (node (lf 5570617411) (lf 8633886968994110799916) (lf 5570617411) (lf 5570617411)) (node (lf 122060489244826) (lf 7969714090555602108424) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1812111379) (lf 3506497) (lf 8781650092559614853200) (lf 1812111379)) (node (lf 11879653543) (lf 6715389545532692463640) (lf 11879653543) (lf 11879653543)) (node (lf 1712265) (lf 7896125296833490157620) (lf 1712265) (lf 1712265)) (node (lf 15369789603) (lf 8781541968785162420236) (lf 15369789603) (lf 15369789603))) (node (node (lf 1253401) (lf 3473779) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 8855193845887406506012) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843418129) (lf 8634103147273783115830) (lf 62127843418129) (lf 62127843418129)) (node (lf 131407411962059) (lf 7010483406417541988374) (lf 131407411962059) (lf 131407411962059)))) (node (node (node (lf 1409359877) (lf 7986798679) (lf 7969741125347505913888) (lf 1409359877)) (node (lf 4228112407) (lf 819754097288069172) (lf 4228112407) (lf 4228112407)) (node (lf 1414164371814563866) (lf 9150422822457658785832) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9076798002144061472918) (lf 9371981940512506298464) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 385041) (lf 3293463) (lf 7969849220534656024624) (lf 385041)) (node (lf 125906229502117) (lf 1144031962157006934) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295802051) (lf 9150503889449974857772) (lf 14295802051) (lf 14295802051)) (node (lf 105785658228184424664121374) (lf 8191291192222633558024) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 29139004465171) (lf 3260747) (lf 29139004465171) (lf 29139004465171)) (node (lf 129204361715875) (lf 8855247886883911794712) (lf 129204361715875) (lf 129204361715875)) (node (lf 129207314768067) (lf 8412679166894570913844) (lf 129207314768067) (lf 129207314768067)) (node (lf 56631493189671) (lf 6493947549655459119124) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5972959257) (lf 3506559) (lf 5972959257) (lf 5972959257)) (node (lf 1080961229026295952) (lf 6863008536317934354460) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16175079633) (lf 9371927876426256826426) (lf 16175079633) (lf 16175079633)) (node (lf 827469) (lf 7231916392896497319958) (lf 827469) (lf 827469)))) (node (node (node (lf 13221666949) (lf 2089087) (lf 8781532972581023940640) (lf 13221666949)) (node (lf 2214830105) (lf 1116991672695062580) (lf 2214830105) (lf 2214830105)) (node (lf 1564735) (lf 8043744278822639026216) (lf 1564735) (lf 1564735)) (node (lf 14564384981) (lf 9150666053121420951658) (lf 14564384981) (lf 14564384981))) (node (node (lf 1695883) (lf 3178789) (lf 8781532989073698357310) (lf 1695883)) (node (lf 88859811120682653817520134) (lf 1053968763756265483) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 8412724198492798189612) (lf 1630279) (lf 1630279)) (node (lf 140202699579599) (lf 8781316788803793485836) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 117110136316053) (lf 3490135) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318390292621) (lf 8043735262827291246616) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 8486529193584326639668) (lf 114912724082885) (lf 114912724082885)) (node (lf 127008828350631) (lf 7969732111551181389844) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 972865490711134344) (lf 954846693215076376) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 6863008549520194945170) (lf 9150611967044938924060) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569923) (lf 9150639015030982262860) (lf 14698569923) (lf 14698569923)) (node (lf 140203907735787) (lf 7969930271034297679894) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 8781442902787499622436) (lf 9740061023700435124228)) (node (lf 725166411895472272) (lf 1116992772206690358) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 140200551833759) (lf 9150593959243499175976) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101272217) (lf 6124994647185017716744) (lf 15101272217) (lf 15101272217))) (node (node (lf 3288604689) (lf 3326251) (lf 8191327254005001420868) (lf 3288604689)) (node (lf 1384489) (lf 8855139800492854706200) (lf 1384489) (lf 1384489)) (node (lf 1630405) (lf 7896026217641687826484) (lf 1630405) (lf 1630405)) (node (lf 1585320401054597152) (lf 7305631306099873546252) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 84023517546404981246148614) (lf 3490145) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7449468971) (lf 8855446045267516456984) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 9150422830154240180278) (lf 6375989319) (lf 6375989319)) (node (lf 16175112361) (lf 7674755343157132083220) (lf 16175112361) (lf 16175112361))) (node (node (lf 120409073901723) (lf 1035913683047514123) (lf 120409073901723) (lf 120409073901723)) (node (lf 100617327796375) (lf 9371720700947792756776) (lf 100617327796375) (lf 100617327796375)) (node (lf 972894631594852500) (lf 9150666041026793046100) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9372026984762365821102) (lf 6493992588950267789338) (lf 9372026984762365821102) (lf 9372026984762365821102)))))) (node (node (node (node (node (lf 155653) (lf 62129856716849) (lf 6494019610548032061466) (lf 155653)) (node (lf 8043618171440365453450) (lf 810740301231980584) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855784546461073558) (lf 7896017203845363302440) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232775720983) (lf 9150566962934502342742) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 10268844169) (lf 3293443) (lf 7969786164642314584102) (lf 10268844169)) (node (lf 1008894837687255184) (lf 1116994971229945914) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1144019320927797406) (lf 9150611973642008690728) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 52232909840411) (lf 7969669054559328321544) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 11879456909) (lf 3424565) (lf 8191291226307494019142) (lf 11879456909)) (node (lf 26940786663433) (lf 6715371531134182948888) (lf 26940786663433) (lf 26940786663433)) (node (lf 1777863) (lf 8855256909476329340980) (lf 1777863) (lf 1777863)) (node (lf 123709958062288) (lf 7010528436916257636364) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 100615985504407) (lf 3457387) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702695) (lf 8855491081263790243864) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 8412670160794827784246) (lf 14966989007) (lf 14966989007)) (node (lf 16712081577) (lf 8191327227616722354196) (lf 16712081577) (lf 16712081577)))) (node (node (node (lf 1335431) (lf 1859763) (lf 8191246166121964421146) (lf 1335431)) (node (lf 88521223348365) (lf 1116985075625295912) (lf 88521223348365) (lf 88521223348365)) (node (lf 991285) (lf 8486322021404397453352) (lf 991285) (lf 991285)) (node (lf 122609976631495) (lf 9150612001129799385178) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 81000834017446539126980612) (lf 3211535) (lf 7305793452179133595690) (lf 81000834017446539126980612)) (node (lf 55528357437477) (lf 981902375571374166) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624729795) (lf 8412535047308448284716) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034775) (lf 7969741112153366380552) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 10403094675) (lf 3227973) (lf 10403094675) (lf 10403094675)) (node (lf 11879653513) (lf 8633850929201975492632) (lf 11879653513) (lf 11879653513)) (node (lf 99739700883462732043010058) (lf 8855355988668131672116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772442787) (lf 5903633724897170210836) (lf 15772442787) (lf 15772442787))) (node (node (lf 2214797335) (lf 3424633) (lf 2214797335) (lf 2214797335)) (node (lf 97318524526761) (lf 9150359765465805717532) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448525) (lf 9150620988537844842550) (lf 14027448525) (lf 14027448525)) (node (lf 130857656139946) (lf 8191075027137100775446) (lf 130857656139946) (lf 130857656139946)))) (node (node (node (lf 4630618117) (lf 16712130775) (lf 7674638256163890004000) (lf 4630618117)) (node (lf 12819112095) (lf 954862086109429812) (lf 12819112095) (lf 12819112095)) (node (lf 12550758555) (lf 8855355982071061905448) (lf 12550758555) (lf 12550758555)) (node (lf 48934106603545) (lf 8855473108646722584676) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 385055) (lf 3277083) (lf 8191237171017337569328) (lf 385055)) (node (lf 8412490009117514285188) (lf 1117012563684425818) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295867589) (lf 8855392013067104190508) (lf 14295867589) (lf 14295867589)) (node (lf 123710025195679) (lf 6051198665889813790732) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 46731190509573) (lf 3244369) (lf 46731190509573) (lf 46731190509573)) (node (lf 8633913990596238000266) (lf 8412535036313332006936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 8265123228703135580212) (lf 1679437) (lf 1679437)) (node (lf 16040911075) (lf 7969687075554907602964) (lf 16040911075) (lf 16040911075))) (node (node (lf 119307280507029) (lf 702645113813434392) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557187619) (lf 8043735265026314502172) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 9150666026733141884986) (lf 1728595) (lf 1728595)) (node (lf 69826572574827) (lf 8781442895090918227990) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 188423) (lf 1720444884026638398) (lf 7969930276531855818784) (lf 188423)) (node (lf 2214797329) (lf 837769595577647158) (lf 2214797329) (lf 2214797329)) (node (lf 8523341879) (lf 9150548923247225389096) (lf 8523341879) (lf 8523341879)) (node (lf 123709622509721) (lf 5682227753418909384712) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1695903) (lf 3211559) (lf 7969903271426765963326) (lf 1695903)) (node (lf 127004935774371) (lf 1080992562758418538) (lf 127004935774371) (lf 127004935774371)) (node (lf 12027736550504854511622) (lf 8855464070661142249516) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9371954918371161129118) (lf 6125012663782550487052) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 7822230220957885309074) (lf 3473755) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318390243469) (lf 9150539907251877609496) (lf 97318390243469) (lf 97318390243469)) (node (lf 114362968260748) (lf 9150620987438333214772) (lf 114362968260748) (lf 114362968260748)) (node (lf 9076870067985174806694) (lf 7969786154746709934100) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 50031738724379) (lf 1035911484024225803) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170917) (lf 6715389554328785485864) (lf 12148170917) (lf 12148170917)) (node (lf 48933972254741) (lf 8855401042256591503444) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735727) (lf 8781650060673777647638) (lf 140203907735727) (lf 140203907735727))))) (node (node (node (node (lf 286731) (lf 132507191877809) (lf 8191120065332397817882) (lf 286731)) (node (lf 18143888236557) (lf 954855489039663144) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107989974220062870) (lf 8486313014205142695976) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232641372183) (lf 8855446079352376918102) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 1138699) (lf 3449251) (lf 7674728331454972461094) (lf 1138699)) (node (lf 2886000675) (lf 1035940071326973963) (lf 2886000675) (lf 2886000675)) (node (lf 4228259873) (lf 8855491090059883266088) (lf 4228259873) (lf 4228259873)) (node (lf 1558295504352788506) (lf 6493947543058389352456) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 14026940553) (lf 3440955) (lf 8781650087062056714310) (lf 14026940553)) (node (lf 2751766537) (lf 7895963151853741735960) (lf 2751766537) (lf 2751766537)) (node (lf 1712325) (lf 7822257255745224917044) (lf 1712325) (lf 1712325)) (node (lf 123709555343520) (lf 7231916387398939181068) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 118209782145171) (lf 3285391) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226795) (lf 6346436651858344083484) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 8634040096878999814198) (lf 16040714443) (lf 16040714443)) (node (lf 1925227) (lf 7010456384819777716246) (lf 1925227) (lf 1925227)))) (node (node (node (lf 1597579) (lf 8523817079) (lf 8191327230915257237530) (lf 1597579)) (node (lf 2214846491) (lf 918828891312324652) (lf 2214846491) (lf 2214846491)) (node (lf 991257) (lf 9371765736944066543656) (lf 991257) (lf 991257)) (node (lf 122609976533143) (lf 9372063002007264231514) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 112711552835717) (lf 3326223) (lf 7969903260431649685546) (lf 112711552835717)) (node (lf 99517145063587) (lf 1035945571099918422) (lf 99517145063587) (lf 99517145063587)) (node (lf 15235375299) (lf 8412553061706957799468) (lf 15235375299) (lf 15235375299)) (node (lf 53332690001951) (lf 7969786148149640167432) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 12013723795) (lf 3227975) (lf 12013723795) (lf 12013723795)) (node (lf 90067113590792198824411146) (lf 6862999526919656341528) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 8265096207105371308084) (lf 120410416455883) (lf 120410416455883)) (node (lf 6778560549) (lf 7305586274501646270484) (lf 6778560549) (lf 6778560549))) (node (node (lf 5972893719) (lf 3187075) (lf 5972893719) (lf 5972893719)) (node (lf 132503030833321) (lf 8043591149838238384156) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948559) (lf 9372026953419035902006) (lf 16174948559) (lf 16174948559)) (node (lf 925803) (lf 7305658333195195957270) (lf 925803) (lf 925803)))) (node (node (node (lf 9463472261) (lf 17114783927) (lf 7305766425083811184672) (lf 9463472261)) (node (lf 14966579355) (lf 981883684142137396) (lf 14966579355) (lf 14966579355)) (node (lf 1532085) (lf 8265096200508301541416) (lf 1532085) (lf 1532085)) (node (lf 66526963769429) (lf 9150666049822886068324) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 1187979) (lf 3391773) (lf 8781541988576371720240) (lf 1187979)) (node (lf 1368103) (lf 1117015861950873696) (lf 1368103) (lf 1368103)) (node (lf 14295801989) (lf 8412679162496524402732) (lf 14295801989) (lf 14295801989)) (node (lf 140202833862863) (lf 7010429357724455305228) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 99516071190675) (lf 3424597) (lf 99516071190675) (lf 99516071190675)) (node (lf 26941055131661) (lf 9371765728147973521432) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 9150566944242804670516) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911047) (lf 7010483405318030360596) (lf 16040911047) (lf 16040911047))) (node (node (lf 88520954912905) (lf 774702708119928856) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170915) (lf 9371900838335818137628) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 8412679180088710447180) (lf 14430150867) (lf 14430150867)) (node (lf 61030076833839) (lf 7969849206241004863510) (lf 61030076833839) (lf 61030076833839)))) (node (node (node (lf 1237127) (lf 140203773386943) (lf 8781650066171335786528) (lf 1237127)) (node (lf 88521357631641) (lf 1026920779659116598) (lf 88521357631641) (lf 88521357631641)) (node (lf 96114251522628260181950494) (lf 8634058103580927934504) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101272277) (lf 5903624711100845686792) (lf 15101272277) (lf 15101272277))) (node (node (lf 1140957193) (lf 3326247) (lf 8191327250706466537534) (lf 1140957193)) (node (lf 127005875298467) (lf 1144050653854679160) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503777987) (lf 8855491092258906521644) (lf 15503777987) (lf 15503777987)) (node (lf 53332690018385) (lf 7231817308207136849932) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1237015) (lf 3244383) (lf 1237015) (lf 1237015)) (node (lf 1433647) (lf 8855401009271242670104) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 9372026952319524274228) (lf 5436465227) (lf 5436465227)) (node (lf 1974503) (lf 8781505944386189901844) (lf 1974503) (lf 1974503))) (node (node (lf 85232590831888008332066826) (lf 1116976279800709144) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1499191) (lf 7895981175048344272936) (lf 1499191) (lf 1499191)) (node (lf 1531272257522401300) (lf 8855446078252865290324) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 140203773485263) (lf 7231844337501482516506) (lf 140203773485263) (lf 140203773485263))))) (node (node (node (node (lf 548899) (lf 974899) (lf 7231979445490303877146) (lf 548899)) (node (lf 1279039888305635348) (lf 1026913083346157608) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8120623157) (lf 9371756729744811786280) (lf 8120623157) (lf 8120623157)) (node (lf 122610110882003) (lf 8855473100950141190230) (lf 122610110882003) (lf 122610110882003))) (node (node (lf 614411) (lf 3227913) (lf 8781650069469870669862) (lf 614411)) (node (lf 15235063971) (lf 963886877550231636) (lf 15235063971) (lf 15235063971)) (node (lf 4765294659) (lf 9372062974519473537064) (lf 4765294659) (lf 4765294659)) (node (lf 122610245001371) (lf 6125039683181291503624) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 7674638256168252833928) (lf 3277119) (lf 8781623067663315697738) (lf 7674638256168252833928)) (node (lf 92919941079177) (lf 8855193843688383250456) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613961) (lf 8855274923874838855732) (lf 1613961) (lf 1613961)) (node (lf 15504023779) (lf 7305766414088694906892) (lf 15504023779) (lf 15504023779))) (node (node (lf 7896026202252887867526) (lf 3359091) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040583343) (lf 7895963154052764991516) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 8412724203990356328502) (lf 1712209) (lf 1712209)) (node (lf 61030076604459) (lf 7969687076654419230742) (lf 61030076604459) (lf 61030076604459)))) (node (node (node (lf 7158066364012550996100) (lf 8523800679) (lf 7969732118148251156512) (lf 7158066364012550996100)) (node (lf 2080595991) (lf 1080958477897957420) (lf 2080595991) (lf 2080595991)) (node (lf 34638576050203) (lf 8412553059507934543912) (lf 34638576050203) (lf 34638576050203)) (node (lf 8191327264458147414166) (lf 9150612004428334268512) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 7527046286980775231620) (lf 3211543) (lf 7231979457584931782704) (lf 7527046286980775231620)) (node (lf 95119098552453) (lf 1080981567642140758) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940565910645915652) (lf 8412634126500250615852) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 105785658228184424664186958) (lf 7674737322161552801800) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 7748434236364146507923) (lf 3162443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129204361732267) (lf 8264952076524132401176) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314784459) (lf 9371900851529957670964) (lf 129207314784459) (lf 129207314784459)) (node (lf 15369543845) (lf 8191029990041315360788) (lf 15369543845) (lf 15369543845))) (node (node (lf 5972893717) (lf 3383707) (lf 5972893717) (lf 5972893717)) (node (lf 1080961229026328744) (lf 8855247889082935050268) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132506252353741) (lf 9371900854828492554298) (lf 132506252353741) (lf 132506252353741)) (node (lf 925797) (lf 7969759134248457289750) (lf 925797) (lf 925797)))) (node (node (node (lf 11074117765) (lf 2039929) (lf 7674728328156437577760) (lf 11074117765)) (node (lf 1318945) (lf 1026919680415924276) (lf 1318945) (lf 1318945)) (node (lf 1482909) (lf 8855392010868080934952) (lf 1482909) (lf 1482909)) (node (lf 12691792317210438565912) (lf 9150639029324633423974) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 1695889) (lf 3522845) (lf 8781623053369664536624) (lf 1695889)) (node (lf 56628540203047) (lf 1080989264223535204) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840311429) (lf 8412697176895033917484) (lf 125907840311429) (lf 125907840311429)) (node (lf 122610245099679) (lf 7674512144379207122956) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 117108525703317) (lf 3359063) (lf 117108525703317) (lf 117108525703317)) (node (lf 26941055082509) (lf 9371783742546483036184) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448781) (lf 8855446060660679245876) (lf 5436448781) (lf 5436448781)) (node (lf 15503777959) (lf 7969714097152671875092) (lf 15503777959) (lf 15503777959))) (node (node (lf 7969714099905612644488) (lf 837753102903230488) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12282388627) (lf 8486529180390187106332) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 9150611993433217990732) (lf 14698602707) (lf 14698602707)) (node (lf 110621361578709332299202606) (lf 7674728322658879438870) (lf 110621361578709332299202606) (lf 110621361578709332299202606)))) (node (node (node (lf 22541666164741) (lf 140203706269886) (lf 7969759141945038684196) (lf 22541666164741)) (node (lf 123705863938201) (lf 1053942377423388726) (lf 123705863938201) (lf 123705863938201)) (node (lf 140200551866543) (lf 8486511172588747358248) (lf 140200551866543) (lf 140200551866543)) (node (lf 14564368537) (lf 7674512142180183867400) (lf 14564368537) (lf 14564368537))) (node (node (lf 2214731785) (lf 3244331) (lf 8781541999571487998020) (lf 2214731785)) (node (lf 8486322021408760414342) (lf 6862891440528599253016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466157489704943750) (lf 6863008549512073887796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1585320401457315920) (lf 6125039685380314759180) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 47830836371475) (lf 3375457) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449485359) (lf 9371927857734559154200) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 8412553067204515938358) (lf 5302214727) (lf 5302214727)) (node (lf 1892521) (lf 7969885233938512265236) (lf 1892521) (lf 1892521))) (node (node (lf 120407060603027) (lf 954848891969896476) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307581975) (lf 8633850937998068514856) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 9150611997831264501844) (lf 119311307415701) (lf 119311307415701)) (node (lf 9372026984762366017742) (lf 8191075029336124031002) (lf 9372026984762366017742) (lf 9372026984762366017742))))) (node (node (node (node (lf 1204357) (lf 2023651) (lf 8191210137324945391642) (lf 1204357)) (node (lf 88521223397525) (lf 1053934681110429736) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120623145) (lf 7896026211044618059816) (lf 8120623145) (lf 8120623145)) (node (lf 122610110881943) (lf 9372026971011221946454) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 1663115) (lf 3178765) (lf 8781442906086034505770) (lf 1663115)) (node (lf 12013887651) (lf 1035944469373550603) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 8855247897879028072492) (lf 13356277955) (lf 13356277955)) (node (lf 122060489179290) (lf 7231862342004387381256) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1812127763) (lf 3522881) (lf 8781650096957661364312) (lf 1812127763)) (node (lf 11342766217) (lf 7822194189957278826520) (lf 11342766217) (lf 11342766217)) (node (lf 1777801) (lf 8043699249423435006004) (lf 1777801) (lf 1777801)) (node (lf 15772475619) (lf 8781587004781436207116) (lf 15772475619) (lf 15772475619))) (node (node (lf 18143619768341) (lf 3539315) (lf 18143619768341) (lf 18143619768341)) (node (lf 7583703085) (lf 9150341751067296202780) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192721) (lf 8855464076158700388406) (lf 62128917192721) (lf 62128917192721)) (node (lf 131407411962027) (lf 7231844335302459260950) (lf 131407411962027) (lf 131407411962027)))) (node (node (node (lf 2483101701) (lf 7986798647) (lf 8191102054232423186464) (lf 2483101701)) (node (lf 6375596055) (lf 819754097556504628) (lf 6375596055) (lf 6375596055)) (node (lf 1414162721943142426) (lf 9371783751342576058408) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076798001593970114710) (lf 9150639026026098540640) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 647185) (lf 3326231) (lf 8191210149419573297200) (lf 647185)) (node (lf 125905692565637) (lf 1144031961552699403) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543875) (lf 7896161321232462676012) (lf 15369543875) (lf 15369543875)) (node (lf 105785658228184424395685918) (lf 8191327221019652587528) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 46731190509587) (lf 3342667) (lf 46731190509587) (lf 46731190509587)) (node (lf 129205167022243) (lf 9150395792063801491480) (lf 129205167022243) (lf 129205167022243)) (node (lf 8043708269824413548682) (lf 8486466143189543338036) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61029808136231) (lf 7010456383720266088468) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5972893705) (lf 3539327) (lf 5972893705) (lf 5972893705)) (node (lf 1080961228892078224) (lf 8412535038512355262492) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101206673) (lf 9150593969139103825978) (lf 15101206673) (lf 15101206673)) (node (lf 827437) (lf 7305703369191469744150) (lf 827437) (lf 827437)))) (node (node (node (lf 13221798021) (lf 69826438225983) (lf 7674737335355692335136) (lf 13221798021)) (node (lf 53328528777241) (lf 1116991672963498036) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228341815) (lf 8265105207707556298792) (lf 4228341815) (lf 4228341815)) (node (lf 136903762043093) (lf 9372026982006338224234) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 1302663) (lf 3195173) (lf 7453376422963449479230) (lf 1302663)) (node (lf 88859811120685952419553286) (lf 1080990361923141643) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687883331) (lf 8855446056262632734764) (lf 56630687883331) (lf 56630687883331)) (node (lf 140202699579551) (lf 5682272791614206427148) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 117110136348821) (lf 3277145) (lf 117110136348821) (lf 117110136348821)) (node (lf 11611234469) (lf 8265096191712208519192) (lf 11611234469) (lf 11611234469)) (node (lf 114912724082829) (lf 8634103146174271488052) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805726941383) (lf 7969741118750436147220) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 972865490711117960) (lf 963853892201398296) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1482805) (lf 9150638988642703196188) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 9150666036628746534988) (lf 14698569875) (lf 14698569875)) (node (lf 132507192090831) (lf 8191291199919214952470) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 9740061028098481635332) (lf 3195139) (lf 7969849213937586257956) (lf 9740061028098481635332)) (node (lf 8264866511433774596240) (lf 1116992772475125814) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 860289795624386718) (lf 9371954888128416448552) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 136904298930329) (lf 7010438362724686807048) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 5436088337) (lf 3178801) (lf 8781623064364780814404) (lf 5436088337)) (node (lf 26940786663461) (lf 9150287705672744402968) (lf 26940786663461) (lf 26940786663461)) (node (lf 13356277897) (lf 8043600170231632674868) (lf 13356277897) (lf 13356277897)) (node (lf 123710025179345) (lf 7969714092754625363980) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 84023517546408279848181766) (lf 3514795) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228243495) (lf 9150593950447406153752) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 8412634131997808754742) (lf 7449731143) (lf 7449731143)) (node (lf 2040037) (lf 7969903248337021779988) (lf 2040037) (lf 2040037))) (node (node (lf 120409073868947) (lf 1116978478555529244) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 6715425583125804515368) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112082825364) (lf 9372026969911710318676) (lf 117112082825364) (lf 117112082825364)) (node (lf 9372026984762097385646) (lf 7010501423015074758682) (lf 9372026984762097385646) (lf 9372026984762097385646)))))) (node (node (node (node (node (lf 286725) (lf 7583965233) (lf 7010528444612839030810) (lf 286725)) (node (lf 8043618172539877081226) (lf 819747500218302504) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1107989974220161190) (lf 8043591156435308150824) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106488855) (lf 9371927891819419615318) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 11342585993) (lf 3318163) (lf 8191147093527231856678) (lf 11342585993)) (node (lf 1335331) (lf 1116994971498381370) (lf 1335331) (lf 1335331)) (node (lf 9371806279240076607646) (lf 9371972902526925963304) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1558297154224275530) (lf 8191029983444245594120) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 14026940557) (lf 3522869) (lf 8781587036667273412678) (lf 14026940557)) (node (lf 2751782921) (lf 6862945483724127797272) (lf 2751782921) (lf 2751782921)) (node (lf 14564253833) (lf 9150404814656219037748) (lf 14564253833) (lf 14564253833)) (node (lf 123709958062240) (lf 7453250294686092181516) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 118208171548823) (lf 3162479) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819243183) (lf 9150638986443679940632) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 8634031089679745056822) (lf 16040730831) (lf 16040730831)) (node (lf 1974441) (lf 8781623037976501747732) (lf 1974441) (lf 1974441)))) (node (node (node (lf 1597575) (lf 1728691) (lf 8781541976481743814682) (lf 1597575)) (node (lf 10805813389) (lf 1116985075893731368) (lf 10805813389) (lf 10805813389)) (node (lf 8120606761) (lf 8633895973994342301736) (lf 8120606761) (lf 8120606761)) (node (lf 122609976631447) (lf 9150621008329054142554) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 81000834017453136398098442) (lf 3244303) (lf 8781532978078582079530) (lf 81000834017453136398098442)) (node (lf 88253503491431971867082756) (lf 1008923973335646294) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 8633895976193365557292) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034767) (lf 8191102041038283653128) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 12013707411) (lf 3260741) (lf 12013707411) (lf 12013707411)) (node (lf 792726454291169416) (lf 8855211858086892765208) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99740291179273090748661770) (lf 9150503893848021368884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8634112179769926238370) (lf 6493929535256949604372) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 48930482233367) (lf 3449251) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030849709) (lf 6715425576528734748700) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085573325) (lf 8855491097756464660534) (lf 123709085573325) (lf 123709085573325)) (node (lf 130857655943338) (lf 7969732112650693017622) (lf 130857655943338) (lf 130857655943338)))) (node (node (node (lf 2483200005) (lf 16712130743) (lf 7969786161343779700768) (lf 2483200005)) (node (lf 14966595743) (lf 954862086377865268) (lf 14966595743) (lf 14966595743)) (node (lf 105015911276699) (lf 9150503887250951602216) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769431) (lf 9150621013826612281444) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 647199) (lf 3293467) (lf 8781532981377116962864) (lf 647199)) (node (lf 8412526037914533249156) (lf 1144034161180262490) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369609413) (lf 9150539918246993887276) (lf 15369609413) (lf 15369609413)) (node (lf 123710025162959) (lf 6124985642184786214924) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 46732801187861) (lf 3342673) (lf 46732801187861) (lf 46732801187861)) (node (lf 8633913991695749628042) (lf 8633895965198249279512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921925) (lf 8412697181293080428596) (lf 44535388921925) (lf 44535388921925)) (node (lf 15504007367) (lf 8781343814799604269076) (lf 15504007367) (lf 15504007367))) (node (node (lf 88520954929289) (lf 702645114081869848) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959873587) (lf 8412670146501176623132) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 9372026955618059157562) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574823) (lf 7231979443291280621590) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 319495) (lf 140204310388959) (lf 8781587015776552484896) (lf 319495)) (node (lf 6509830169) (lf 954863185621057590) (lf 6509830169) (lf 6509830169)) (node (lf 8523341871) (lf 9371909852132142661672) (lf 8523341871) (lf 8523341871)) (node (lf 16711885015) (lf 5903588682303826657288) (lf 16711885015) (lf 16711885015))) (node (node (lf 1695919) (lf 3227943) (lf 7969930293024530235454) (lf 1695919)) (node (lf 100617059377319) (lf 1117021359777448042) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821735768159698950) (lf 9150611975841031946284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9371954918370892693662) (lf 6272586616372495335436) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 7822230218758660702340) (lf 3490139) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686285) (lf 9371900836136794882072) (lf 11879686285) (lf 11879686285)) (node (lf 112713499443340) (lf 8855491096656953032756) (lf 112713499443340) (lf 112713499443340)) (node (lf 1892581) (lf 7305766418486741418004) (lf 1892581) (lf 1892581))) (node (node (lf 50029859659795) (lf 1053925885017407512) (lf 50029859659795) (lf 50029859659795)) (node (lf 99517816152213) (lf 6862963506918730334248) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531272257522516036) (lf 9150548947436481200212) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140203773485287) (lf 6125039693076896153626) (lf 140203773485287) (lf 140203773485287))))) (node (node (node (node (lf 548875) (lf 16174948529) (lf 8781415875692177211418) (lf 548875)) (node (lf 15944730714125) (lf 963862688294420520) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653868811560468630) (lf 8633886966795087544360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907479) (lf 9150593984532266614870) (lf 65427317907479) (lf 65427317907479))) (node (node (lf 106507) (lf 3383707) (lf 7674737338654227218470) (lf 106507)) (node (lf 11208532131) (lf 1053954472319729740) (lf 11208532131) (lf 11208532131)) (node (lf 401441) (lf 9150638995239772962856) (lf 401441) (lf 401441)) (node (lf 12765570287405265141786) (lf 7010456377123196321800) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 11879587985) (lf 3506491) (lf 8191291228506517274698) (lf 11879587985)) (node (lf 3288670217) (lf 8043537104443686584344) (lf 3288670217) (lf 3288670217)) (node (lf 14027366537) (lf 8043618184630142189620) (lf 14027366537) (lf 14027366537)) (node (lf 6913040483) (lf 7305703363693911605260) (lf 6913040483) (lf 6913040483))) (node (node (lf 118209782210711) (lf 3309935) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452267) (lf 6641584557038233780252) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 9150548930943806783542) (lf 14966972615) (lf 14966972615)) (node (lf 7449960523) (lf 7231817313704694988822) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 1335443) (lf 8121147495) (lf 8781623041275036631066) (lf 1335443)) (node (lf 2214846487) (lf 1026915282369413164) (lf 2214846487) (lf 2214846487)) (node (lf 8120508441) (lf 7822257249148155150376) (lf 8120508441) (lf 8120508441)) (node (lf 135804653068439) (lf 8486529217773582450784) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 112711552966797) (lf 3522835) (lf 7969930282029413957674) (lf 112711552966797)) (node (lf 125905424130211) (lf 1035945568885194763) (lf 125905424130211) (lf 125905424130211)) (node (lf 8338874188302428700867) (lf 8855274919476792344620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451415) (lf 8191147077034557440008) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 14161207443) (lf 3260743) (lf 14161207443) (lf 14161207443)) (node (lf 90068884478223274941366282) (lf 7527082313574408159256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509478091) (lf 8412670159695316156468) (lf 129206509478091) (lf 129206509478091)) (node (lf 15369789637) (lf 7453160227091591118868) (lf 15369789637) (lf 15369789637))) (node (node (lf 2214797333) (lf 3219847) (lf 2214797333) (lf 2214797333)) (node (lf 132503030833297) (lf 8264952078723155656732) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101206733) (lf 9372062982216054931510) (lf 15101206733) (lf 15101206733)) (node (lf 876645) (lf 7674593214670058078230) (lf 876645) (lf 876645)))) (node (node (node (lf 10000343173) (lf 16577781975) (lf 7674701306558673305632) (lf 10000343173)) (node (lf 12819095703) (lf 1008905281637974068) (lf 12819095703) (lf 12819095703)) (node (lf 1532077) (lf 8412670153098246389800) (lf 1532077) (lf 1532077)) (node (lf 53332287332377) (lf 9372026978707803340900) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 1187975) (lf 3440925) (lf 7969903263730184568880) (lf 1187975)) (node (lf 56627600613411) (lf 1117015862219309152) (lf 56627600613411) (lf 56627600613411)) (node (lf 15369543813) (lf 8486466138791496826924) (lf 15369543813) (lf 15369543813)) (node (lf 140202833862815) (lf 7231790286609372577804) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 117108257235091) (lf 3473749) (lf 117108257235091) (lf 117108257235091)) (node (lf 24741897609229) (lf 7822257240352062128152) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996941) (lf 9371927873127721943092) (lf 5167996941) (lf 5167996941)) (node (lf 16040911015) (lf 7231844334202947633172) (lf 16040911015) (lf 16040911015))) (node (node (lf 119307817394325) (lf 810731504870522904) (lf 119307817394325) (lf 119307817394325)) (node (lf 12148170899) (lf 8265105201110486532124) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 9150593979034708475980) (lf 14698586323) (lf 14698586323)) (node (lf 69826438324303) (lf 8191210135125922136086) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 1368199) (lf 140204243271902) (lf 7674593222366639472676) (lf 1368199)) (node (lf 123705863954589) (lf 1026920779927552054) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911309487) (lf 8855419032465845207080) (lf 105015911309487) (lf 105015911309487)) (node (lf 136904298930389) (lf 6124985639985762959368) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 2214731789) (lf 3375401) (lf 8781623061066245931070) (lf 2214731789)) (node (lf 127005875364007) (lf 1144050654123114616) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430101703) (lf 9150638997438796218412) (lf 14430101703) (lf 14430101703)) (node (lf 53332690018337) (lf 7305604284502109274124) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 30238650343447) (lf 3277151) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719403) (lf 9150548914451132366872) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 9372062981116543303732) (lf 5436465223) (lf 5436465223)) (node (lf 16175128745) (lf 7305793440084505690132) (lf 16175128745) (lf 16175128745))) (node (node (lf 85232590957989897410068490) (lf 1143997877296545816) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228309031) (lf 8043555127638289121320) (lf 4228309031) (lf 4228309031)) (node (lf 119311307530437) (lf 9150593983432754987092) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773485231) (lf 7305631313796454940698) (lf 140203773485231) (lf 140203773485231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 811059) (lf 7305766421785276301338) (lf 77978150488493595035746308)) (node (lf 1279039888305635340) (lf 1035920282332479528) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 450601) (lf 6863008542915004121128) (lf 450601) (lf 450601)) (node (lf 119311441748167) (lf 9150621006130030886998) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 1155211) (lf 3260681) (lf 7010555475006696325162) (lf 1155211)) (node (lf 11476983971) (lf 963886877818667092) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 7527082324569524437036) (lf 5033730115) (lf 5033730115)) (node (lf 120410684874907) (lf 6493974564656153624584) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1204243) (lf 3350935) (lf 8191327260602071187536) (lf 1204243)) (node (lf 11342766245) (lf 9150341748868272947224) (lf 11342766245) (lf 11342766245)) (node (lf 1777873) (lf 9150422829054728552500) (lf 1777873) (lf 1777873)) (node (lf 15772459235) (lf 7969849200743446724620) (lf 15772459235) (lf 15772459235))) (node (node (lf 7896026205551489900678) (lf 3391859) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1450033) (lf 8264898035527627112476) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 8634085132875273601078) (lf 62128917192783) (lf 62128917192783)) (node (lf 58830516477995) (lf 8191048005539336503318) (lf 58830516477995) (lf 58830516477995)))) (node (node (node (lf 1089541) (lf 8523800663) (lf 6494001599448057430048) (lf 1089541)) (node (lf 4228112411) (lf 1116987274648551468) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814629418) (lf 8633913988392851816488) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076798002144061571222) (lf 8855473106447699329120) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 139275) (lf 3227927) (lf 7305766433879904206896) (lf 139275)) (node (lf 99517145063557) (lf 1117010364392734806) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953940565911115702276) (lf 8633995055385167888428) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 105784551419033653416149022) (lf 7969885227341442498568) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (node (lf 129204227498147) (lf 8412526029114077249560) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206509461699) (lf 8043744285419708792884) (lf 129206509461699) (lf 129206509461699)) (node (lf 125909249589412) (lf 5903651739295679725588) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 2214797321) (lf 3408255) (lf 2214797321) (lf 2214797321)) (node (lf 8855234388183685070992) (lf 9150395794262824747036) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123709085556881) (lf 8855401027962940342330) (lf 123709085556881) (lf 123709085556881)) (node (lf 925773) (lf 8781415873493153955862) (lf 925773) (lf 925773)))) (node (node (node (lf 13221601413) (lf 206716307161176) (lf 7969876233336327274528) (lf 13221601413)) (node (lf 18144022470681) (lf 1035926877187244043) (lf 18144022470681) (lf 18144022470681)) (node (lf 1417373) (lf 9150539916047970631720) (lf 1417373) (lf 1417373)) (node (lf 12691900407449987481624) (lf 9150666050922397696102) (lf 12691900407449987481624) (lf 12691900407449987481624))) (node (node (lf 1302667) (lf 3211553) (lf 7305793463174249873470) (lf 1302667)) (node (lf 88858040197222780681601030) (lf 1117018060974129252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377182341) (lf 8855419034664868462636) (lf 125908377182341) (lf 125908377182341)) (node (lf 140202699612367) (lf 7969660049559096819724) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 99516071190661) (lf 3408215) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318390292645) (lf 9150503878454858579992) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167947789) (lf 9150593965840568942644) (lf 5167947789) (lf 5167947789)) (node (lf 131407143526599) (lf 8191075026037589147668) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 972865490711134356) (lf 918817896196046872) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12550824099) (lf 8634103132980131954716) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 9371972922318135263308) (lf 14430134467) (lf 14430134467)) (node (lf 110621361574202983892762670) (lf 7969885235038023893014) (lf 110621361574202983892762670) (lf 110621361574202983892762670)))) (node (node (node (lf 79790579942186610048679940) (lf 1148553160883421374) (lf 7010555471708161441828) (lf 79790579942186610048679940)) (node (lf 123705863938193) (lf 1053942377691824182) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551866527) (lf 8634085125178692206632) (lf 140200551866527) (lf 140200551866527)) (node (lf 136903762026649) (lf 7969660047360073564168) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 3288473609) (lf 3260715) (lf 8191291225207982391364) (lf 3288473609)) (node (lf 8486322024707362447494) (lf 8412417942723020161048) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14027382981) (lf 7527091336166825705524) (lf 14027382981) (lf 14027382981)) (node (lf 1585320401457315872) (lf 7010483400919983849484) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 84022336846697872777953286) (lf 3408225) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3154468903) (lf 8412724187497681911832) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 8633913996089433210934) (lf 6375989323) (lf 6375989323)) (node (lf 16712081637) (lf 8191246162823429537812) (lf 16712081637) (lf 16712081637))) (node (node (lf 120409073885339) (lf 954848892238331932) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642841255) (lf 8855211866882985787432) (lf 105015642841255) (lf 105015642841255)) (node (lf 118761551708356) (lf 8855491114249139077204) (lf 118761551708356) (lf 118761551708356)) (node (lf 9372026984762366017710) (lf 8781370839695903424538) (lf 9372026984762366017710) (lf 9372026984762366017710))))) (node (node (node (node (lf 1335429) (lf 2023635) (lf 7674728324857902694426) (lf 1335429)) (node (lf 10805813403) (lf 1080956278606266408) (lf 10805813403) (lf 10805813403)) (node (lf 8120623129) (lf 8043600163634562908200) (lf 8120623129) (lf 8120623129)) (node (lf 135804250415303) (lf 9372062999808240975958) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 1155085) (lf 3195149) (lf 7305766430581369323562) (lf 1155085)) (node (lf 15235113123) (lf 1117009264881107028) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 9150395803058917769260) (lf 13624713411) (lf 13624713411)) (node (lf 120410617757850) (lf 7674584199774221926408) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 5570224147) (lf 3547567) (lf 5570224147) (lf 5570224147)) (node (lf 97318121808009) (lf 7895981166252251250712) (lf 97318121808009) (lf 97318121808009)) (node (lf 972891882010476680) (lf 8265060178308352278580) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15504007363) (lf 8191327223218675843084) (lf 15504007363) (lf 15504007363))) (node (node (lf 13745439023113) (lf 3252619) (lf 13745439023113) (lf 13745439023113)) (node (lf 7583703081) (lf 8412490002516081475612) (lf 7583703081) (lf 7583703081)) (node (lf 12396644407632502292496) (lf 9150611981338590085174) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 131407411765419) (lf 7305631311597431685142) (lf 131407411765419) (lf 131407411765419)))) (node (node (node (lf 4630585349) (lf 7986667575) (lf 7969759139746015428640) (lf 4630585349)) (node (lf 6375858207) (lf 837768495797583924) (lf 6375858207) (lf 6375858207)) (node (lf 12819325099) (lf 7822338313941447966760) (lf 12819325099) (lf 12819325099)) (node (lf 1777753) (lf 9150666047623862812768) (lf 1777753) (lf 1777753))) (node (node (lf 253963) (lf 3522841) (lf 7305793455477668479024) (lf 253963)) (node (lf 125906229436549) (lf 1035947767908483083) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289283) (lf 8265096202707324796972) (lf 117111747289283) (lf 117111747289283)) (node (lf 105785658223678075989245982) (lf 5534689831825006821388) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 29139004497941) (lf 3457357) (lf 29139004497941) (lf 29139004497941)) (node (lf 6862972516324592599178) (lf 9371756720948718764056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634004080183119200394) (lf 8855401024664405458996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 65427854647335) (lf 7231817312605183361044) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 84628054144109948558278664) (lf 92368036757515) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1466419) (lf 8633895967397272535068) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 8855464078357723643962) (lf 16174948497) (lf 16174948497)) (node (lf 630829) (lf 7674638250666331865110) (lf 630829) (lf 630829)))) (node (node (node (lf 7231862348606289805445) (lf 1720444884563640414) (lf 7969885240535582031904) (lf 7231862348606289805445)) (node (lf 2214830097) (lf 1144013270459334708) (lf 2214830097) (lf 2214830097)) (node (lf 4228341807) (lf 8412679160297501147176) (lf 4228341807) (lf 4228341807)) (node (lf 119311441764505) (lf 9372063010803357253738) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1433735) (lf 3227941) (lf 7674737351848366751806) (lf 1433735)) (node (lf 88859811120685952352403462) (lf 1117019160485757030) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027664488512300269574) (lf 9150593961442522431532) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9371954918371161194702) (lf 7231799293808627335180) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 117110136283269) (lf 3359067) (lf 117110136283269) (lf 117110136283269)) (node (lf 95119232770189) (lf 8412670144302153367576) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 8855464075059188760628) (lf 114912724033677) (lf 114912724033677)) (node (lf 135805726941351) (lf 7969759133148945661972) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1269787) (lf 981868290979348504) (lf 1269787) (lf 1269787)) (node (lf 3557187621) (lf 9150666010240467468316) (lf 3557187621) (lf 3557187621)) (node (lf 8043744303020015894674) (lf 9372026965513663807564) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192090799) (lf 8781587010278994346006) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 9740061028098951421958) (lf 3227907) (lf 7969903257133114802212) (lf 9740061028098951421958)) (node (lf 1008894837821505688) (lf 1144014369970962486) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1144019321196298414) (lf 8486529186987256873000) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 16711884953) (lf 7231799291609604079624) (lf 16711884953) (lf 16711884953))) (node (node (lf 5436219409) (lf 3211569) (lf 7674755370644922777670) (lf 5436219409)) (node (lf 2751782949) (lf 9371648634557661675544) (lf 2751782949) (lf 2751782949)) (node (lf 14564335815) (lf 8264961099116549947444) (lf 14564335815) (lf 14564335815)) (node (lf 123710025179297) (lf 8781370831999322030092) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 84023517546408279781031942) (lf 3539297) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449468967) (lf 8634103130781108699160) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 8633995060882726027318) (lf 7449862223) (lf 7449862223)) (node (lf 16711983273) (lf 7969930269934786052116) (lf 16711983273) (lf 16711983273))) (node (node (lf 6862900449933387776138) (lf 1116978478823964700) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 135802505322663) (lf 6862999535715749363752) (lf 135802505322663) (lf 135802505322663)) (node (lf 118761551593620) (lf 9372062998708729348180) (lf 118761551593620) (lf 118761551593620)) (node (lf 9372022478413690945710) (lf 7969732114849716273178) (lf 9372022478413690945710) (lf 9372022478413690945710)))))) (node (node (node (node (node (lf 548869) (lf 16175194321) (lf 7305676349792728727578) (lf 548869)) (node (lf 1286173) (lf 837761898996252712) (lf 1286173) (lf 1286173)) (node (lf 1107989974220161174) (lf 8264952085320225423400) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 52232641470535) (lf 8412724221582542372950) (lf 52232641470535) (lf 52232641470535))) (node (node (lf 11342651529) (lf 3326211) (lf 8781442903887011250214) (lf 11342651529)) (node (lf 2617548835) (lf 1144016568994218042) (lf 2617548835) (lf 2617548835)) (node (lf 516145) (lf 8855473075661373751336) (lf 516145) (lf 516145)) (node (lf 1558297154224275482) (lf 8781325793804024987656) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 10805715081) (lf 3359035) (lf 8191327255104513048646) (lf 10805715081)) (node (lf 3288670245) (lf 7527028270378879615000) (lf 3288670245) (lf 3288670245)) (node (lf 1630345) (lf 9371765743541136310324) (lf 1630345) (lf 1630345)) (node (lf 123709957996704) (lf 7969759128750899150860) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 118209782161559) (lf 3244399) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040468655) (lf 9150666008041444212760) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 9150539923744552026166) (lf 13893198023) (lf 13893198023)) (node (lf 2039977) (lf 5903651740395191353366) (lf 2039977) (lf 2039977)))) (node (node (node (lf 1204363) (lf 135255098540210) (lf 7969903251635556663322) (lf 1204363)) (node (lf 720662262378037388) (lf 1144006673389568040) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 335897) (lf 8855256902879259574312) (lf 335897) (lf 335897)) (node (lf 118211661586583) (lf 9150666044325327929434) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 112709673787525) (lf 3260687) (lf 7674737340853250474026) (lf 112709673787525)) (node (lf 88255274378863047984037892) (lf 1008923970718318603) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15235342531) (lf 8855256905078282829868) (lf 15235342531) (lf 15235342531)) (node (lf 69825498701915) (lf 7969759126551875895304) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 14161191059) (lf 3162439) (lf 14161191059) (lf 14161191059)) (node (lf 1400875) (lf 9150359763266782461976) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 7896161325630509187124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1876069) (lf 7010438369321756573716) (lf 1876069) (lf 1876069))) (node (node (lf 1677910025) (lf 3506553) (lf 1677910025) (lf 1677910025)) (node (lf 132503030849705) (lf 6862999529118679597084) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178595533) (lf 9150639002936354357302) (lf 132505178595533) (lf 132505178595533)) (node (lf 129207784521898) (lf 7010510428015306260502) (lf 129207784521898) (lf 129207784521898)))) (node (node (node (lf 4630683653) (lf 17114783975) (lf 8191147090228696973344) (lf 4630683653)) (node (lf 10671579287) (lf 963869285364187188) (lf 10671579287) (lf 10671579287)) (node (lf 105015911211163) (lf 9371864816135868874792) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348761) (lf 8855491123045232099428) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 647215) (lf 3326235) (lf 7969885249331675054128) (lf 647215)) (node (lf 8412526040113556504708) (lf 1035951066443415563) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758931077) (lf 8043744281021662281772) (lf 13758931077) (lf 13758931077)) (node (lf 140202833862871) (lf 6272559594774731063308) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 46732801122309) (lf 3375445) (lf 46732801122309) (lf 46732801122309)) (node (lf 1417261) (lf 8855256894083166552088) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 8486484157588052852788) (lf 44535388921869) (lf 44535388921869)) (node (lf 15504007335) (lf 6125039689778361270292) (lf 15504007335) (lf 15504007335))) (node (node (lf 119307817394327) (lf 756688309341978648) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959840803) (lf 8634031075386093895708) (lf 3959840803) (lf 3959840803)) (node (lf 6107603027) (lf 9372062984415078187066) (lf 6107603027) (lf 6107603027)) (node (lf 69826572574767) (lf 7305766419586253045782) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 581639) (lf 140204310388927) (lf 8191327234213792120864) (lf 581639)) (node (lf 6509830161) (lf 963870384875814966) (lf 6509830161) (lf 6509830161)) (node (lf 8523341855) (lf 8265123222106065813544) (lf 8523341855) (lf 8523341855)) (node (lf 14564384921) (lf 5534689829625983565832) (lf 14564384921) (lf 14564384921))) (node (node (lf 7600842271574581133446) (lf 3260711) (lf 8191291221909447508030) (lf 7600842271574581133446)) (node (lf 127005875314855) (lf 1117024658043895920) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893165251) (lf 8634112148975479734316) (lf 13893165251) (lf 13893165251)) (node (lf 9371950412022486253726) (lf 6493947545257412608012) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 7822230220957683957892) (lf 3539291) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11611185293) (lf 8265105198911463276568) (lf 11611185293) (lf 11611185293)) (node (lf 114362968211596) (lf 9150639001836842729524) (lf 114362968211596) (lf 114362968211596)) (node (lf 15504023721) (lf 7674701299961603538964) (lf 15504023721) (lf 15504023721))) (node (node (lf 50031738740763) (lf 1080947482781679640) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148056213) (lf 7527046293573482151976) (lf 12148056213) (lf 12148056213)) (node (lf 1531272257522515988) (lf 9150566961834990714964) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 131407411994831) (lf 6493974574551758274586) (lf 131407411994831) (lf 131407411994831))))) (node (node (node (node (lf 286739) (lf 132507124760752) (lf 7305703371390492999706) (lf 286739)) (node (lf 18143888187405) (lf 1008898684568207400) (lf 18143888187405) (lf 18143888187405)) (node (lf 450613) (lf 8855247895680004816936) (lf 450613) (lf 450613)) (node (lf 103367511432038939215151174) (lf 8855464093750886432854) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 221195) (lf 3178761) (lf 8191246172719034187814) (lf 221195)) (node (lf 11476967587) (lf 1117004866834595916) (lf 11476967587) (lf 11476967587)) (node (lf 175926021586976) (lf 9150666016837537234984) (lf 175926021586976) (lf 175926021586976)) (node (lf 122610245066955) (lf 7969687068957837836296) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 14027071633) (lf 3522875) (lf 8781587038866296668234) (lf 14027071633)) (node (lf 10920688686960707141640) (lf 8264898033328603856920) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1777861) (lf 8264979113515059462196) (lf 1777861) (lf 1777861)) (node (lf 7181475939) (lf 7969786150348663422988) (lf 7181475939) (lf 7181475939))) (node (node (lf 6715326495144419672198) (lf 3342703) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226791) (lf 6715371533333206204444) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 8634058111277509328950) (lf 16040714439) (lf 16040714439)) (node (lf 7449960491) (lf 7305604289999667413014) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 1597587) (lf 8121147479) (lf 6125057710773940551712) (lf 1597587)) (node (lf 4228128799) (lf 1035922479140667403) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 7896044225443127574568) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 8634103170363527299168) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 6346382602072256233604) (lf 3195157) (lf 8191327239711350259754) (lf 6346382602072256233604)) (node (lf 125905692565667) (lf 1080981567373705302) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 9150422824656682041388) (lf 1613893) (lf 1613893)) (node (lf 69825364451407) (lf 8781442887394336833544) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 12013756563) (lf 3293511) (lf 12013756563) (lf 12013756563)) (node (lf 90068884532267569981440010) (lf 7822230218754297856024) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410282221763) (lf 8855392017465150701620) (lf 120410282221763) (lf 120410282221763)) (node (lf 15369789605) (lf 7674521155976508391444) (lf 15369789605) (lf 15369789605))) (node (node (lf 1677893641) (lf 3416479) (lf 1677893641) (lf 1677893641)) (node (lf 132503030800529) (lf 8412526031313100505116) (lf 132503030800529) (lf 132503030800529)) (node (lf 16174948557) (lf 9150503897146556252218) (lf 16174948557) (lf 16174948557)) (node (lf 876621) (lf 8191102048734865047574) (lf 876621) (lf 876621)))) (node (node (node (lf 11074084997) (lf 16577781943) (lf 7969849211738563002400) (lf 11074084997)) (node (lf 14966579351) (lf 1008905281906409524) (lf 14966579351) (lf 14966579351)) (node (lf 1532061) (lf 8486457129393218813992) (lf 1532061) (lf 1532061)) (node (lf 66526426865689) (lf 9372063007504822370404) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 1302673) (lf 3473693) (lf 7969930285327948841008) (lf 1302673)) (node (lf 56628003282983) (lf 1144037459715145824) (lf 56628003282983) (lf 56628003282983)) (node (lf 125908377247941) (lf 8855401020266358947884) (lf 125908377247941) (lf 125908377247941)) (node (lf 122610245099727) (lf 7305577262904345001996) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 117110136283283) (lf 3490133) (lf 117110136283283) (lf 117110136283283)) (node (lf 3020251173) (lf 8633913979596758794264) (lf 3020251173) (lf 3020251173)) (node (lf 5436448837) (lf 8412724202890844700724) (lf 5436448837) (lf 5436448837)) (node (lf 16577781959) (lf 7305631310497920057364) (lf 16577781959) (lf 16577781959))) (node (node (lf 119307817394313) (lf 810731505138958360) (lf 119307817394313) (lf 119307817394313)) (node (lf 12550856883) (lf 8412724189696705167388) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 8634103159368411021388) (lf 14295916739) (lf 14295916739)) (node (lf 110620845065368920025317422) (lf 8781505945485701529622) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 1630343) (lf 140204243271870) (lf 7969741127546529169444) (lf 1630343)) (node (lf 123705863954585) (lf 1035927978913873974) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911309471) (lf 9150566937645734903848) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709622493337) (lf 7010429355525432049672) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 3288473613) (lf 3162411) (lf 8781650082664010203198) (lf 3288473613)) (node (lf 6715398561535624495238) (lf 6198808653873847435288) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503843527) (lf 9150666019036560490540) (lf 15503843527) (lf 15503843527)) (node (lf 53332689952801) (lf 7969687071156861091852) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 47830836387863) (lf 3318163) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719399) (lf 8634058094784834912280) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 7822257256844736544822) (lf 6376005711) (lf 6376005711)) (node (lf 2040039) (lf 7969876226739257507860) (lf 2040039) (lf 2040039))) (node (node (lf 120407194837147) (lf 810733703893778460) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309015) (lf 8264916056523206393896) (lf 4228309015) (lf 4228309015)) (node (lf 119311307530389) (lf 8634103163766457532500) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203773452495) (lf 7674566195271317061658) (lf 140203773452495) (lf 140203773452495))))) (node (node (node (node (lf 1106053) (lf 679987) (lf 7453340374375221149722) (lf 1106053)) (node (lf 1279038238836817932) (lf 1035920280117379083) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 450585) (lf 7527091329569755938856) (lf 450585) (lf 450585)) (node (lf 119311441748119) (lf 9371981935014948159574) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 1269899) (lf 3293449) (lf 7305703380186586021930) (lf 1269899)) (node (lf 12013854883) (lf 1008922873824018516) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 8412526040109193527340) (lf 5033746499) (lf 5033746499)) (node (lf 122060489244874) (lf 7674566185375712411656) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 1543675923) (lf 3408193) (lf 8781623070961850581072) (lf 1543675923)) (node (lf 97318121824393) (lf 9371702677753190219800) (lf 97318121824393) (lf 97318121824393)) (node (lf 14564335753) (lf 9371783757939645825076) (lf 14564335753) (lf 14564335753)) (node (lf 15369789635) (lf 7674737324360576057356) (lf 15369789635) (lf 15369789635))) (node (node (lf 7896026205551422750854) (lf 3424627) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3288703017) (lf 8412471988117571960860) (lf 3288703017) (lf 3288703017)) (node (lf 62128917192781) (lf 9150593966940080570422) (lf 62128917192781) (lf 62128917192781)) (node (lf 13355938164155175485482) (lf 6493974572352735019030) (lf 13355938164155175485482) (lf 13355938164155175485482)))) (node (node (node (lf 872488965) (lf 8523800631) (lf 7674593220167616217120) (lf 872488965)) (node (lf 6375596059) (lf 1116987274916986924) (lf 6375596059) (lf 6375596059)) (node (lf 1414164371814629402) (lf 8855274917277769089064) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9076770979996205891734) (lf 9150621011627589025888) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 253969) (lf 3277079) (lf 7674701315354766327856) (lf 253969)) (node (lf 125905424130181) (lf 1117010364661170262) (lf 125905424130181) (lf 125905424130181)) (node (lf 13758931139) (lf 8855355984270085161004) (lf 13758931139) (lf 13758931139)) (node (lf 105785658228184424664186910) (lf 8191246156226359771144) (lf 105785658228184424664186910) (lf 105785658228184424664186910))) (node (node (lf 15944596496403) (lf 3244363) (lf 15944596496403) (lf 15944596496403)) (node (lf 129205167038635) (lf 8633886957998994522136) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314800843) (lf 8265105214304626065460) (lf 129207314800843) (lf 129207314800843)) (node (lf 1892455) (lf 6125012668180596998164) (lf 1892455) (lf 1892455))) (node (node (lf 48930482233353) (lf 3441023) (lf 48930482233353) (lf 48930482233353)) (node (lf 1080961229026328720) (lf 9371756723147742019612) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178579089) (lf 9150566947541339553850) (lf 132505178579089) (lf 132505178579089)) (node (lf 925741) (lf 7010555464011580047382) (lf 925741) (lf 925741)))) (node (node (node (lf 11074183301) (lf 16712122584) (lf 8191237162221244547104) (lf 11074183301)) (node (lf 2214846493) (lf 1116991671687872519) (lf 2214846493) (lf 2214846493)) (node (lf 102266662387868) (lf 9371900844932887904296) (lf 102266662387868) (lf 102266662387868)) (node (lf 123709622509781) (lf 9372063008604333998182) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 1433739) (lf 3244321) (lf 7969876249829001691198) (lf 1433739)) (node (lf 88859811084653856798556166) (lf 1117018061242564708) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 9150566939844758159404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140202699612319) (lf 8191020978444014092300) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 117108257235077) (lf 3424599) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879686315) (lf 7896161310237346398232) (lf 11879686315) (lf 11879686315)) (node (lf 12248998395249496195084) (lf 9371954894725486215220) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 131407143526567) (lf 8781370836397368541204) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 972861642219094152) (lf 954846692946640920) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12550824083) (lf 8855464061865049227292) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 8855491109851092566092) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090855) (lf 7969903249436533407766) (lf 132507192090855) (lf 132507192090855)))) (node (node (node (lf 9739988966106397196292) (lf 3162371) (lf 7969786163542802956324) (lf 9739988966106397196292)) (node (lf 123705863905425) (lf 1080963975187660854) (lf 123705863905425) (lf 123705863905425)) (node (lf 140200551833775) (lf 8855446054063609479208) (lf 140200551833775) (lf 140200551833775)) (node (lf 16711950553) (lf 5903633718300100444168) (lf 16711950553) (lf 16711950553))) (node (node (lf 5435957257) (lf 3309867) (lf 8781587035567761784900) (lf 5435957257)) (node (lf 8486322024707295297670) (lf 8633778871607937433624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564253893) (lf 7822239241346715402292) (lf 14564253893) (lf 14564253893)) (node (lf 1585320401457250336) (lf 7231844329804901122060) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 84023517438318590189256710) (lf 3440993) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228243499) (lf 8634085116382599184408) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 8855274924974350483510) (lf 7449731147) (lf 7449731147)) (node (lf 1974501) (lf 8781541973183208931348) (lf 1974501) (lf 1974501))) (node (node (lf 120407194820755) (lf 963856091224653852) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642841239) (lf 9150359772062875484200) (lf 105015642841239) (lf 105015642841239)) (node (lf 118761551708308) (lf 9150639019429028773972) (lf 118761551708308) (lf 118761551708308)) (node (lf 8855513644349823500462) (lf 6272631660065350516762) (lf 8855513644349823500462) (lf 8855513644349823500462))))) (node (node (node (node (lf 1597573) (lf 2023603) (lf 7674737332057157451802) (lf 1597573)) (node (lf 86322065875085) (lf 1080956277062172683) (lf 86322065875085) (lf 86322065875085)) (node (lf 434217) (lf 8264961092519480180776) (lf 434217) (lf 434217)) (node (lf 119311441649815) (lf 9150593986731289870426) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 42334217805837) (lf 3244301) (lf 7969849217236121141290) (lf 42334217805837)) (node (lf 8338730055520019054755) (lf 1117009265149542484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 7527091331768779194412) (lf 14161584323) (lf 14161584323)) (node (lf 999919527894007962) (lf 7969732104954111623176) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 82814444134824463330082835) (lf 3178821) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879653541) (lf 8264916047727113371672) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 8412634130898297126964) (lf 1663051) (lf 1663051)) (node (lf 15504007331) (lf 8781623033578455236620) (lf 15504007331) (lf 15504007331))) (node (node (lf 1677910037) (lf 3375481) (lf 1677910037) (lf 1677910037)) (node (lf 7583703057) (lf 8633850931400998748188) (lf 7583703057) (lf 7583703057)) (node (lf 12396716465226540220432) (lf 9371972910223507357750) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 129207851638955) (lf 7674566193072293806102) (lf 129207851638955) (lf 129207851638955)))) (node (node (node (lf 1409392645) (lf 17114800375) (lf 7231916398394055458848) (lf 1409392645)) (node (lf 10805829787) (lf 837768496066019380) (lf 10805829787) (lf 10805829787)) (node (lf 12819325083) (lf 7896125290236420390952) (lf 12819325083) (lf 12819325083)) (node (lf 53332287348821) (lf 9372026976508780085344) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 385035) (lf 3195163) (lf 7674728336952530599984) (lf 385035)) (node (lf 6641602578041397330052) (lf 1053962168901124186) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840311491) (lf 8412670155297269645356) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025195735) (lf 5682263784414951669772) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 46731190542357) (lf 3178833) (lf 46731190542357) (lf 46731190542357)) (node (lf 8633859947400709554314) (lf 6863008534118911098904) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478226456714) (lf 9150548929844295155764) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13208400242012121219142) (lf 7305604288900155785236) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 88520954929301) (lf 126452897726475) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691421747) (lf 9150404801462079504412) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353681) (lf 9150611983537613340730) (lf 132506252353681) (lf 132506252353681)) (node (lf 1957999) (lf 7969786155846221561878) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1105927) (lf 1720444884563640382) (lf 8781541979780278698016) (lf 1105927)) (node (lf 53328528777233) (lf 1144013269854748683) (lf 53328528777233) (lf 53328528777233)) (node (lf 4228341791) (lf 8486466136592473571368) (lf 4228341791) (lf 4228341791)) (node (lf 15101272279) (lf 9372063014101892137072) (lf 15101272279) (lf 15101272279))) (node (node (lf 1695879) (lf 3309861) (lf 8781541996272953114686) (lf 1695879)) (node (lf 96218610196643) (lf 1117019159478976523) (lf 96218610196643) (lf 96218610196643)) (node (lf 12027736546106338197510) (lf 8486529189186280128556) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8265145767599913156766) (lf 7969669056758351577100) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 6641530511650192507012) (lf 3391835) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11611234445) (lf 8634031073187070640152) (lf 11611234445) (lf 11611234445)) (node (lf 114362968260804) (lf 9150611980239078457396) (lf 114362968260804) (lf 114362968260804)) (node (lf 131407143297191) (lf 7010555462912068419604) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 32437673631771) (lf 1008889888475185176) (lf 32437673631771) (lf 32437673631771)) (node (lf 3557072917) (lf 9372026939125384740892) (lf 3557072917) (lf 3557072917)) (node (lf 1744981) (lf 8265105231896812109908) (lf 1744981) (lf 1744981)) (node (lf 140203907735783) (lf 8191327228716233981974) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 10268778629) (lf 3252619) (lf 8191327236412815376420) (lf 10268778629)) (node (lf 1008894837821505680) (lf 1035930175722176523) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1144019321196298398) (lf 8634103139577201721384) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9150593986187843240088) (lf 7305586267904576503816) (lf 9150593986187843240088) (lf 9150593986187843240088))) (node (node (lf 9731940489) (lf 3244337) (lf 8781560015069509140550) (lf 9731940489)) (node (lf 22542605918217) (lf 6346436649659320827928) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712327) (lf 8412535051706494795828) (lf 1712327) (lf 1712327)) (node (lf 123710025113761) (lf 7010501415318493364236) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 100615582834835) (lf 3424615) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449600047) (lf 8855464059666025971736) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 8855355989767643299894) (lf 14027448523) (lf 14027448523)) (node (lf 1876137) (lf 8191291198819703324692) (lf 1876137) (lf 1876137))) (node (node (lf 8043492070650799079562) (lf 774711504212951080) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802505322647) (lf 7527082322370501181480) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761367) (lf 8412697199984778100822) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 7010510430214329516058) (lf 1974385) (lf 1974385)))))))
set_option maxRecDepth 524288 in
private def p40661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14fa93ec3ed05b949ee182927980c2032445089ab111e01e4002924ca4ef0eb407351e390b61af2495c0c923c605da03bc0c9114222944d5899d111e24ac03b800709b949d61fd84848a83026c2a05143a2861682643cc8719161f24648527380da0e0c073526b846a023c93552718dd21672937c6e90b4149b61f991c2a4d7046c934c3f32415499e2d880e6a4cb034c1dc5263806e028a8fdc56b00c247ea930c06109bd497e06488a1135624fc2cf51bda37a032292ec061000e01da455c8ab0191496e03081a102ed49663b583b8a4af1e4c29351418dde450292ac893128521fe030887ea4a7221427152519142032203ec06100f9493e06488a11356223c03c524da36e0b5a925c1a7238526564d78995103130562308c14a49320341dc524780c20bfc01d8074a48b224c47f5243a36201f2920c1a101e60c0c1b791c2a47f018403b523d80c200f403b523b8dde168291cc0cf01c2216c3e992378ffe0ee28e1c06123e225bc47482d5001e00148e151f180c2225c45c91f0a3c3478416d49139316244a91ac80d076948ce1a383b0a463479446051c9802a03248e4887a91ef25bc47b522f80d6093c30d8190924726744914931922a24c2916c8090771226e44d80c89147228c0645141819216848a088a0a457040c1d85229819e0ec2913c893113d0cae219832aa44b17243518686a35701b48d5520781220caa5e3c9b5121326bc4844363812a040c1b1920696bf2d7c09e8141178d2d7e5af814515ed220e4b78882a4470e0c17751ed819e036c8f651ab870646aa910c9b512bf26bc4af48a99152032290fc95912f626e24a4c9af1291487641a86a910c1486e1c98480a4330f142348436a3b704048ed49b1936626c48c95217820e07140445215849a1202909c58501cd48462c886e291c303fc47051af819e03548d748f18192472447848ef935623ba907c6fb0c6d4836145873b05b923964ce88e491af235c449c99d1125482e03180c923c605f2483c9b3120d48260878701050123f647888fd074122764d6889c91f723ec1d0488d911a26c4430520780a602ba8fec9ad11e147868f088e4a3bb01948fe489b914226ac44d48e1812a012c05748898f8633a2442c93101922224455487991c223a443c8885111e24bc8ee5205914a032243fc0c91142229443c887f111e24ac8eed1dd00f1480e24980c909be2294900c99d125547fe474896f125d47f614582d6a3f7125c26f51f9892e182c27251f7834e475a8fac11b23bd47ce03180f5061a069c06488a1114a21e443f888f116a47c603a800302e923f64d688fca3df090c24051ed809a02228f5c09b23d315fc07351e7a3c603228efd1df019147964ce88b4a3c722d48f0c99d1149477e453915b02e924064428900a3bb001c26f4c6b8d0631aa8edc095044646ba458c9ab11614766031803b01e606848ebc075236303248d8888e9187262c46151d599d61f1467351d3871612028dfd1bf11c147461198174a39f26ac47051cd80d2022245fc9ad117d469e06791a6924f26ac49351cb819222fc8e4c9ad1145471e1c28480a37b46f44544201812e08028e2c121031d22de45b898b11cd470e0ba8075238322c48dfc9ab111d22be4d688aea36b02648da5155813645521efc3df008a0a928dec2d52377221447451b9871e10228dbc8e90192221445451b587160d02164c42b17ed0b06160801d0591081604b8204a3670a2c16a42058252081247dc0c911f646c64d588a0a35f014405751ad80da0e3c8d5c28d05dd46a6036838f051a0bc28d3c0d109014696415885f225744ac42a51a3812e08128d0c58d0dcd11fe2c6870288fb11fc070847ca33f1f7c437519d898617d28cdc65b10ad466614b8299104d465e0c38408a32b078c1095193905621824d1c9771117222c4d1495392a622344cf88549347268c42a5191908a215a8c7c41f192d46362118c96a3170a440195189906e21828c3c5cb0cba46160a985f6932f265c40c51838b6e203a8c0c8cd129726944a5495d92ba26cc464517f907e21ba8bec96512f624328bdc9b312b945e608683b0a2ef26cc4a94903934a240a8bac02d005e1c928b9c29d071a0cfa41ec83d0c8e05c4308517187160cf28b7c389067d45b6299855ea2d7215437989a3134a25da8b4c28f06b60cf28b3c62b0c4604ca8b2c06902120c740444639894618e28b1c09b0b0e128c2a05161837e457e090815e922326ac488427b81a6038c13d515d925a456e4c588b6a2b31d143a78826a2af036406f803285230a441498826a2ab16242a05153820e09040e28278a2a31644073514f824e17727bac81b104218d2799cf831e6618147ba514d848a1b7a4b4c9ab12d10a0e06680db04fd09f614180cf04f9452e41f8856a2930ee48a3c0e104fd451608683b6a287249c8a0c9ab127d44fe1c387fa8c73026c2c3853a8c6718e440e8632a27713d431946e18136127489d46dd8dc2038c36e513d848a1bfc2c186e2a27715642bf853aa2730af41588032a26f189430981d4a26b0e341a05133852a0cf2898c825103a0b9c204512f8ebe4482896c5a90b76039a895c99f225326cc4d85127826207fa6f5d1271bd6190470551278c8a192c6f151258b9e17440195123878a116c21a5121852a0e2417b511f883210a460f86451835447620c8429184d) (ReplayFast.packedGroup 6 0x449a91ac31f24694d261f78174a68f20241db53458cf21c2297dc0a125f609a29a1c23907e605d29a0c73309ae143c2fb533f8ba61afc34b533d831e065c30d81daa677048c11f821b03f94ce60fe820102621a5a47ec349051223f28dec08f00ca0dec11a91bca57b0904140525b8e464af23adc7550eb6209a796c725104d06c6182925a833b3cb40ce81b11fad3cb679681a91ef5496e1ba925aa66f212c43653358cbe4cce3638702894f129c2528826a66324c426e48f181220ddc21988f0a65f47f4197532da37e0b5a995c3f3022e46cc45b8174a6530c148d945178a2e075292dc28b24b54c9e0259216a4b710cc1f6925b065d4c963f0886ca6470a1c92391bf05a949260889248a58b0dd496253218b1a13ca98fc06b049a039a98ec8490d8e21c298dc899128a168298cc7eb10d94c5e3ec87a4a62b113c24053138a360752988c3ed23654a9603592a4a61f1a040f6530d8dfe09fa985c25108f54c26219823503d14c1e1c2825125214546128915091bb0a2419688dd054d4c1632c85cb23394c0e378859ca603124c26e47db8fb6039a97fc91511d54bf60908196a57f093403592bea5f7227446a52f9911e01e297bc01309bd4bb62c892eca5eb0ffc1fb8826a2a30e4c8a852f38e2a1e9a978c3f123a222dc16d52efa4aa167246bc8d704d14bb643592dea5d70fc48e852e9a2b62202972c97b1156223c49892e4a5cf0a4416152e580f2001c26e52e38c1605f2970c90f10314b7e1c987fa8293178c0a452dd87d611ea968d2d108f54b6e24d84f2a58b0a2c8e788ef05aa4b1419752d98bfe1cdc27952d790d61b9a163c291058d4b568dd889700f9496e92d88f2a5a711f423d884925a30e4c43652cf8926137a966c84910d923f61b688fd06594b2e4728942a593014c0808367044b089405752c790d60e4c24152c587d64b0e217847aa55b06bc03a52998942127c413528b846e25ea942c07523824742935c8490d8e21b246ec8dd11e5498e08381cb009a4732930c9790de5496e47291b2a4af06848e8525185aa49368dd889700f1490611192baa477066403e440b8322214420244038806207c20551ffa3fe137a91cc89300f1228603688a0a41b15f491c40a3811a028a8fcc0652499478603291e0a3c715cc945487980ce21e28ecc22d23b10cae048832aa29303dc2ce49b38ade48ea4d7c09324ad26b60499284935715f48f149a586f649aa4cec0672419266e2ba91f8933304348a44997845a4ab24c9c06f25312646116925a931f08b4920498d8ada49824c5c08d24c501e6030807880eb018403a407b80c201ea0f4c08f03d10b5603282d4865b024419641eb811e07aa0f6c08f03d9138603384e089bf019c26f40a1811a0282292c0930a49137603384dc89cb019c27244e380ce138a16cc06505b10b7603282dc85af019416b42db80ca0b6a0bec06302f905de031817682f3018c0bc417b80c605ea0bac06302e9148e0498522814b0234052432f81220cba293c0930a4d02260358088930b26944cb497f934a25fa4abc9a512ad232e4d788ca90fb267443e48dd933a23724bdc9ab24a121de4d58876926726ac4c2491d935624ca08fc91d023d246e48e891a921f24744874905923a2412469c91d11a522f648e88bc92f325ec4bc496592f625924acc97b12b1253e4bd894e91a325ec46849839322260a4c0c991130124f64c8893c910f26cc4434915922a263a4b8c91512e1251648a894492df25bc4c648df92de237a4b6c98b12d9256e4c5895a90f726b443d4921935a248246dc9ad11b520664cd8818915b266440c48879326206208fc8ad023d005644380149103220400a487d90fa005243dc87b002921de43b8014a36701948d951d18236018c8e852c181fe012c8e6522380da488a90bc069242d466e421919aa2e702648b9516f813245ba8b8c09922e145a604c91688a77026c29d40b3812a02ca897c06d225d0bbe03682ee8a7b026c29e42f780da0bda179c06d05e50bc603682f085eb01b417a434581320d1219ec09906790cfe04c833e868302641a05133813244ca1a1c0990685063e035818e832b01ac0ca419780d6065a058c095016102be04a80ae832701ac0c9419180d60642893c097224d07fe04b81fe83fb025c0fe4203812e080a890c06d22414afe1c99212a38b090403581bf23894af63908032a577040413c52b980d609040e2818ea56f1bf413e44f380de13ca95ac2450dcd492e181924aa567174c34e52b18fb221ca925c0f524954abe1f891c29277245449d5165809e4592044c04d011123a62d7855e9107005444188e8a55b045c0cd8174a55700bc26b52a9812e092c94852a780da0e443a682f4a54b090407352a382fe04ca950c28d05854a7e2788636a53b0e0c1dc48f191e20cba89ac099226949f69378280914f019493e40c9914e032294dc6790e154a66088858101cd4a46088889b8b06039a051c89b014522d62dc870a8113070404448a5870e48b2450c0610192018445088a51356267444788b500ea4a440ba52979006167a94acbe508c22fe2949c6fd0c6d4a4617c83eb05dd4a3e048920aa51b249c447528b80c2024c44291faa51322fc49452878cf21c0a942c49724ad47868f080c8a3670dd48d95283822249fa940c929126b26b449a527f81320e04073453f8136)) (q (ReplayFast.packedGroup 6 0x45ec9b38a9b02b24e2a0adc211157a04d40ad81511536278c3279398842304d40458ae1105608442e185cd0ba62a6c5568641127b179c3cbc94f134e2152108c211158e04d449e86990d2e1e5c99d844d14a91e5e09a808f011a088438389f9042e232448389630f2e2b6c51785b30f7a2a2a49ec08b15c220ac350893d136a218476d846114fd3b6e0458ae10d4220ac49e89b510ba1efc047808d089e27e410b88c9120e3b6c3498ef0a6ef1c543d04ef18f2e110c51787a50f622b6276dc69d0f2e295651787bd0f622a2c2998ad8927b023c04688cb1212085c4fc937901162b8404780910aaf118421c421181162b8441582111536192c4d1813526ee084454d864b0aae4e6455e86f30d4224f44d088cb121225242f3881714a929c6299869694ab023c0468091042e10ec77889f8927b022c57082111536192c9c848cf90a2061c33386348aaf4e6455e808b15c2170c2e985e7155a2524354855684234ddc0458ae1042217342e58edb157a2ab44af86a70c8a155e4ba86f284234ddc09a808f01260234108937d13f2096c4f1815914aa085c46788d3127a25f42ab808b15c21bcc20986a10d5229c4556939790a2061c32e8634a72b07d434c4211a6ee04d4047808d0422024c04688cf11a624f44be86f90aaf18f48ce85f5151612bc2ab5377a72a2a6c9cb863d0c8a2ab42e5919d1516165c56d87b926ed4e5e9ca8a9b01162b8441588551342232c9cb939a842308449cdd37d13f14e5e09a808f011a085a76dc08f0126170c2e68edaa72b022c570882b0c96268c9ca939704c227e29ccc08f01264d9c2e3896192c2252c2f353978dde192c0458ae11056113c53f8855133e44a42308860a72b192c09a808b15c2023c04680910dea1a8435386a9157a2ab42e993951342232c4848949042e179c4fc881708763bc67788698a72b192c9c9c08b15c24e464158854a71b13142b3538b8856278a9bec15b26dd4dd638c871700654dbe2118a54a4ef164c3794ef183ea29fa4dfc5cd0d2d1a3640e86968117022c56d868d12ce243c4b1c7b7102b28bc3cbc08f01221134228937481171e5c9be8ac7102a1b2c3668963151616cc045880e93070e9493b408b937e022c4c18adf0eea45fc56883850f76039c1d68a2e930710a43c28a1692c74df456388150d9a26fc045896310361ebc3de8ad9145e1e8c199835726d6203a4b1c86f08b24df456386cb0d9a1a344b3890f137e022c0478091087229fc239936b01ce203c1d687bd145d20569c687978fb22b6434689631306259c487808f012602443df87970f622054517843b089a29fa346c08f01264dbc2e1868d1db71a2c55e469584da1c1a346d38b26fa2b1c346936f103a21b43ec87e10fc621c44df808b011e024c04680910bb2174c2ed84f3155a1a5434d853d0b661c1c121936301ce3bc477682770c16064476d46958bb6207443687e10fc621c434a8249272a039c0fe85bf088e1c1c9b18f04a6df023c049939315364d9c55e936f13f24e2c9be8ac70d1a26fc045869903de4e549c8886ca72b1f8c3f080e704da16fc383536fa7164df456385b926dd4dfe3f180e6a6df4df4563868d0e0e094c9bf936f10e14dfe22c937d158e1a349bf8abd0d32023c0468091042a10fc4648a7f120e10e29c9d37d158e1a349c987030cde19b44f1842b15bd4e4e9c5937d158e1a349b7886d0fc21f8c43889bf011616fc07382490d324dfc55e426d84ea09b40735391907e2b7c2298a551096104c538468d811e024c35086c10d8e2af455685c90d194e2e56d937f157a4e2c9c1538f828a085a9c6d36f10d94e2e56d937d158e1b043db87ab145e2b64299869b0d2e11542269339271320741248870a70f19ac38153838f6a2a2a9bfd37d158e023c04993670d121a2c54d86a10b86172455688490cae18c438184f589ea17d29bed36f011e02449be89f9270629fc9bf8ad10f5a1ecc56c8adb0fb221bc22c8439121a23449b8537fa70629fc9be89f9011e02449bf8a2f08a229541e0937108764e1648388c8a6ff4dbc047809301221ef43d887b715162b6456d87150fb21e84436937f10dd4e0e9b7938315a2113451787b10f6e2b6456d87150fb21e8c21e886ea7071eec2268a2ea6fb4df49bc5381866e1e8a9bed37d15a21eec22a8a2ea6ff1a8422c853308722af448689650d114df69be8a9b011e024c048845308aa295451783c10f7a1ec43db843b15162b6456d890d0e2a1f644b287a126ce14cc55e537da6de11542278a2f0f7a1eec3d887b715162b4456c8adb099e1c543ec873510de1e8c1c59168a6f74dc44fc5379889e29fa9bbc77715a14dd653f8a5526e70f0421d5371811e02349b6536f907e2b7c425841914e14db61308214a6d7160c2df80e6a6d3162c3fb53678b8e1a2a9b2c065125e48048dd920500160b5a9b1c0950202039a456c741130222b29b0c0550161406e219846a9f9b14fc2a0849d0acd3e567ca82331f993e567ca8f8b0476406a7cac239046a08f47ca530d821e4c327e6c237046a3f329afc49726bb137c946d28d00f1449e2c6823f0c46449c34882750dbd4d6e122810f11354d66031860b133645740be53578e361e829aac03d09be4d4e946923e8097012c0585351870e202c2c287f6a69f04a495c534d8d9e174c34b534b848e04a40fe51278d22) (q (ReplayFast.packedGroup 6 0x48e44a14025803e00940158031224a17e2a2fc923126d517638d87a8a8b71d4c9f2545995f6108c5785275871e49d2a2bc0d301a221ac3fe5455893a14eaa29c84b10dd1a4634891a2a8a34664177544f8d0607b2a26c233023605f2a25c239022e067c9a454498baa511e2558826a88b06fc0c854438d2618e2a20c37505b950fe0968627032d4d3611c817c8a5714ac9a6543d884e1084608543b8cbe1c0c9db912c968f10ac5a354398b161e64255853c89eb1b1c32b87030b9613d43185437921a2594343543585d61012a19c0a928633f342b14bc5a86250cc57a8141178950ce09e814516b950c659a8baf027e34b24e1c9c313ae05144e649f3a86227bc0a089f2a86304fc09e8a42a85f01ac0c8802701cd257603682f10052039a10ac68712ba08523efc7df285b211c436542b905a2152a14c5cb284f214441354258ce24672a11c24327592a2e38a92f315161e82a10c5330ac9507e38a83330f4550764288630a83706d40dd86f8a83312ec2668032a82f08648c085e8a557006c95554158cde285aa09c05501654cb69968078a33f211c8cf54118cfa215aa07c5130be9503624b91c8a81719940ad46618cc2056aa04d2e9132d500604d8095280129163de8a44a80f021c0ec54018b5a158a518c09b01321ee43d78a2d25e628c29afc65726dd41d61a683491e113fe677f834b20e93b8604d80950b66158a544c09b012e1b0434d4a63812a026404b81e3013e3b8477383491dc9291604d80990f621eec54449f58b8e179a4f8c09b012e298a4ecc9f113ea273c0a289d893eb04fc09e8a4493e327144f8814113e93fde2e286430bcd241648289509dc3025404c80971dc23fdc1a58ff894c7173434e4a29912a00dc03a4351a6be28a4a008a63004e03540c7819701ae11ec1a89406a00b1d0c4134351a7ee27f41e2809b012e0d44487843703c64acc56143519376401456181e306a2103c51b845114b5401604d80970ba6500c34f8aed0d4246221a8c095012e3ba404c83512009501e01380d5031e065c9fb8a7aa6bf28a4531802701aa063c0cb93f708b629ea546c57326bd2a2654692f31511500e04d80970ba61b4434f53fd8136026498b4ae3a7fa2b8c3db8a30a7fb1eac3d88a329deb3bd49fe53fb9ed2083478a4ef5a7f63d2c1068ef4a7fb4ff47f44a6d8d8e1c12514c41914da28a4228940294db026c04c87b10f7629b453a54058d4e1a1a913c037247e489c4c55401a80a5002536d2f314d9501622994038832108c51d5401804e03540c79401032e114c0ad8a7b081e296aa00c095012e070c0e38226930b26144db53ff8fb2203a9fecf3b041e3ba29fdc20904163b2a9fcc20d1df5298e01380d5031e065c5318a8527ef210c334885694c7106453153f5909221c29f9c389052a0bc29f8d1c102e94fbe1c1828d06220bc29f6c1870b9617d427c863685370a6c14e8826a7d7257c9f4c9750de94f9e048836d11514f96146831505e14a062b9849709ca4a0429353e38dfa1b929f0c065050e21da9efc577092e1cec27253dd8e76138a9edc11b12554f6610b8540a7af024c2ba897aa7ab0dec11e9204854b0bfc14382a4a7a706a40bd50f98dd61aea82bd0f90dd61bc482b50f9a1f21bbc82a53d18492111c0fe53cf9066217a9e6c10d2797090c07353c9821a4f1e12280e6a78b0e041aa93c3851e0cf29e0c02f270644940b053bf820e013c8e649b19362267a9dec4e900654ede03593b6a777151c2a28ecca6a74d4c26e53b99daa06a475e5221a4421a1a9dbc06f0c654ed62c7886ca767043c0808ed2a51b15b494684e2a763245447c53af8ebe0bda050d227014105260238148a75b02641c580e6a7571e8c8b153a9822e046c75f492b80c624aa9d2c05b00654e8e363847ca7071c749bdc84f104d4dc606980d110d61fe28f3c36d05120d2419650a1848e04a40cb4ef1845a479c0bd43bb8492111c1c5847a87670eec06883b295c30ca43e190a095bf19e43824adb8b8a18fc2f349e38b8a278a563c6a915374874517c6f513f325e44dc49e38c7e48742f3894b136d20562319188842f174c34c4169824607f20b1c1690036058a045c81511a2023451789f9011e0854129808b042e2b1c45a870b15b616b49c1421791a22b82045c8d1011a28bc4fc808f042e022c9b88ac6811728bc4fc808b15be19b433d8a9b027e278a570ca2f26f52056486881495b3130c2fe4815902a022c3bd8ade95a317348ce4abd8b9a17d2517c455145e022c56f87bb0f6e2b443ba8ada95170e348b44a7f903a215a0adc84310ad022e0ad808b153629fc31e8ef115a217f426187b915152ab635386f4942f17342fb408ba74626840458ae1105621547788ad10f662b6c3dc8a8b274a2b640478093011a18f4325864f0c822b1c4f18aad116a285c9d3825313f22af410a895d26cd29fe9d18a7ea74f14cc99f53a59de21eb456853a392123bc440acad10f7620529d0c4c30bf54e7e2e685faa73b214431d539b8792258a9ccc851080d4e4e264938b8b9617e29bec4c90bf9285e139815b03b6021c50b5379810e076a9b7c5cb0bed3bc63bf8a169db70f241f44a178852285a53fc9a12725295633585f48423133c39a415b826a023c0468211042e27e40ad936e842308449b7496390a2061c20342119192023c1088abd0126) (ReplayFast.packedGroup 6 0xc149574ff9a0ea3fe2a86c5d3119d4f5603293d4a1f315bc87c528d81ee4a32a85c65d27d94d6611d9358a0370ddc80d532b84724caa925c36f2495478e07b91e2a57b043495e549b80ca526aa27c237289d50f6215943c854b00ec15253dd8af64f729e6c38527994f8e12293e2a46b044491a534984724d22195c377065526ce07d89b2935f15dc4d749ad8ae626b24d5c23d135526761bc899c9337019c4cd54db80b6536aa66c56b2999531e12594c6a95b092ca564e65a6be3992a22c241288913d642484f4a4eb093493a53af87224eba963c251258d4c36122930c932f018c4cb498b81d6262a348c24b0d2152f63a394bca9570e2ca554a318f7a28c28b9c79b22e544ce1c4913284f7071c13d55098e7621e2a83c1f50d350b063c282c0aa0b0f3c20255038cb217d2a80c45928a553fe3338632a9fb0e0c17a407780ee00040069352a93b0e0c081949c844b040411254fb851a0bcaa7cc305034e271aa78c423139946468c882d8a55b03d443c51bf892600f418283f129e2223c49391cf09be031c16d403987e2069c182811700724ab40ba80c3016e0b6c8df8074a55b00e418288b922b646ec44a82db01724ab2a7bd1c1247d53d64128408a3570c448d552fd832a4bf40ed54f38b160e343ce87f690f3464443c54f1834e01eaa77c28705fa0b52a76c59104a221ac371544185165102318c8490ba61b4431854eb8da2085aa74c05702cd528e2158423165537d666087b71be94fee9fd9018a7f3528c9fc8ff0a9cf3c8c741819f1ce9539641c882f106a395aa71c1b31ccd0c7618e8109077153860a289e2814300dc05051a18c464682348c1310d21537e37885a0a9bb031c06282d5116e05ea07fc28706f60b52025c0ff0095536e18f83550e66536614782c2a9af173434c54d5849605a2a69c0f10ae2028aa68c8272532533e38f8032a25720ac895885ca99b12542a28522a2df0a548b754cb86f60fb48f040a181d6028403a54c9836a03cc03a533789024cdc23d54c78b121a4c37154c58e4214c43d054c3821a09e422a83b0a983026c035840107f2466441384ab006552fe12684828feb0a3417b47f38fe603943fa54bd9036208418c919907060bc2918d23103d952ee02a80aea97339d40d38f30a96f190c32386491bd9221604780670c0208dc4429300952752dc54b8645152552de3258641154952d62e0851ca8c71ceca3154b38b8e1792a58c94912ea1be2a35c28728d552be37d86810dbd52b634981fea95710f48b454a9845a03e449553e7a40e23dc9f354a787d60eeaa52c5dd104d528e10782091ddd3996035806f0c66037c06d8a171cca1b8aa50c23b293f182c0bb549d86ca0ec2a4dc091051621ea21fc8510819087606d8021043a10fc0fe5499904217eaa4bc3f3131d525635a949392e222eaa48c3292245523e3e28463279d523622781fea9170a2c8fc51dd86ea4772991c2ff26454fb642893eca8ef0044272546b85f651aa923c84b28ed235e46b9246a91325242f55487925a48048ad9205001205daa42c821103618daa41c7130e69520649a88e2a8f70dec93653db806e475a77cc00d09c93bb67768fed041a3be2776c20f04123bb29aec8b102e94d5629987a09d4b11848c94e6b84664f6a732c8491d6d398e7318e6b1cc2082c7344e639cc639941068e889cc7083c1048e629423036c066819905022842420c84126aa4d7475293e98cfa1e1c20a89c6a6bb2104756867d0f0e51ca9aac84101b60334010801703320a0450893551d5a19c40b253558f0e105c2138a04a48b25249f45191802600149ae5085826a094c0e84ea58cfa2742508c06b00d251ea505c88f124e1372420c78729022102504c5c50bc92106420806d00d23aec848830514212106420859300de01ac0348ea50f0e283ca408633141a18fc505851d0f02130c50e859714113ab642294749d4b0be406e80cd00da01a4a408ead1d4a0c348424ead85f203740668069060a0c047568781077142163c083b92109424e2499354a11f0e7453b508985f60bfc7554fafa48a0e8275cc0df01b601bc03586e529061b8a75bc06f00d6172c31b4aaf80de01ac0348ebb1d0a181475b4aab88c64222420ceb900de01b40358069290218cc4208ebb1d0a3a9475b83f10c0a464453348419d72215c75c9481107e2104035806f0c66037c06e806d0f0252143fd83052122423c7d790930c0a2aac55c87c5155d52163c38a118f021dec50e87b31421520e2e98636a903037c06d885702b620fc372547f835639daa3dcf2328f606b4a3ec1a31ccd51ee0358f2300d251c673b819f1cd53c8e0da81af034e3c8a930c2dd116e05f275cd26101b651c406f86650dca01ac03485151fb6069c75c52618cfa51c4a3d89d113be51c44f6863d08c6462493089b8a8f7037406d806d00d6100c422947988120f3c24049f3923626ea4e1c9f3138551de036806b08e20f3c20654718cfa20fc3c3851528e651d406d80cd050251c44e3841513a151d6036806b07921022a39d473084e10845005473939a107c4e3547180d601a4a388e8103463a5aa38c1b5034e3e7aa37c45105853abe1828eaea8db050456d525d912a24b492e84dca8d70dbc8fc52af834e4aba43cc87905ad51a64108825053d519e1a2844d067d5196143946386fa0b5aa30c59d2473)))) (q (q (ReplayFast.packedGroup 6 0x3282b09c6450c9632ea6a0d6131a81597e32c936eacbb0aac15a8032acb7106460e550f8846543ab2ccd6d081e36b28cbc851232d595e2ea938299db1eec3d68cecacab108c6a756538832328ab28c419084633fab27c4231a595736ae68d54ab27108cac955c9ab923492b26d5b71a95592e20c8ca6a7cf0db49f348fb81fa200c1b988fa99831eec6604b678c9e19045b35649819225b435a4e39906a1724356922110c138d671a8e391c7d28be5178860ac8f103c6cf4ce199c21eac3d887ad19c527ce4f9848e8ceb054c33a85f6ac8b10845b956438842103c20f8b0291131f24444564188422dfab1fc67d22951d061688740ac17130cb05563d8db213b431952678b16511c2a045a38b46499ab1dc0310bb958e625384f2ac6f175489c5635908e21bab19c5d52b5d58c62ea8826ac5f45ec343562d8f7e575271cc7c11c7158ae262855eac53162429e56278b8e1a1a21fc187087d4dee389937aa80b171ca024df59bea1eac3d88cc297f710642148bfaac4b471489d56239c3e171c6f65621883e2c52a8bd6132a2d587e2c486e4ac3b01a403581d8ac3716dc2b14d419676105c6824d359a6a35343518d409a6b1aa43538d34ac33172cad7561781a61b7ab0ac6a31c31439eb0a90e70de24142b0ac6ed0dd641321ebd04f21ca1bbc87543d587aa0f5c01956138846103c2108b48ac23108cb07c40f083e30a2ad4d5a90ac9583624e853caa07172ca814cb5996a1ebc3d887ab196d47d603191f49baf375c3d887ab19dd37666ec87af0f6232e26eccced0f7a3762b05c15329a319cc2fe524588465732723c63f2489375e72c87b719d933ae42394d0996b32d46eb87bd19d532d63da87b71969338672387b70f663382723ce470f7633aa5cfcbd50f762e7ab04c84f2c0f1c7c413560580a2040c05756038d5a1a9c7064c038852300ab00c40f195157fe4268826aabb1eb4aae55fd80a2159aafdc5cd00b6015c2fd55f9879e211441355f78b9232eaafac3cf0891559e2e385c51c055566ab39558abe710ac59e55f18f9220cc42e55ef883e31baaf6c429180957ae2148c12abd3040405755e7827e2cf2af2c5b9268911d6354885c83f307e423a86992bc72074438498188462efa39fc9810e7d57869e6880e99831eb46604c978eee325aaefc84f081157760708278aabb1ec45ce4c99822e52a264bc44d192e3264211955d0f7633b43c1841f17e5557672487832ab9576642881870c6932662268c9719325762aedc5b30e0d57663d687b119ca1e0c20f8bf0993311342118c97992e32643dd8d5aabaf16cc3814c978f5a325aa8cc0a72a31575641f886cab7b103c6cc4dcfab7a373aae9c0530165511e2549446aba319043258e06ab7b1eb4ade4c978f62325aae7c58b01cd373e6e787bb0f7232d26e7cce10f7a373aadec7b10f5e32caacad5952b7a34c2acac4232b2954a6a9484232b7157362078d96ab7718f4adf556daada108cadd55cbab662ed2a8fc4232a3d57262078d809eaf107c6224f459e8a3d5c1058ed8ab8f10a45ff55c58afe162c40755c38afe14f2ae0c471109621c2922c6a9248a2b6aadfc5b90e0556f62078d86ab77107c63c55b9881e2efaadbc40f1b2156d660884151a0956ce20f8b9aab630e4c40755af9092209aad6c26104b22dd2ad5c26120cd56a62a0857f0acd569e408886095ef098457b55a588463922209c4131b3545f699d8704887745f421d55a3883e323aad0c4291801324e20f8c92ab3f007c162559d8832366aacdc421171156660c394feab2f20dc231885eab2b106467b5593883233ea135c26b01cd56462558540ab1b11c4ac6558f9306203aac6c84b10e956262c5838d2b11562e4238762ab130d140188540ab0f175c01955858f8a46920ffc247025207faac1c41919f956062d68702a89351242a0557f84c20862abec8330f8a2172abdc111077155e620f840f184d55de1bd90749c6b1f0c3e48e34aaeb05140a08afcaae7453c41355718bae209aab7c121081155b660384291aa955ae2eb818b273955a607e925eaacf107c2118c8caacb357cab1c429181155862148b8c92e745ec4b9555f883e3202aaec41f18fd556e32585eaaab330346b35557a5fa0762a89d513084655562078a78a5c31c449704db588c236d2aa9c4611b7d2a6e354863f08c2098454d5551884636faaa7c94f134e4e42a58c63f028a0984a588adaaa9b16b433b8702aa974c7c0ea55498a1e159aaa3c5ad0acd5516211840f1b39550e6af841919fd5506269953f85761cd2a9ec4231b8d54ee2118e4aaa73108c727553788462baaa9ac429181d54ce3e293ceaa6308fc13c552f847e039aa96c4c50e693bc60318ef0aa571eac7255529976a549e20c8ba4aa4b0a541c483449e9305141308f49090e3d2aa91c4ff0ec61e22a90c83f10e1547e20c8d00aa3b340c20c8d6896af19145ab551b84c2084aa8cc5b1098e159aa8bcb3b08322ca2a8ac42321eb39643d98e48a0af0c943c44f55871a1fe27a8c63d1ea21bac37890570bc63d527a8cf5121ea1bb4829551394b2544620c8a38aa1f10646834f7f847e09fa606c42918193d462f18f7f0dda3d42a30d4611ab61eac6ae54618f661eb46b2534181ee518299ec05b26814bee07692faa55f093c99e48f1846a23c2442c5791109497607b925ca0eb) (q (ReplayFast.packedGroup 6 0x477a9a3c387268d235e07988d6a6a7018ca4352fd87da03fa94dc5e3096539ae39d91ff28c5363e0d0925d22b62644008800326a536160478e6a9afb20fc43683932a410e9e1d3966f2e712d1627887f694eb211c3f8886e94e7198c53643a7968a26a46d38423085235f46808c250cf229cc2c28b45074e29d42dc80871b0a0764423884925fa03843fb4d85810e16ec0ec81db257e052c98e88710d9a065a6bed26b168a0e9c2148c250cf2021caab81d90d9a09344394a73968a0e9c94d49a9907e59c21d3ca7514e60e9c4d4886d10e2090c1c98d7d1b4e362c3818d850cf62d126c5c10f242536161d389a910e2090c436839308f610842258d009afb0e9c4d48871048621b41c9847b089659f24d4c9a91b4a36146d386c71b161b046c785c90dfe094c2158423168a34041398bbd1afa078c2258d749afb363c3508215013a1ed42948d7c9b0b1bf41d3885693530e9c53a8a7313521b3437e8d8510de1f8413b9737168936164d486ff0d9629d4539886b2bc126a61d38a7514e621b443893250726090c0738277168a10ac2138da70f0630921d3ca7514e620fc6d389a91b0a36942158429168a3094139826f04ee1f8443986cb01ce0e9c6c28da5261a2194407537f8cde17da6c2c83f1b4e108c68084510f6e32924d4c83f1b4e2124414881d04a6116443388692b7636946c289a912364dfc652842308a23402addd73d2b762152b9ec9a91236123c1ca973b8b72203a6c2c42b10aa2d1431e8d85084617dc0ac8d00a6ff0e6c24747e18fc24dfab9cc42b1b4d5cde21588571b4d46062e3813f0bce46048ca5735870e4f22b99c6c10e0d5cc613086f49b0b36143208d8aae5f021c0c3972d8cce075a4d8c9b127215cae3539188ae53025404d8564ae4f025c04d869cae4b062ca42572383161022b90d6a72ae15c7e4288d40ae3b108c530571b82fe1022b8cc1872bb220949cc5717903a207c099568391824794a2649eb93d6108452d49cf8856108c4e75513ad5a544aac1d683217212348275517a48a560a6a0d5171a815c564288636ae27208c40d8406ae230b8414f570f85ca1202b86c4050306120270ac82b1c295c2e3ae8826ae131a843824b3f88c22cfab83c25109015c168f781d0ae0701640b2570187a6468a701d6031c06387ab7fc243044d5a6e1e79196ac632144b184e17a9ca385aa1ed43d08465a6a7abcf571a495bf6af78d4aadf70a348cb56e387924e0aae2c7dd2dde203a84ac6bf042d41ceb7395c4a0e313042e785fa9ff31f5c3d1481390262182781c41519510d4e7fc90951e060d4c8384f0781365b8a780cf0121323c3c1a690769e033c041a483531e0d3c06780834b20e55be683f8f1d06a64342b7bc461086d5bd6b539426ade7032c06b83b0ac1f116c68341f383e6583ab78c3810681509e2e99426adcf0394b7356ef87020e1c3d156ed87020cf2b75c26520cd5ba61238190a453038491456e781a60ec2a5cd4b9035e067c74156e58492468ab71c49d00655b863c9832cadbf12a429d56dd881210141268190ac6f5b34ab89636ad3b21848c4969cace7033cb3956db9912107c6b14e15a9ca3852b6cceb9276d5b5e0c3919727325b561c782f0ac3f587c34e56d387261ff2b68c60b1cd55b3e6e3845b1b595b361e49426ad9714bc2af56c988662c12b63c4292d8b10ac58b440b8816100ab61c1ef0d3132660498577193130ee42796a7104d30ae615845b187530562318c14ad830d0cb589376ad7f34fcb5ec41f18c5568621195a0ad7711846d856b988125ade0968826ad6b5a9c202557190a255c2b59c42317c15ac63d387dd06795abe1e583cd00655a9e1e896a6ad5b01b406e9688ad57093c0ec46218c42185c41356a981a2034c3fe56a787a600cab52c39105e1300e2118c02a42b102490a84049c071aa47014bfd884610a45fe521587164852567c17f08052b165678ac50d462ae2af5caa10c7e2ae2649d5eb0846324a9e7c8510bae0f4c4134e2590c64f3c71286a71c6d5a8e2078d78ad43061c201569f904a1012acdd59b2be7108caf9569d9066368ab49d5972d26217ab41c48709124112b10c45b16a5411e8238487091a4142823d0bb0912411a03bc06700ed50f6b41943d2c415a6ea1e842916015a66b4c8415082e2c52b4ccb49084e30a2581c42b083210a4581569798aa107c698569588c65a4e2308d78ad23118421a8bc710c55a3e0928127104d09ae138826aabd757ac6b643bf87820efc6b8568d851623c2b45c4612a655a2603580db0902100ab07c5db0d31385e4168e16ab6b2fecb0795b49f9b35a41ce8c1097f7108c5fd4cbb8bb214f25b0c64916c114a62b18fcd0a52455258eccbb0c82193c58e4cbb9976192458d4643998a33443218b26ad0f25142cf56858a3a1e14931551790a610aca8b4e1590663852b41d43d16755a0606880cf0905566eacd8d6cacff171462c567d8846340264fc419193d59ee33c88b4a72b1b049ca56798cbe22d2b3bd55514b159d641a921f10b9488641a86ad0b92488442e567381a61b9ab38c67b10ad59be33b914aacdb16b494d55f78b8e57dab35c5b50b4a039a703cb750c92381ab34c6450ca22da2b33c6451bc159962108b7aa99f1c74a6748e9898623a2b31d6090065598625e85faa43f487c3084ca1902e1a1a20ecb1b083a) (ReplayFast.packedGroup 6 0x1ac21181530832102451c415381ba01b420c8a39079e5a2208ec71b270100e601c811d156a054c01080170ce219f40b24153823a2ad401c8a110cfa276a08ec9df023a296452e86a91081047608e8411023a00e402f822301be036c37289df10822a8c53489df10821aa40a9890b129651b43388aa084472964111841114f1088e06e80db00da01aca3c840282a701b403584030812116441283cf0d322a1c0ee974c823b047402f815300da01acb3b9513079e10220a9c67d0071047613389de8073037c06d86e513be01ac034811d03ae00e40a9822304cf27a497c88408447191ca5c415380d601a40eb8a1113b500e6035806903ae00e44ed8651297100e6035806903ae01bc0368645297227b497c8aaf220e42447ef8f332e8a00e208ec223023a29740a988412a6d054e4ef826701b60334035806902a5088e08e8ab914ba04d406f80db0dca017c4ef806d00d601a401080172bd62a840b3816515b625244ba81d904a6086c37a8aa30d32103c412840914d1047606f80db0dca277c0108017023a059c0b284670d522abc420973700d63f7c0369091033201a40ec830507e2086c111902b1e3a03ac01b928488cf008400b811d02ca059c06f80db0dca017c523846700da01ac03481d904361a644128409081e299a233caa3108219d208ec11d15462104233811d1546210406f80db0dca277c066806b00d22abc2a7860f13d2054e0a988288c1f191c0d38fde8a9f108c557884113be01ac52c86451fbe153c4f781532e8d153e4ef820710b904764ef80df01b61b942e686990a9e21044008aaf023a2964322860f13de217614195aa8c1f01ac7ef9185043621744e6411d955e21042e6869900d6108c30789fb023a461410d8fdf13d221760d090668c1f008400b860e905309fc0ec48019082119e2338ab48a9f277c01080170d52291c2a7860f840e183c0af467588462ad2307c06b00d20a0c0ec454f8b9a1aa44fb918504cf108497c414791a2546a02fc9df103a017c0a38841107e210c133854f0cea4be43238421148d153e0a38843107e21044ef884514d2017caf586a92eb1099e0a3883f01ba036c422848310862104551805f13be1bb431e806b00d20a0c13381d3142e4be4af589c30c8e5d447a542678506017c31e806b00d2008400b81d902bd051e4ef805f028e191413384678846291a133c2670506277c02f81470ca2192c31e8021002e58740af8e6513ad099e02f8147103a099c4ef86510c8a18f4549918513b5099e4ef805f028e19443258851083229948c389d0828f29644ef805f0c7a01ac034814705065d4c55a864703b227a20a3c05f103a5d5c08ec63d13be5cdc323918513d1017ea888aa510822964baa975b2a222a9442089c113be20a402f8aeb023a5bac54e85c50c1e25544ac8957129226e44bb8a0910c2217437a86f30a9e119423388010ae2099c92f411daa222a94bad8ac501be17fc06d86e51082277c066806d023a051c33989e90502099481d4147aeb62a94420951101be17fc06d86e5023a051c036806b15d629644ef8069153a4f841e1c3c308b2100a1e1cac7210a278a0a3caeb01ba036c0368a7909062aaa08ed75b154a2104a888aeb14b2277cb758a9d2aaa17144e0882900be0fac4278add09b61cec39c885d2cea26d44dc8949132a25e456d811d07861bd40a39408add75444552975b158a19cca888aa51082296421089e8958b037c2ff80db0dca210457589df103a0334037806d00d65ce488390911fbe2a7456289b912f25cc44fd918513d20a04b75575baa222a944209756954b54444ef8aa52eae20fc422884314d25d662078a46aeaf296455a975390a25552552d51113be17fcba98a59154a5d564259554aea7277c354883f108a29742078a7caa23108ca88574388b65d32a88d75313be5444428884b2e86291aba9c06d00d6108c20c8a391096100c52e845913615d462318a66ae9f15ec1438e6aa44b078c912411d823a045c2f3574d878210daba5c673142d5d263c587f694931a645245747834e2732ba2c73b22555d0e3548a5cae731714037806d00d601a48488fdf220e2b144da89b9129225e42f286f3095e164c28e53e193be2a9406f80db0dca2ad4b9b8a9d0042005c4f481650cfe05047c14ac59052218442e83f30e7629e44278adc9547277c56286a90d4e2a8a97cc9ed0d52276a7d3c06f00da01ac7e78fa70e763f1a552caeb0d522ad2534ca670d5229f2507c16703ad277e4ef8aa5141e29a442894752e712b2e036806b1046206c20448878782221a54bc0dd01b601b403583c90896100c204884b0901283e50784191595293601d93e125f1277e5078acb13be283c5658a4d2e862a5c0e69744952f5d0c31e8a0f159620bc035806903a204d40ac8a970b8a179c4a789a7141e2154565574580d601a40e8845305055d0e5078acb2e86277e21589deae8701ac03481d903ae5ce40a88282ae73283c5658a4d88462932507d7390f0e283aba0c60b1b1d5cfe4a48a08ae7b526439a57398852107c20a8acb149a3ab453457378bfe2a4c54e863f159559f61c696718536519aaf0c75f2d4956eea3782c491070a1c44180fea4bb15b492e501b846a406a925c3f1249502b60568564ab131e74ac4544582425112a43c8452ce14f0601893c0a41b0dfc90651df80c6))) (q (ReplayFast.packedGroup 6 0x51fc74c81a71f4151fe0dd947e947b5a54b674a11942228f25b2cbb716c95f2e5219398af9318bc41357c7ad4e4e62be2c18503ad5f0e0c697c190a218d2bdfc16300b92cb65aa842316593de62a28f790a963b4a2a2c5510a8a3b42bdec371134548e607b923915415eee0d0817aaf73163caf0875f006213ca4a9c9530c215ede31f9696af6b08b4302817aa9bf15b4a6f50bb812242eabd9c6cb26495ec645991fd06555ebe02d84d6af5b03ac91357ab80a2059abd4c54515421e4cbd3c941126a1492bd2c3eb13395e8e02c81669543151455057a1a2b6225403d525581ee168492a923eaf3f15f48ec55e792564d4cabac01109b951c61378704976f55d4af38bb6972b2e54a3849618b8e2584342579d88c2118c6b84b9584ca09645ca5471961e09845775221825e07f28afc1e324413c8e791915f28e157fe13091949553172caff4a998032283a54aca950c82192c5544a95952a191454c4a038846280abcdc0d5019609faa3ec2e72d413c162e286410bcd3b961948a818136025404c8097013e3c14772852103c62a029fcd3f928f95e662679728a8bb1324a81540d8cd64df28e4c853287942ee1bb91de9e9f026c04c945c83c315cca0641df83be07848e44ef3898a5ca2776c20d1de52b86bcc8a2495933bb47a74353812a02641a94abf88c202641cd8ae121762b243538abeaf33107c52d5797813602643d346578b96195c31b4269841609a2bcad20109bd4a264cd9289289d526626794990421581e4239606af2700bc2ec91878d3a461c34b57918132026c979553f89aa54fabc7c719055e0842966c6d125995e369f994bd0f454de63339378af171e14a1e57898856108c59a57878a5a1e82bc2d1c102f15af621196bcaf071a4c8a65781822e05e216cc28705fe0b622aec55d26c15dfe07b923caefb09bc3648704aef70c8c0eb57798db24c92bbbc5bf2edd2f265e4814117695dd60c7802d05ed2da63278b68aee7107c6af57718b765dbe13b870aaedb196431a576b8e361e8a3a0c83b0e815da638d97678fca1e8abb2c2510dbd5d8e34f934b0c755d861c7844b08f55d7e23c8190aebb12a43478540aeb75a3c0195759880a102412696b928520642babc5cd0bee5d5634e9753a9aa1a5aba8c05101655d1e26785f4ae435c8401957358b225cd2ba2c5332a0d1b6e42486db10e15ce62c8858926ad5cde2e996deadf719ac26b56eb80c2018c0338e7eadd3018407a836d01915a7e2e5968990a2061c31b516b905e1a8c8b5521f8b8a20d490e86a90c7e487ab3bc66f0bf9517e24a852528be12c2131c4330aee1e4c4788263169d4e5e2e59396aceb4d7c32b80590be93fe638d8ff8ac3b2024a79560d8246049c34c55eb8b66157a3ebc7d726ad56ae1f695549dc702641c68d8a841f083c1048ee2aaab0dec16d5537903a5a7aa84c57b2a11544e0758078aa231fcc3fb859110e152b61c683449def1c0c08787049b6b36d470d4eeb9dd608341048ef69dd73bac1078fea9e9f3d3c7674f479e8e3b12a3eced51e86082c7a94f4d9e7a082c7a64f4f9e9e082c79f4f479e6e082c7a354799d9a3b14767857b050e124c735546d81ce00a4177524f8076493aa04c03b247d4f860d181b503723a0a9b6c11b02ed4ca614d833ca5f309242239338a5c71624a2a52ad8e9a0bc294bc29b22e149968f293489f1708bc7c5524f861201d2923c57f2c1947a61e28436a30f092c0fe5185849e06528afc1ad04a63c8ca3e51078122023c7724f178ae215ec78b43d9806200bc1ec9298a1cf181487643d7a1ce0f5a1acc36306b20a7a848d2b90036485a842c29507120bba81dc10925393d5609496e89e9701348af4f338b0e128c2794e65a6ca137c58fc00d002647e258ec38724ca44fa58dc7b70f621f3a575c57d0ae21bca56ec57d0fa92b56299869c958b1b0434c41938242064a55cc39105e92ad61268194955f10642118cf4955721342788762954b061c0ec4aa38d461bd2550c56b0b3d2a4e2dc9386950f1714320954f0bcd29a61e496fb2dad29960ac86730bf1292641086990d3a12acb144985930a2182523c5890a75290e412881f0c6928465088b1f0c962c6a51eccc519ba19345934a118ca2193c65e4643963a190a4fdd1250be927de1e2936d08b62324483843693df016c78349ed86de4ab24edc23f012e043c8f449d7847e07f24e0c0fd252d220624a80491101268e030924e92b3026404a836913fd255615f844b22e1226e1f89328911715e4980485d8ada20a630293009003042c034825111351e5e083870a8ceb02641c480e68c8f15cc24b84dc853b0d0419e829d0f41183e09494ac8a9f08ec97144678f3a3d52058c1050afe156c058801f0a75104638a87a284cf1f643d140398072099c211841f14461dfc56a87b30f0a2b9a01cc2232c7e00e2133c2671472088c01c84190821099e111803904ce28042148411ac7e2962133c05f00da01ac204882504461044521867304cd104652389df0072088c3c38a59105e19149238a3d00be01b40358409077a2094201845900d21e5c56d813503a2268c4ef882f0c8a10440ee84371116242a208c9df04a61bd435086a31491099e035806903b246141414223a8e6088c4e6842b0f0e2962111c42108461e1c4f4416581ea01e20a9c895247d00e601c805f00da) (q (ReplayFast.packedGroup 6 0x144c9dd4f5580ce3b2407e8309007601e44478927239e3d54762836f050e491c16a8ed907d616442c58ed71da24f5c323823b046e17fc75e90a11d7d3d5676480fd061200ec03c8899128a225c480888f124e15a4a6e87372ec23b642c8858b1dae3b4404986470bfe182c3008ebd1daa071cbba8f5507f63afc76582352f795d86764830901fa0dccbec880327e60e841a48ec6a9bb15a407e91fb1da2162c76c88030d571aac2d04a8d80762a32a3cc1971d7951de760946d891a3b22a35c28d06260bc2400c307100145962bc946b1dad20064008ec5035651b48b2836b018e0db41b883731d8e3b2c76c82950c8e138c76887370f3a162c17b96d308e25492a36c92d1262456c44c97b502f205ec7608003016e01d42a28e60a2cb200476281ab22ca398407a924f111e22c40bc817b0022031426e5165835645942b680fd09ba003477885451d81459676991650af615e476c8ed7072251ac93ec4871d954596980850d1d9920060d5836f07e20a1ca7794dd11ce23ac8ad89312aea05e23e8c5451d8a146c2898ed51d9a0dbc0d5830107e21464769885d125a24bc8ad91bb02f2003c16a4545872a073c76c810700d213641c8874d06364fcc17882f527ca146c763801d00520f4476183691daa473490b83491d7a0c1c3028beb0c6645444b141cf8f7e5f9493e8ebd22ca3b243e8819928ee3b1418d97e50f7e49f475e91651d921f440cc94771d8a073c1b9857b020e01a42898ecd260224a4496920123fa456c4a1854507d60fbc8428ecb1d8e090c1c791ad28da0bbc7618369050a0c1c1a48beb240e58f421784848a8b01a40bc817b275208a411c823b012e3b2c76b838f1002039c76985890a8a2702a3bc3730af652ac39d83f105b6239c475915b126251dc0bc5165afca15ec2898ecd260224b4497920122b646ec4a19165033251e4762837d0e760fc416e800f02f151e62898ecd064651e41f583ef29fa3b2c3b782432ec256d2a3cc107289a05ec75f8229016e08ec04b92731dae16242c1903b1da23b4c3ff8aa0a2cb144c191810722ca4734761801d28f20e0c92c82f0a8f3136476282fd28f15f9e12194c28fa3041c2898ecd09265f9c28c91cd0fa23b4abf3c1070a263b34bf2857b00d2007c0278ec32fce3b1428d8ed50a324c0476989292402200c07e91fd1286167c2d085431ef21bac76b82450b1258a433a97e98f16479c76357e785f65f4439d892f2376519293ec9871db2041c0e285130482136493e8ec90646459490b8ec300325f9c07294c2afcf01a4939927f1d8a51e478b8ec6a4fb3b642bd97e5020e07142898ecd0926137490089430482200c07e927cafcb17fcbf38ebd2fca144c2498eccafcb041c12081c50322006c28c91cd1da61f441918ec8a85f17fcbf297e71d7a0904a1757e78c0a5f5aa17c107038a06447aa8195285e006c75f83eb070e0e4c1c683910a3247347648ecb1d8e3b1476982f901fa0a2c8de57e58b223b5cbf1c6012faf146c76a57d581ee01e247dc3711d951f46bea97d71cc11aae2bd898d23f6138c3e88ed10d5623ec76b53b186f20cb49d887ceafc31624bae57df8306101abeec1a323a152fe24b84951d9e13ec766548b8122522aa55c3031cc22c6e47f89878a323b4a47fc301100603f41be873b0af652ac47f898716360e82a55c73b0af6480447284df0026518a923c0fd06fa0c0ca8445598ab2491aa35c5730ada3b44769809b100147e61b791f928d60a2c76194ab1d8d4cb6000800b265950fe9258ebca65f01f4730526d832e50fc095875aa4bf3af49dc926c8c1f150c114925f1d9608d411c8ebf1d7a1a4c30792ff8252113c8d1525f8b1202dc061822910d64bb4b6984810ffe1e2c3ce842f0b3e3b1c997894091f715b492f89871266480449f84df1382124400984930a8623ec766525f86e6200c07e856d0f9e1f4c3c5885924be137c90089430b421ba4a638ebf046a08cc7658ebd071e0feca5f525f845212448aa86931d7e08d41198ecb1d7a0e3c1fd848291fb216437248fb8b12026c1b988030ada4b8cb1486930d1e1e2c75f933d046a08ac1198ec31d963b0475e88fb1d8a1cec17d87cf25fe0b5a47dc06b0452200c07e838f07f6039c0838e61061a5f5c47e90851d8d1f4624b8ed109263b340088007001a12441b9880301fa15b403388ab019222a492f8945122a230c47b85430b421ba43d787cf0fa21cdc39d88591d8a5f7476b92e3298e1a043478ebf267a07b4761842f23ce3b1c89993f3068e0be447d57dd81fa200c2d083730dd6216c76a8ecb0a220e3c73093e513460c2476157db89163b2abeccec92faf0dcc07e82f92a123b14401856d062a3b0c01d8079112e2264480894507421ef44e057d585f20c6c1908ec52e9e3b0abe9c48d1d8147fe49f80fb22ca072476a94df0ffe0c7278bc5131d9a141c28c8ecf1e2e1cec24991ff082a2672be8c73b092615ec27257cf887a11548b852938ae203dc1868803263601f2802d1510e0518ee949863a8e931d2480257cd81ce1f849928583101d2cb6596842108563492712c85f10563892b67d5391ac1501e32786511bd1315e3339406985b312c1eb8c5708c230b26cfcd9f08b6370230ec46308c235ca30ac61d0c2a209ab10c6230c5246627cfd621167d2d2e7cf86eb1f452cfe59f8b4aa8ff) (ReplayFast.packedGroup 6 0x24c40e78ed907264594a1793010a263b329dfc1cf1db20e4c8b2942f302e3b1408385131d9a4c0449791bb30323b241b787d11d7a424684881c507d64efca778ec2b0330e4c91658178636141c76781cf0a8a3b647648809207513f627e8ed2a69f18140d5817aa573121c76440159d860fac762806507e23af49a792b9038a3afc08a81950a26141c28c808f0bfe3b347678ed3009215b42499331002960562458ec0b02710cc0f6400f8472018c1f99261240a482c472800f05b94986004800b24c160461c788ff1d89494e2ff873709e23b3c0339252b01f0dac1c183851d8a3b2c14583f3301b0b7445b944caad3200cab4580b845a08bcc03cebd2d6f0fec765568182565ada936c28906ea0bfc16b52518212398401d81111da603a406780c70ad615b42b785711da23b3c76b8ed90c563ccc936875f07d60c2c9288ec4a4df0424730803b021a3b040888ed301d2034411681a1300e3b14937856b0ada60247688ecf05e20bdc79982f907d617fc03a91c12f7549be07481091cc2043476098071d8a0684116803b0122034c068926f1d9e5a0417882f705f20fac03a91d9111e0ddc4588ecb02f60fd41fe85ff2c7149be0868ec1021239840d0822d012201840888ed301d2034c0678d8f0c1650242ff8ed7111e2264449897b128a5ad41bc8ecb1db24bb443587ff24de1b92b40c0e9021239840888ed3021a3b04c038ec5052e0a6401881a1045a018406984f30c2a17fcb108ed528123b5c378888f112622c44b496b502f61aec76583eb10b25a02c04c56b0ada15bc7688ecf1dae58847995807845a0dd483a52c3833206840c78ebca40f0db41a492c3240d601618c831b2fb23982a3cc5ff0c1651e2ab5c23b046e08c475e8ebf1d824d3c7aa8e60a8af0e3c016812f28ae209cab8884d05ed515e08a802d02d6025c2ff838f00da1d5c17882f705f20facc0281791176456c4988895300e3b3cab5915128ae1e643238ed0b00f092404b858f01ce141c074932eb00b3af40d581a71daa600e28d8e60b003249c45897ff07d60fec75e81a702f55ffe89791211d9e5ff639b84e2aff70fac1fd944d1d795fe63158ed6a28315bc8a057f78d3a1b9abf7d0751d895fb63c58344afbb026c76885191da6580e28381ff1d9d56168c8925d8e6e20243fd4bcd80d20424073465387d60fecbee8ebc8a13122476544659dae11943008ed5038e3b0411891cf25aa0fac0cc806101d2122476583fb1d8a0c1403e8899128a14244bd800b05a9142607480d3019e03349418ed30dde12664d987b50b39119676b92d508ca3b5c4b489270dd209dc76082310d6a1a0426e864709263b4476686e10e0d11960c392d5124e1264760823100e2076c4b4819901d213742718077000e124c91f8ecd1132251423285091da5119631e82310dde26cc35a86bb0cfa580c23295848933066412993b304e209dc0e38ed50dd618045e6925d260213744ad8499282e194ab5ac09106ee481296ac18300d606641f5856929ba3984b5a97ef2fda3b3c2b9857b25aa3b4476c8ec501360e4407357ed830e5fb4bf9c4ff1da55ad6a6e8e610176031c0c3819907d65ad4769856d0ad615c47678ed11db213dc7998ecd0e6e1d7c91e8ec5111e0c148e782daad6b53747308569030e060c03584fd1d9e5ad42bc85730af63b5c7688ed90df65fcc04d86e50dbe3b14425868f07f20e4441380e728721e643ab85b72a215fd627f8eceafe7164c0c1819907d65ad476597e500d64ecc96a528386de0dd476492831d8d5fc62c2886b0df61b92b5ac187030601ac2b485730af215ec7688ed71db2026c43591510dca1becbf754dd838a537476997e51d961404767857b22ca0e4c76c54dd830e01ac2b6856b0ae23b3c7688ed90136128c79994dd109e1d7c03f96b4afdf061cbf7808303b55fbe9d997ed8ada15ac2b88ecf1da23b643a58f32a5ab02ec06385690ae615ec7688ed90136039c1c683871d8e3b24145830325aa0b52bf2c4891d81537604d856f0ae23b5c76c808322a14f5e0e3922ea74b4a649d2530380da493c03a8ec3006a0a3401e803325323b323e5c199037648bc76a41ff81f6125c033856b012601a43e58ec92f7a4f5c49b8943240a08a41178231045a08ac7658ed71d7a3afc09481ff29be4bfe76a81c9245d07fe04b856b0ffe200c76c915126e21e2c293868125fe07fa3e5c0fb092e15ac03481090a264eeca6e8ed72fca1f2c117822d04563b2c75e8ebf0392025c76a915126063b644a192010c8e137c2ff873b21425fae1fd8ec48f97144c7668109064603ec24b80670ad6024c3e584df2402250c9028aa106d648da3e5c5132776042419197d701f6125c033856b01264c0c4a0893f126a25ec292836b0f9648b476c57e5a9ba3b5c28993bb1d9a042419180fb0ad6146c8e68ed500364c0c4a192010c8e21742ff8ebd2fc7093c0c854dd8a264eec07d856b0dde16744a192012fc6191a9ebc56b01f6019c04997bd27ae537476b53d78ad6125c90084df0c8e17fc472806927ae08bc116822b1d963af475f809721420fac1fd8ec50e760c048d98ed91d8e21ac8a88447234d4f5ebde8067012615ac07d897b127e146c07d856b1daa4f5c98157bd86d60db41b783731d8e3b1476c829506364ab2bbac8590d75537611886ef12f624fc2b6859d27af))))) (q (q (q (ReplayFast.packedGroup 6 0x30bc03a800927e130bec1d8061031208a40798023250a475c75f837f04923b2a0dcced50c0661220c2c189019e03841779085003a0a5c28391cd1d9e061400a9312830b3b1c1268247049e06140e48ecb1d7e112476b8ed50866180461741898452033c07082f91de23af4126824f04823b2c76b8ec103720624c1b82f505de00748e681c91daa4ab43768ed90afa216c28987531d9a6104767583785f206e40c48ef1304a3af20dccef11d7a090476098371cc206e4beb5837b06e3bc617c984d1de239840d38188b09b0be406780e105de0074c268199239a60ec730584d85f2062428382f901c20bd43a68ecf05f206248428ec7012208a476c857b06f20054760851b0a323b54769860501f6579a778d84d0e6e005476082f90e9a1d4c76c8ecf1de2613e0d297d69de3144c76683eb002a3b044c3857b092603ec77884df1d9624b4124825122b64ea42a78ed6b09b0be406780e105e20bd400e984b87d647340cc9845802a3b0428d85130a0e146476a8ecd1d9e3b4cbda915d10b906260708e6103124f94c0e41899cc2018411480cf01c21cdc3a687530ea23b64767857b308a3af41268247049e09047658ebf1dae3b041bf885b011e03cc84988a311523b348fe896f0fa61ffc0c482ef210a0a14763832b068e0e641da8ec88313036c06a82eb06160fe40c493a51d8561163a68ed90ea63b3c2bd984b308a6122c25ce6101c20bbc146981cb08b3b3c305873704520facc22584781c20bc4af08ecf05de0fac39b8229308e3b5c2bc98291d7a182cc225829849a0904c1458499dae611e12882453053142476056c99cc208a41468ec3007660a4b648ecb0486093412482511d823af49d48ed701e6180c03a91c102ed5b26730828d30520a54763829708b2611c760823f1d7e1124b64584788b21422c14cec3061260a4764584582f6610e45d89312f414ab607092ad03061d3417a52ad819e03848e6801d25596106300888b0d7660fe4b6892cb07b3b549dc81b704823b02c1dc1b51d820904c1cc1a71d7960de75e8241036a3b02c17c57b0ae213f4767520da41a3b22bd0c60b09c50c8680d8ec685c70be419082431d820b8c0d08517b06a3982190cecb0642145a929d2531d81552e44788b12691145e73081a71cc23b2c1bf85091d8208fc1228ebf1dae15f428b803b1d860c4489b80f51d91145e11f93a905f25e849a442e384923afc04798351cc260bc28b82e32a9560d618b946c8a2f094476b857d04923afc04793a90452038473080f3305e5b4428b8eceb05f0dcca7740238f7e0fac06780e105de421417a828d1d8e3b0c0488379305e0b8c0118e60b05f0fbc7655829819e03849164ef184520dfc2bd8ef10c163b5c1258ebf2752023c8ef4ef1a6a63bc4048800d1d8e139439b93f2a4af495c75f579f86aa0ed2aa5c28d1d85494e2458ec8a26f046c047822907de477a237d1ab08de4f1228bc08f1b0a2284301803d1daa13dc76642e384860944760979f1dad008e171838f0052007400a91cd00463b3c28284ef2a95008e00e82e3002a3b048e682951d8e3b641bc809105d60a341c7802d0e6e15ec01184e30a2e3af4c1487510a324664769913701f63b5c11892528a2f066400a8ec102d608b49a980fb0a2e3b4a011c02d0bfe60a475e80230c16094476b4173852a3b1c048828d1d863af4c17838f0c163b5c12882850e6e01c4c188ed90af6008cc1a8ed102e63b4c9d981111d823b2418491d8b06b034c1758295052e0e3c128871f3066581c24158338f465d72011cec31d7a181476a860b1dae0a14014802301ce160c2c48ed31da2600c0b9c49700ce00ec8fd91e3125205cc43d58318e9a0a54763828d1d8617fc0188029004660b4767860b0c0a3b5c76a859122a221ac128926f27c65fc4089582f852a3b1c1468ec30bfe00c4014802306f23b64c1591511dae182c767875f305b163c279582b86f23b641b68ec90e9a49bac14c24d032d609e4a288bab04b0054c11cec130430fec284581fa7de60761858ec2b0370434952454585f20e442c9831b06320c543a68e611d923b0c01d942f1d9e15b4bea888f11de249c458891d0a8a038c7aa97d28a8b3b241c887f70f16479c763912129e60fac76884970c8e149c34085451d7a60661fd927c8a8b17fc7648e6100da069c2a2860b23a23b5476b8ebf049619d436f86fd022550be01d874d0b2613e4a178ecd0f165f5444788ef123a479c76394f31da23de42b584950a49605e40194ef86323b22a17c3910b1e1fda9dfc4a3013601bc3df88031d921d4ca5e93f329fa3cccb7a93aaa573012424980fb0ada019c4a189452402217498084df1d7a17fc30087371dae4fcc1278ec701220a241bc887d11560454c058196a1230054be9503b8a263b3424983eb071e459408480151d825f740d1822d00d207fc76884df125a456c0bd81750c164ea481d83b11dae092c2c489829003125c26f47d187de3af22a2c60510010c8618b92b8839f14147674015820e141c76781cf002a3b6476583211d920c8c4524321af7a151476283210fa215b44c347d18a263b342a28ec5039e3b64bde942f26021f444978ebd23764242190c1cf1db20c8476185190a260fb4a778ed31d9a23ac2b68493126250bc26e4015a77e605c121832306423b147618287002a3b241b794ef11d6) (q (ReplayFast.packedGroup 6 0x542418c8ec4a287043407b802329860ee40e387ff1daa1804375914309c54bbe39d8ec506320feca7e52eb81ee15ec0338379012225ec44792eb25de1cec76293ef1d8600ecc0f8078a5df02441bc857b25d6019c07b88a9237622ac498897b111e008c43f898d2f42138c0038ebd0bfe48fcc0f81991d8a5e940ca52eb80ce03dc455893112f6223c011873710fe2634bd084e305f2001c75e85ff247e06640c88195005a006c1e9812d06164dec76183610585480e07b8067002a144c7608ecd0462480a956d3f305e23b1c142927b86f25b821dac0f700461cdc93d8e61255a3b141c1831927de4fcc4ae82f1076a3b0c76385910b120a141a3803b1db23b441bc8793065a23cc449830b00f14ab693d8e610e6e15b407b806700461cec76c8591070e1fdc976878b1d964ab493f80e71d8e025c14588f11d7d4ab61bd806b1d7a08e483a527b8046005476097dd03fe3b442c49273179a3b141c3873b1db1142606885890f3a5aa4bae88652ce112669a984dc864305ac0ea42cf80460dac1b98bcd1d91073e8dd9440837348f476640238a123b4c011856f3091008e2848ed301ee08a41908ec1059e3b2c126824904a23af49d48ed70dde068c0118ed50c0605dc45d89450931008e0118e610372073a167c3212fc9091e0d28ed480470c8476085091da603dc0118ec5059e023c00080091d7e091c1248ebd1d960684a7b9342a41b01f444788b125d50b3e1908ec10a123b4c07b81b91d9e008c762920d1db21d2c27c8ecd059e0dec1ba836f1d963b1c7648251255a587476b923d1ef21bbc97742cf8a123b4c07b82cf00463b14114927aa41b142476980f703723b3c0118ec500ca08a4c1d837d240a224c237d23d0a2d0c862848ed301ee008c7628229002a09041218e611d7a55dc76540f781ee03ec17142d3802a3b02167c1b91d9e0b3c168c5071cc10b3e16880231d8a0dec16982cf1d964ab4778846e85a306e4767832105a2145e27c8ecc85a360f40118ec500ca08a401e923d0a2e223c16888b112f6023c0048ebf02ea091c75e43218372140c76741b98a123b4c0118ec500ca08a407180e10ada06e475e824d048e093c1208ecb1d7e3b5c760837b011e1bbc07d9205019225ec9008913127e4c3c73091410b3a1ffc90686011daa51ec76c949f0e6e1fec42c850f1d9a00f47bc89a329e60b44190549f89be124c2878ecca8f71424769930f1cc2008c762806503723af41208ec101f615b41238ebf011e08a41268ecb06f64814449920130761cec91f800709bd4f4e1828878a41b008c76281b91d7a0934765837b0452091c75f808f0a123b4c1208ec101f6093c76b806522821ffc2b680c912da481490086ef01c6038490686baa61f1424769856d03723af41238ebf011e08a40118ec500ca090476080fb049a3b2c1bd80c912da4814900824f1dae038c07091410ffe146c76a860121f2483627193dd10b21cdc3fd8ed883731424769856d00463b1411481b91daa483476080fb261e182c76b825104963b2c75f93a906f60fcc04791df0342600a987c5091da64834760856d01f6363c73081b92fad48362848ed30ada008c7628015047e09141218e611d7e3b5c76580f70c1626920dcc5091da615b40118ec50c0a06e47608015047e090c7308ebf1d9603dc4d241b98a123b4c2b680fb0de206e445d89450b3a1ed4a6f41b9834a008c76297b5241a06e2284c5090a323982284c5091d96094476b92ad049a3af412493a904863b04079850b09fe3b34767803d29ee5282284c5091d7a0904bf24509b076008c76283f306f608a498785091d8203cc83a530f80463b1445c91bb060a008c76283f304520384a3d80ff236603d47618ec71d9248d61aa9234a55b090c1268ec103423af228bd83d00463b14032822923ae023c75f82470492145a92bc29b0689145e92f8eca83730fcc7654189868a1504217930e804706240118ec1002a0904c1c8e608047008c28b81b50313008c0dc88b124ae3b2418b81891d965f9412087d10a11499607c80f505c73b0400a8e60831306e44588189004608a41268249241a3af49d48ecf05c605dc76c9831275d495e24684871d82090c765520d8452093412482511d7a4ea4a4f8ed68373008c44781b9030b061473041b980460c6418a8ec91d8603d4927418980460c540dc8e6107d60624761803b00f6223c458846f1d960fac45897e50a13090411f8ebd23a23afa237c243049a092476092571d7906e60118185802a60d47604023b052062475e85091db2061401181b8830b3af400a8ec1309e06141f598451d790d3e3a982f083733af40c482291cc260ec1a780f308de3b540dc93d31de3456c44a807c8a133af428498471de244de0d38e609de33af400a8c2f83463b02284cebd019e0074284984b0309142675e8e610a12398475e8253034211bc76a81d32d9114260d3834f9d82090c76582451dae08fc75f80e1069e0bc417798470e6e0fac76c91d10afa0dfc45c913712de03d4906434f9d82090c765823f27523afc142828d052a3b0c763834f06564994479446f9cc2062407981a108de3b64c23828d1d8600ec03a888f11621424114824930624ea40bb446f9cc206840798189045260bc0118c2f0002000c01d91df1d860dcc1bc85091d9211bc7634c2f8342062401180f30452) (ReplayFast.packedGroup 6 0x3b1c3cf82cf017e031c06180b9022a006c1f583d307f60ff4ab888271d7a3c8cb1c85db02ea0b9c31c88bb277e150cb43516f818202fc28f916f07a64b5c76583fb26863b641b98ec9297a1e829a1cebd005e1d7cc1685d728ae04ca96bc3d3018202fc017837f06ee3b64763875f0f364a26ab8982ca4eb111c75f516f817e0dac01688fb8ea60bda169c31905dd030605f82d31db20de4763952506fe03021ead16f02f90b4e05f836b022a00b4169858f0b22162c7678ed71da20f5417b83eb11f63af4305854f22df457432348fb805a02fc1b583d505ee04b420083fb1d9659f49a143d585a6163c767858b1da2125c2c88ed7017e031c08a802f00360084013873709be24a445f88fb085e0f54a2788c702623afa47dc2d30fde1cdc2c58ed10b223b5c2c78ecf017e0dac08a802d00460d1476383771d96121493a83eb26b23af2169c0bf06d60084013802d0046039c16983451d8e0db4764874d075f1fdc1d782f085a7009c1b580210046039c05f802f003600b41ea82d3118e0bdc3fb82f10ffa0ebc23888fb1d91231e3ab970a85a700bc013802100360f5421780bf06d604540168023025a176c09885d71d7a150475f8ed105a61cdc3af8ecf118e4a2496b8ed6918f11348b7844885a70bdc3fe847128ce57d205fcec506f60dd47658ec7087a3b141b78ec90046009c1b580bf179a39841bd8ecb00424f3476092831da60dd4763837d1db2031c05c802f005a0d143cd847b23a60f4cab8886b27561f9476b812d305a3af4ba08ece817f3b141bd8ecb06d6008c05f848106ea3b1c1bd80c1887a3b2a05fc37d1db2162c768858f1d9e125c2c88ed700424a0c76983751d8e0dbc764837b1d96031c06180c1017e0dac08a802d10b21fac19f834506aa10bc2238ec31d7e0a1c341944f1182231c43e897100761ae473086ef05a54a0e1be8ed90046161494153ab90ce1e6c41352558b161e649ec51b18dd615bc07b894512e216742a1863909f21a0476686b30d69452673086eb0ade03dc27c8ecd247a1acc447889912d2251435a91490d02150c31c46b380de1bac07b823b046e08c411e8ebd1d7e3b047658097025206ec91e8899128a4c3c2518587279a3b248d885ff09e2161c01e86eb0ade03dc91e9255111e22643ff880312d2251476c914925be150c42c86390d021aca8d8c02309e606443a5819925263b6230ac06100de1bac31e856f01ee008c902897b112624fc91e9149261e06649dc85430136128c2c386390d0259242ff84f30c2a06543a2801b0bb630ea4a0cecd0c7a03dc2c98ecf0a3a019c300801526023b0490082312409185603086eb01ee008c90296491126180c91e8ebd0332064214bc9412c423b5c14b82990c2a3b543758ed9052a3b1c1bc80910ae203dc27c85071d9a398403093412756174c8cc862f1d7a4ee411d91b124794d062b885931da23de49878793092a5e9a4a0c03109e63cccc1685690b1a3b4476c8ed712823b1414a8ec70f26140c28384f91daa398476693bb0dd61254bd391489283163476b85690a06141c27c8ed51cc23b349dd86eb092a00f48a4934112820bfc49a8ec30a4a0a3ca4fc7931d8d526e1be860b0e766032a3dc06300ca5fac75e53538ae215ec2bb8ed31d9e3b4404d89929de33bc40ba534386ee3b1a008c2391126018c07b96b51d8e223c4938009002225ec1bd83711d8a3b249a18e6126a60c649f953d58912043476053538e6e1d7c4c68ecea6870c5c3a693f2a57308e403180f70342480c91a888f1126249c45897bb02ea17fc0048011237a3b64bdc8ecf0ada2634b5a873727e63b1a91ac0f7247d480e11c806301ee00040038003007605d476188bb23ca4fbc4988737131a3b3c3af8ed9237b15c41bf92048f970194145809101ee0c141f691bd23663afc47293d52d6a3b5c11c8ebd02521f2c03e48859d8e3b2c44791cf060a4c423e3c381246905961818164840b1bbc1188ecf0ada081439b873b1d8a0c8c28d93ef1daa3b0cc2092b90f8a26ca102c6ef0462094c3508ecf092615b407b85930046137c496920112da250c4d9851b1daa1c2430098410d6a1f1c42d8681240622147658091154e3afc7638633088e0812917cecd1d9e124c2b68067013603dc0118589245e3b649a18ec126a601a40848bcd24e649fc1c28ec51d8e3b2c39d822f2f2a5ad29a9c09b0b1248bc76c93431d823b3c76680231cc24d4c39b873b1d8a4fbc1c19273297a0c64761805d27e653f41788ec7005a49bcc1994c11d794d4e2b680f7036a424a9a1cecf0ada03dc0118015021a39849398ec50e760df49e9522f8b123b3c766859300460e1c5e68e610a3a20249178ec1021a606c93983b51d7a46fc762522f9012008c2c48387179a39842b680f726861cdc849819903423af4035861b245e461400d802f025a1d0c61d5343807a124c2b6806701ee53cc9768ec71d9602441178377134648144518893247a06640d08ebd303e48bc762811529354c3e07b85931da23de42b5859ca4270e1c90952ef81e606dc91f52eb802a398476283051d8a1cdc00a8e610af606ec97595ab28ca47747658ec31d8e0e1491a52eb91d6473c498888f09be001c03d5209838e48228a1c0f70af60de4975823d047608c47658ebd1d820e14977873722854bbe1c280f70af64bbc8a1d14305f2))) (q (ReplayFast.packedGroup 6 0xb411a81eb04f61e3446187e70ad2163c2c8858b11563b3c76b8ed112761a0ca2784970866097c29347e783d604b40958749004e008401180e70f1a230c0f5827b02523afc11a80bf1d8a04b40958115005e00b42df88f50fce3b44453946722aa3b1c34098128fcf00bc0f588f50f9a3b3c13d81291d7e023c05c8235017e3b14032812b025a009c010802301ce16fc455893b115223dc01684970fce519c763828b06561ec447847e780ca008c3c585270d02244c413879b0fcd244e432862d0dcd23d60f5827b02523afc04780b9046a02fc7628065005e04ac09680270042008c07385bf115624ec3c688c3022a00b476b88f51da21a0ca2784331d8e519c3cd878b104e149c24b8ecf0c5e60b247acebf114e239e34c8540914f01943c5879d0fcf5a3476345bf8b7e3b5c2bc85751d9e3b443abd82d24aa5f222dfc0230f9a3b3c2b68ed30b7e15cc76845bf8eae16dc2df962928721f64413862d0dc91f36315982c8f1b07ac13d81291d7e08d405f8ec500ca023c096812b0172032435c8ed70f1a15b42b58ecf1da218ac3ad8f328f1b07ac0948ebf046a023c05c80bf1d8a019413d80c9004e0084011856901ce1ae476b8ed327664a4492947578fee1fec3cc8865104d1ae62b7857905475fcc767427b8042009c01180e901ee039c2c28ed283d704a475f8235017e3b1405c81150042009c01680231db20a8c07480f701ce3b4c2c085830afe3b3c76b8ed10e76216c34187570c023b540f5898912722b744d6825f8f16519c76341eb81ee3b4c2c18ed70afe3b4434180bb118625b40f586b9040e1ba412f827b1d811d5e9ef983f13550a8e76c81291d7e08d405f8ec500ca023c05c82a30ec222a40649205237625b490087570bfe1e34767873b09ca004c453478d8bfe04a475f82350042009c011862b0c3e3b5c76a885b135643e434086831da63b442d186388eaf04a475f808f017208d405f8ec500ca1d84455893b115225bc8dd878d1dae1d5c39d8ecf1e6613fc76884f91da61a0ca668ecc8eaf216c05f8ec5017200b456e878b28ce3b1ca2083eb0ead1e3605f8ec500ca04a475f808f017208d43b09205240222a48dd802f26423b3c39d83ed05bb4bdc16e4761825604a42be857b0aee3b5c7678ed122ce3cca151ced9017e3b1403281290042009c011873705462134423884f0eae1d842b4857d0ae23b5c769912d0dc91d863c587371db23afc11a808f017222a4064896f11861f5442d8ed72e7208d408a80230dce1a0423081ec8eaf04a475f80bf1d8a04ac05c802d28ce3b1c1f6875685471cdc76c81291d7e08d422c80bf1d8a0194047812d025602e408a802f003600b4413871b0e26519c7638449051610cc3b0832b065e0d1c3c98ed10f1a0324a4588c305f207b416186811d8645541518ed710ea216c6e0478d805e008401380230ad215c429e85a31da51d8604780b9022a23d48fe88c3114607b42bd85770d023b3c8b18ed08eaf08d422c8065011e0c9c2199441089235d447388e5122648143e6901a817f008c05f817f07f63b2c3ab82e7090e122476494c31d811d5e3ab8ecf017e0fec765818b080204a475f812d0042009c011876101d203dc0738ed30afe16142c18ed10d3e3b6476b88750d06216c70286010a2a3b523b0c02d05e20be43ab8ecf02523afc05f83fb1d9608d404780b90ec23b4c2b684871d924fbc18b8ec31cc200ec4d1476182523afc05f83fb1d961d5c767802d05e21d8476c8021004e008c6c597e48ec3019c11a808f0172008401380230af622ac49d98051da61d8407393b3022251da3b0ced30af615fc2c18ed11dae125c341878d0a4d1d6618c97d88eaf04a475f80bf07f63b2c095812d0802209c0bf818b005e00b43ac82f1305a3ccc2798ed91da216042c68ed31dae1a7c43a98170d06216c7148b730f0610ac71540bf825a04ac01682f7017e3b3c167c7590ec2209a05fc12d025600b417b88c71db20bbc0948ebf0172136405f81851cc21d5c16782371dae16242c18ed11da62a34bec475781ea53ba169c527085e5fb2167c8c7030a398476c857b05f21cdc047887e830b00541919476817f00b41778185004e008401180e701d204b4095802d05ee231c76c857b05de0be439b81291d7e023c05c887f004e008401180e7046e08ac76b8ec127664f24bec40b986d60b4c76c802d017e02e43a682f68183008c2a7817502fa3b5c2ff86050dca3b5437e8c2e81730b4c76c82cf1d9e030405f80c7022a008c1f583d301721cdc3ab87e50fce231cab8812d0bb63af43738ed73086153a05cc3eb017e030c05c836b022a00b417882f906323b241b88ecb07f63af477890911cc13bc60d38ef085a7030405f836b005a1efc1b98ec905a64d5c81dc31905e12a3676782f705de46ac39b82f906463b0c5468e6085a70dcc76480bf06d600b416980c106f23b1c3cf83731d920dfc76582cf1d9e02fc06380c301720dac08a802d07d60f4c1fd83fd104e3af40988ebf22de1cdc17392d71cc2146481d8ed2a5af069c84981751d9a456ca6d889528123b0a8b7c2f127de0be418b8ec31cc200ec0d39284859f030405f916f1da24a2476c837f059e3b2a944c02f005a4ebc3af879907a64a22167c36b017e00b447d802706d6008c1b98ec913263b4c8b78ed10b0e00849e680c106f2) (q (ReplayFast.packedGroup 6 0x22a48dd802303d63b3c39d946323c2004c00283eb09ca475c2ff8199032907ae07a81291d7e023c05c89a3007a145a0c4c1890ae215ec151418980ca499407a80bf02523afc047812d025602e401788a92376062476581eb1cc20054c0a41eb81ea04a475f808f017202fc072802f03d63b3c39d94ca83d718ac279873724f10626072838b1d8e0a2ca3181891d9d03d605f80e501a204a475f812d025602e40178021004e02dc11b822b046a3b5c7608ecb22a200549e6838f1db239847648ec506060624a848ece817f04a475f812d025600bc07a878d1d9e02fc11b8ed7031318ac8ac84f2817f009c010802301ea039c0c48ec1276610f476c981b1d9215c416980e903d63b2c05f8ec502523afc04787e723f106263c68ecf087a3b640c485712fe506260948ebf04561f9c2df8ed1087a3b6416980270042008c07a80e701d202fc7628065011e02e408a802f005a032445488c312de1d3ca4587d51d8e1e2c0c447e78f1a3b3c2df8ed102523afc047812b01721cdc799861f22ce13e427f85071daa3b5c7668ed30c2a39823a7c1291d7e08ac04780b9004e008401180f501ce03a405f8ec500ca22ac4a2878d1d9e16fc768843d1db204ac42c874f0e6e1f14799916709fe3b5c4d98ed28e9f02fc762806502523afc04780b9004e008401180f501ce03a406488c30f1a3b3c2df8ed105a607ac765812d0256045401791e129160fac7638485085e07b434085410f3e209c317874f09e51e3621e8ed905a6009c010802301ea039c07480bf1d8a04a475f80b90e7615ec3c645bf887a3b6416980270042008c07a80e701d202fc76281291d7e02e42bb85bf1d9e1cec3c6c78d1d8208ac732478d81d21af600a95091cc116fe2df80f5025a04ac01786bd09e6211c3a288268d7b16fc42c843d1db215dc0138021004603d407380e9017e3b1403281291d7e023c09580b90bfe459c76b82370d0603244b686bc8b7f10f476c8577004e008401180f501ce03a40f58ecb017e3b1403281291d7e023c09580b9022a16fc767878d0316459c2428ed7085e08dc8e5944e8f1b16fc767843d1db215dc28f82d3004e008401180f501ce03a40f58ecb017e3b140948ebf025a02e408a802f09e61cdc45397f71dad16fe21e8ed9017e3b1439d88f0887b0b4c0138021004603d407380e903d63b2c05f8ec500ca04a475f808f025a04ac05c802f0fce1fe43c588e71da223d43c685bf104e1e6c2418ec707d6062c14591b311c623948fe8935240a0cbc0f3843c8f1b008c0f5878d1d9523d6011812b025a07ac76587f911ce3b4439b875b11e23b3a473c7990f1a209a3fcc7e705a6009c010802301ea039c07481eb1d9602fc762812d025604a405c802f2da61fe439b875b0ffe3b3c4788ed111ce14f42a185b7258e3b4c1f5856d0b3e4b2c16d48f185a6009c010802301ea039c07480bf1d8a04a475f80b90ae639941158ec1002a21e473048a780ca023c11b91e101920fac4618485085e513a3f3c2d3004e008401180f501ce03a40f58ecb017e3b1403281291d7e023c096812b01720454017802d10b2219c43588271dae08dc4538ed10aea1a0c06488a91156230c4b691bb1276513c35e842f0bfe10f41a28ec725ba46ca21ec78b0e36149cc1684971d9d0b4e05f8ec505a63b3c283869e85a7009c01180f5017e3b141698ed929563b245e6869e85a702fc76280f503d63b2c096812b0e920b4c763843d0ff61ff440488070f3a3b247698ed10606398400a81ff1d8110f6095812d005a4eac21e42d3805e04a4095812d01ea009c010802301ce02fc76287490b7e03a40f58ecb00ca3afc04780b90f1a209c3f3886b1dae08dc455893b05a63b44453c79911cd1f9e3fd880906023b223c6c86707fe120a169c4970d061f9a07ac0bf1d8a01940948ebf011e02e42b480f50f1a3b1c16988f11d9e229c7638f170d3d23c616980bf1d8a03d43c68ec70ad201940948ebf011e02e42c685870b1e3b5c7688ed9046e1a0c455893b135e52fc34fc3051cc10b4e05f8ec501ea1e34763856900ca04a475f808f01721a7c767858d0b0e163c76b8ed11db208dc3418793115624ec169469f817e3b1407a878d1d8e15a403281291d7e023c05c869f114f3b642c8858b1dae3b4411b8683092e22ac49d87e78f22149a34fc28b0ad204a475f80b928c61cec475948b126208dc3f38ed7092e16a62c48ed081eb02fc76281291d7e04b401180f704f63b4c76c85810b0615fc7678ed70d3e3b4439d8683114e398407a80f31d923b049048ed50c024bac70081810b524af2453c0f7130d1e362b480bf1d8a04a475f80b90f1a08dc1158ed71d8216442c680151db23b3c730873b27a51e362b480d303d63b2c05f8ec500ca04a475f808f0172032445492051156230c8dd896f240224ec12f8ed90f1a161c767873b0fce004ca3182f929563b24453878b246e1f3a453c02d087b10f41a247e78ad2137a3c6c1291d7e023c05c8569017e3b1403280c9118622ac49d825f1db248149008115005a3b443f38345085e513c3c647e79da23b642b4808f01720194455893b240a48043c582d30d061e3676b858d1d9e1cec40042d38ad2149c24b84950a2e3b3a12fc569022a00b42c785910b163b3c76b8ed10d06513c24b82d283d702fc762806502523afc04780b9022a) (ReplayFast.packedGroup 6 0x3b3c0c28ec50e76019475e8233022a008c1c083851d8e3b2c145980f08660fcca4d85ff0c0a26743298ed71daa238c07b88bf1da652bc0f6476182a63b3c0c28ec50e76019475e876107e20b8a3b0c0651d7a061476283f10ca7054c767857b00ca3af411980b9011e018c4558931115246ec0c28ec50e760b72171c1531d9e019475e81150042009c01180e901ee039c76985830afe3b5c9ac8ed0830b00b40c282e324ca3b241c1903a85c70b8c0328ebd0ca60e241c783831d8e3b2c76483ef0311194e3298ed9011e019475e82330172018c0ee818505c603248ad81531d9e0454016802305ee0bc41f583d3300a482c2a781331da617fc3028ed70bb63b542c186fb0dbd194e04780651d7a08cc05c806303ba061417180c922b65c5c0a98ecf022a00b41c882f707d60f4c2a78ed70b220304435840685c7054c7678021004e008c2bd85790ada3b6476b8ed30722362c9489476830b07740a98ecf00ca0084013802d00461d841c7878d0ca63b240c282ef07d60f4c09985db0bae0b8c2b4857b0af2039c76c8ed710d659ca171c0651d7a08cc04780b9022a477c8f981a305c506163298ec90ec20e3c3c680651d7a08cc04781531d9e018c05c874d1db206142bd83151cc225ec761888f034e493a329c02d0ca60c649114653811e019475e823301721d841c7878d00c6054c76787cd1da615b4064915b022a008c1f597fb0ca6477c2a786051d82066476b8ed5021a1f4637e82808f9b1d841c7831924911e3639b81531d9e019475e81150042009c016802301d203dc93280e71da63b242c1857f0632488c76b8ed107d64d623b0c06503ba5c5c016876124ca1e323b0c06503ba5c5c01687610f1b3b2418c922307a6101a3b0c0651d7a1cdc765874d1db20a8c03181531d9e15ec11980b9011e22a44b781891d8e07a421795250f1611843ea41e982a63b3c0328ebd011e08cc08a80b92416181476a860b1dae477c0cc8063114622fc24581e91d82081c95b418982a63b3c0328ebd011e08cc08a80b92416181476a860b1dae477c0cc8063114622fc984820709164adc760415382a606243a98ec48eb71604769475780ca0fc475e45bf870a0e2c7648ec724ca0c0ca45418980ca3af41f88188848f0c14762417780ca3af40108027004605da0a9c1532fe505de98381111d9649cc1f98ec482a700bc12384f300ca3af401080270b2603dc0a98ed70c32141c73093b902ee0314116823904663b047658ebf279a3b2427c8ecd247a22644a2846f0b3e150ca218f7888df1ffc40192ed1db10b4601e80f72472167c7688543288505de017824709e6054c76b861900ca141c73093b901ee17fc75e811502ee456c44a846e82a703dc0328ebd047615bc168802f048e13cc2ff80651d7a02e408a85bf02ee054c49545bf80ca60e221ec4471d8d091e0c483eb00ca3af401680e505ee0fc4762418980ca3af405c8115031215a42c685870b023b5c7688ed30476024c07b920b0c0606e62818ed483130194123915b112a141c73081b91d8a0624764843d05a749942374189804e00b40118189070649cc4c9935305a63b4a0dcc5071cc2091c8ad8895117246ec05c850503723b2405d81888373019428184f9277206e21d7c3af00f114161818165075f001416a424780ca3af42828ecb048e02dc062823b045a08cc0c48ed71d823afc7648015025e04c473083af1d8a0c0c3ab85bf2fe51d5e0328ebd022a17fc30c93b902f116fe0c48ec9017200bc01184f30e6e1d6c16d8ed911d6200c4a289150b421f4c37488fc875f02dc1c783ae848f019475e811502ea091c89b450580ca3af408a823902ea091c730843d8a064ee2123c0150a0a091c760418980ca3af403180b9022a00bc2df8383070a0e047628ecb1d8e08e40488189087a48123a7c8b7288116fe0328ebd0172045401080270046039c5e680e9021a398476081a1045a05d48ef8153a2b600040a943af804e008401180e700ca3af408a802f005a08ec11682331dae3b0475f8015224e04bc73082cf05e213cc17c85ff0c324ee4bc2807c85a715ac76c8ed10ebe4a241d742a380ca1f420c4d1e511ca05f496c944082571d2c76c412987221d7c07ac2f709e60fac2ff944c817f231447b88c111ca0a2c1f9832b072e0b52032c0b9022a00bc094812b025a3afc04780bf01ea062476c838707260e341c88ec91d963b1c76292650866019416982a31d9e1f3476b87571da2513c2ba91ca854702fc0c48ed9070e3b241c88ec506020e4c765838d1d8e4c4405f81891db20e44762806502523afc1c98ecb071a3b1c219828b070e3b2493280f501ca023c05c8115005e238c47291fd117e481419781ed0ae61e2c15142d383123b64096812b0e91062605f81891d920e141c083831d963b1c76282d311c616fc39b83ed288116fe16988e3017e062476483831d8a0e1476583811d8e16fc76783ed133916fe05f81891d920e0c762806501ea04a475f808f01720b4c3b088a3087b03dcbf942d382523afc05f81891d920e1476583811d8e10cc1c18ec5051603d407280b9022a00bc8fe88bf065e07b43c5879305471a042a08ed0831302fc0c48ec5032b0e3c93e418983120c0ca5581eb1cc1062693281891dae15f40ca8e61163607ae2838ece832b03d403281291d7e023c05c92052402)))) (q (q (ReplayFast.packedGroup 6 0x2e4031920511ca48040608ec502a60b74767408b84f6030476281531d9e019475e806301721cec04592052402239416e408b82a63b3c0608ec50e761efc0c48ed7017e3afc0178021004e008c048809301163b1c76885890d26150407396730f3e562a13dc0c11d8a062476b80bf1d7e054c767802f0046039413d809101263b1c768838d0d26150476c86e70f3e1cecac5808a84f709ec76480d101823b140328ebd00c602e408a801b240a477c472819905c63b641c68ec723660be418191cd1cc10b8e0a98ecf01721ceca5582da84f7030476281531d9e019475e806301720e1c1c08ed91d8e1cec04891b72881030606083831d920e3c765827b30290a8e05f8ebf02a63b3c3408693135a3b4213dc0c107123b1c04880b907063b2493280651d7a018c1c78ecb047222ac49d83911db203940c48ed7017e3afc0a98ecf04f617fc3028ed50dfa0d148a68ed10d0226b213dc0151cc203041c18ec924ca019475e838f1d9608e41c48ec7012203440c48ed701720454011892b019306643e893b88183062476b80bf1d7e04c409780651d7a02e408a8021004e00b4011825f0182032476c88c703d2164417b80e707d6482c11c8ecb10d6515c3ab96728193030413d81891dae097c0a98ecf00ca3af408a802d05c63984064873709c624b4498915b11320a8c17783eb034e05e2151c0651d7a0be40b7c1a700f903261718e6102a63b3c0168652818309ec0c48ed7017e3afc0a98ecf00ca3af405c802d0bfe181476a82a302de030476c82e31cc2068476086fd068a3b448f198050e6e0bc2060c0651d7a0a8c0b7817103123b5c12f80bf1d7e04c409781531d9e018c05c8115005a231c0f4859105ee03248ad80c110d6212c20342a385463984171c0bf1d7e04c4017801b0042009c016831b05de0bc43a38c3a8547054c76780651d7a181476a85ff04f6062476b825f017e3afc05c8115005a008c17182a3045a08e47608ecb0dfa148c3a786dd0eaf07ec240474f9db2062476b827b017e3afc098812f02a63b3c0168869104e1d1c329c75905e1148e2c8886b27c50d162c4978285c7062476b80bf1d7e00bc011809300023b4491f85890d2614ec44c86df0a86251493842a380c6477c45588a107d624c400382f70e6e263213dc1891dae097c05f8ebf0262054c76780651d7a018c05c8115005e0084013802d00463b4c9ad85831d82039c116810b1cc2068413d85ff0c0a3b5437d86df0d021a4c7688093092e228c4508935007a00ec2918ecd1d86150c99e427b82a63b3c05c807684bf0084013802301d203dc07385831da5062601681891d8a097c1c7827b07d60bbc151926529dd0a8e05f8ebf04be09ec1f5802d03123b141c782f7026204bc46383bb1d8e024476c873705de019475e823b02a63b3c305806301720454010892b115660144988ed313363b440d189db1d8109ee0c48ec504be0e3c0328ebd0476054c767860b017e3afc098812f01720454016854f117624c413d920b0122024c0068ec71da2139422387372a4a0bdc3cf83fd104d09ee016926505c609ec764425f83123b140168ecb0546097c9328ec907060b8c13dc7372075097e76581531d9e04540328ebd0546153c45d893123ca0624762823b0c1602fc75f812f00c602e4016920b2d6a003476384e507121cdc0f482f71db2101c9cc884b10b62aea0f8c7371df106263ab81891d92054c76781f11db21cec12f80651d7a08ec30580b9022a0b8c930920a84bf054c76780651d7a04541c083851d8e3b2c1f9874f0a9d07c60c48ec900ca3af411d81531d9e182c05f8ebf01720454011838704f607a4495920b04be06641f583f31d823b2c086847b03e209e20f4c0bf1d7e00bc016809101263b1c0f48ed084bf0624764838704f6019475e823b02a63b3c30580b9022a16fa0c4c0651d7a08ec0a98ecf0c1602e408a92650312398400a8ec1068a3b6412f85bf834624aa12fc02d0122024c7638ed104be1e74a564345a4ca019475e823b02a63b3c30580b90e7652ac0c2425f817e3afc22397da831349940c441e98b161e741a281fb0a8106260328ebd017208ec83a4185a6ca2c7c27240bf817e16fc76c81851d8a019475e82330172009c011838704f606245e690751cc106262df8ed900ca3af4119808f02a63b3c03180b90ad2162c2c888ab1da23b5c49884970c16137205fc0651d7a061476283f11d9202fc0c28ec502a63b3c0328ebd0042009c01181891d9607a42b4856d22ca039c9d98e61131e3b020f4cec903123b2c93285bf1db2019475e8233011e054c76780b9022a00840138023241617fc30586051dae3b542c8915110d65fc49f1851b0225062605f92650b7e3b640c28ec500ca3af4119808f02a63b3c03180b9005a008c32988a3134a06240f488bf126a17fc30586051d8e10bc76b8ed504be0d143c5879d1da2125c29386810dbe1bf4c0a465382a63b3c0328ebd0042009c01185690ada039c769810b27663984a4b8ec0817f49942df8ed9030a3b1403281dd2e2e3af411981531d9e02e408a802f004603941c9838d1d963b1c1f98433017e06240f685790ae615b43408ed71da23b4c2a087ed0dce48442eb920e8b7f061476280651d7a08cc0a98ecf01721cec2bd87610f1a3b249328b1b0ca639841f985bf1d951e363b080e502a6) (q (ReplayFast.packedGroup 6 0x499479984f90bfe3b348d88ed70c563af40e78ecb08de492c062823305a23afa0e7cebd0472497a0d8c899128a223c48e856b09f23b349dd803d247212544e085250ffe5d2476c41898472579a045c7150e6901ee01d837324ca542403c8ec5111e01b4477802306e6479ca848ec70cea3b12039c0731d92499440385850046146427f85150a1639847678ed51d9a0c340dd807d0926062444788ef124e473c0d8810f039e3b140458ec701323b8c952807b1d7a0314414408b821e161400780232366226c1f58ebd032e4a942ff808b09b9073e011806d0e9a19d49f287f71d8e3b0c3c591e6836301cca3b4189a4ca0e4c1c683911d963b1c76283ed060246cc8e7888f0a3239840bbc1bb00f901ee034806b287e3982039c1770e963b3c3a68ec50a32398439b85150a163b54766803d0926008c0dd8305237e01ec75e888f00d6249c039808b09bd05de28a817682fb0c644ae41778b0a201c89f914b02ee01a4035806d1cc23af40eb93b91d8a27a4a7c83f1063e274476d94f082ef1614403913f22963b549a8878b070e0444011807324fe025cbc88ec71d7e1e2428c850b05f20c647308ecd1d8a06ec01e81b100f63b2c962888e82db003c01185ff0c0206440e38ed482a7018489087f51d8e3b0c04883770076475a060c38305de0fec75e81a701823b3c178873700461d3476c9353212603dc084d2491da503061c1834e81770e148bc40b991de1efc011838f01763b1c3c980b91d9e1d4ca2d8ec323ce3b2418c82f100520a5c4c98ed2817715dc0608ec9063202ec9f940c1852a024c0079265017644841fd947b1d7a25ec1198ebf017f5f3c9e840bb924e1cdc3a988011d9d02e61c78459092e019c499891d124e23bc2bb8093135a1e4c05c926523ce25ec76193e5062a46b439b83fb0faa139475e82331c7102e62bb8497124e3b2405c873709bd02e618c838f11de4f94a7e92ad1d860fec1a38ebd24de0ec2039c1112425019673080bb018a031c039808b004601941c392908117026c76885732fe901ce03697ee80cb3b0476497db1d8239840458ec50ad2008c03280e710d602e403994c71da215cc767875f0b7a4b7a039c0230ad221ac37285ff00ca068405d800f27523afc039842f132212148ad83f507fa225418693028173008c896408b81760314063907480e721ac06285690dca53b42ff868124622642032c39107263b14a4b8eca801f00bc0a98ecf017e3afc0978131001e15a42bd85790ae615b476c8ed71da23b4c34985410a761e6441388650b5a531a007c0bf1d7e019475e80b9022a0084013802303123b5c039800f01163b640f4859101ce030476993b32552042c7608ec91cc20684a5440c1801e062476b808b1db207a412f807300ca3af405c811501823b0411685be81830424007808b1db207a40c48ed704be01cc0608ec502a63b3c0328ebd00c602e40108027002a5cd47308ec925ca05dc497893123762264282816d00f905de0a98ecf01823b14013802101163b640c48ed72e6a3b2408480151cc227b439b80651d7a02e40318073001e097c0f492e50b2202fc75f802f0c8e137476880130d26183c29d410981163b640608ec503123b5c010802702123b0400a97351cc20c0c7644109801e022c76c81e903123b5c12f807302a63b3c0328ebd017204541168d8f1256613c730408b83123b5c007825f00e602fc75f81531d9e019475e80b9022a006c01080270046022c76492a91da605dc17c817d1d8208b46c78e61179a04242c491cd1da20664049892a82fb05dc17c800f03123b5c010808b1d9201cc0608ec50172054c767873b004e00549e4810d1cc21624b7383b927ba0bfc76887ff125e3b0c4b78355293e1f3a0bbc00f03123b5c0a98ecf01823b1439d825f00e6019475e80b9030a08b435e8ec08117054c76780c11d8a1cec0c48ed7001e097c03980651d7a02e40108027295606141168ec1002a4d6c73092471da5003e03980c11d8a054c76780651d7a02e4045817704f63b6439d800f1d960e141c58ec91d8e52acc0891dd1da623ac49893df2fa23b443708ecc82ef039403980c11d8a062476b81531d9e019475e8115016e03dc9328ed31d9205dc1c3838102fa3b6476388b90e76073a13dc07301823b140328ebd017204541c9838d1d963b1c11c83f3251d022e03980c11d8a062476b80bf1d7e019475e80b9022a1a4c7688093011609ec76c83931d9608e4934427b811602fc75f81891dae1a4c768868100e6030476281531d9e019475e80b90e76003c9408ecb0f260e2c763408b81ca01cc0c48ed700ca3af408a80b701ee49947698ec902ee0e1c1c0817d1db23b1c4598935054501ce0608ec503123b5c0a98ecf00ca3af401185ff0c0a3b5403980f724ca097c7698ec901ca1bec0bb838707021b7c76c8ec70e765104a4082a280e7054c76780651d7a181476a85ff01823b140c48ed7017201cc11682391d823b2c00a85231cc23b64182950880e7019475e80c11d8a0fc40398ecb02a63b3c0328ebd0c0a3b542ff81891dae02e408a827b01163b640f48523185e477a039c1531d9e019475e86051daa17fc0608ec500c602e408a83f304f6022c76c81e9240a228c8ef889311ca0b7426d8073059b0ebcc01407381823b140328ebd00c60454166887b00e6600a16ec0651d7a) (ReplayFast.packedGroup 6 0x3b4401e923883cb047c7698ec901ee01bc08480151cc2008c0f24281823e3b4c76480f700de042400a8e6100460be418f83191d863b140f2c1e5111e473c93694651d8e3b642c7927e83cb0054730803b2fa9047e76484ff01ef03dc406811f1d8a0c6494e411f9d9e03dc2858ecd092601cc76c816d0af639acba7828b1d861f1c76340f7823e3b3c08480151cc2008c76980f70ada0a0476891fb2402250c1538ec7013249cc76283810ffe20242cf8ed927760df40f294db05fe3b0a153c2811da23b3c769811f00460a9c7628319070649644ae42a78212005473091fb125e46ec18291dc85033b3c769856d002a398407b811f0212008c04d92731d8a0a041c082a71d8d0e0608480151cc2008c1c0927f076e0ee4035835505f23af476183f108610a9e1ba93d2854b0e04bcf4281823e008c04d92731d8a3b4c76780151cc2202476c837d060a079600a8e6101ee54220b6c0150d3d047e0848ecf023e5b9c1a38109023e15a407280151cc2229492483b91db23b4c3ff835706c23b1c761828922864ec476b87930b51047e07280df01b20054730802305f20c7c18c8ec31d8a00ec08f8ed928ca23ac8e78931111e532476097d51da64a442bf8ed71da2266c9ef816d1d79047e00a8e610076003c01180730b223b4c76b80f7251a51e41f584308213005473081091d8a0a0417c831f1d8600ec1538ecf0e761cf439c8ed900e620249a38ed3068e03dc2b683b503ca5f5476b888f1122249c8e7891d11b64bf41528ecb07ba137c2c58ed10126125c3238a4d0c0e182c40c860f023d137e39d8ed9070e1cdc01187f70f164b141ab8ec6854f5fcc0848ec5054e163c76c837d09bd14962c98f7924721254bea87c1111e247429242a780de00547308281063e3b0c01d81091d8a0a1c17c800f004649fc763809106ea5f5444791cf05aa226c1f58ebd032e18ac1538ed68c1f1eb434185268503042476288a51db21cec1408ece8c134b0c76045178dd64c6cbea428182123b144528ed906fa008c03784ff0a0613e47698ecd09be49fc1408ec71dae02441534281804601bc93f8ec7002a398401e8ed301ee3b540848ec50e6e0a0404d8f3301ce18ac1c293b9110a48fa140ced30ae203dc00a8e6100463b447bc9341092a1e4c37486f10a4a3b0449b82811126066491e44df8b1a161c76b8ed101260a9e27c8ecd0a063b5400a8e610d6618520f2c2ff050e00ecbea82a711be225a084c3190706042439b831927e63b1c01185171db20de4048838312ba137c76780151cc24fbc761803b05e20a142b48061001e03dc8a18ed70b123b4424b96e7068e4ab4226845511e623e48fe81fd10fa24ec4518ebf03ca26b228bc319070648b226fc383002a39840be875a88630b6401d924c871346641784323aff23af20ffc349074107ae1b99204802b07ac0ff8ec92f7a0c8c75e85191da6005476080f72fae08162b6822d034a1814102800d2bcd08160d2838883ff005476097dd03fe081476c41ff8a323b4c00a8ec10046141c2188ecf03fe3b42102c5131d9a146476980151d82141c767820503fe3b5c9178ed08647261c19190911d92144c28b84df1dae18ac9174517802a3b04b018ed089bf424476480151d825f7401184311db2141c8488ec90a263b3400a82051d8110c62c5838717990c8e00a8ec1001e008c0cb819129ba072476a85070a323b3c769843121223b241918513304a3b34762849309be3b5c3848601154e316c26e82fd124e2504761836b23fd137e28c8ed3002a141c7678ec103fe3b448488ec90a2648ba218c0151d82003c37786f125fe3b5a1d7c1fd1d7d0e26116834f8c0a1262169c56d259d0b367678ec506de019c07b8569001e008c47f8ed90b1616447688ed70126125c16988a912f648148dd888f24021374a3c860107d60b3476a42d3801e008c118823b1d823af400a816d1cc2191c49789312376226403e83af03320a8a14bc3951db2162c76885911dae125c049828500ce03dc2b4800f00460b2c14682951d863b1c1b68349052e22a490293e711ee48048f384dd09be1e54a3c86090c0e182c4568ebd08625ada14bc0e5004655ac0d8c23b047a601a0bec17d0b1e0c6414b834e82fb1394011817c81eb008c2c680f5070613940be40f58a0616340308ec9036213cc2ff862b2c423af49dc82d3111e226444988b1128a183c17c838905ee03d41f58ebf02f6031411c8ecb08de0b4428b438981ee0e3c1c483911d963b1c76c8239012246f2307c2f305e20fac1c7817b04723b2a0d8c0f70062124424d84a31d9a3b442b581b105f24fccb528ec71db2200cbd441b189363b3401e84a31da2163407b80792472200c76c8391036116fe1858ec30e9a4fba272c10d1d8206d4272831929f914269578ed689cb4fbc761803b021a3b040888ed300c203a4068980b061601d418c889305e24fccc048ec72d6a49bcc0344db850a481c76344859d86034c0688ec9090a1fdca7997e8890b3b2476180e901a61ffc2d0859f0dd6150c76b853d0a125fa218dc03b01d24bbc03c8ec10612043476442e3801e008c2ff86051d7a0fec0cb42dd86060dbc932800f0046224c472807d0a0a06649dc82a387d6063a13dc30306de49940308737265a25ec2b8812a84bf3b3401e830308de48e476881e99132251431e830306de))) (q (ReplayFast.packedGroup 6 0x65c0c892d5000a03a443c40b980f63b3c0078023032e064496a819907d6001407480151cc202e476583fb1d8a0c1403e888f239e11948c8800501a6034439d8ed910d6497205cd3d5000901ee281800f00460644002801500f64ecc0ed407b801e008c0c88005002a01ec05c8ec880f701ec76c80151cc23b542c9800f004606440cc800501d2034c1ca811304ee0c3403e8899128a03243758ed70dca21ac93e40c989f23b343a58f33261d01ee76a80c91d920dcc03d40c9802a003c0118191000a02e608681da80f700547308593001e008c0cb819125aa066400280e901a60e54401811304ee0c34949807d0dd6223c76b89330dca216442584870fa63b2c39b83f72c71001600a8e61001e008c07b80b91d9e065476981cf000a16342c78ed71db208c411d8ec11d7a01ec0f2811f1daa1bac949407b839e02e476780050b1a3b5c11d8ebd002a39840078023033206ec0c8861f1da900160e780151cc2008c0028ebd047608b476b8ec1019202e476780151cc201ec76281cf000a3af411c8ecb004601bc9d68ec703ce223c8e7889a800b07940ca8ed302ca02e4767806f01ee01ec762836f002a3984181800f0046065c0c883eb0332079c44791cf23660b5416d8ec7000a1cdc04c8f3325b6039c7688ecd071a149476c41e7802a398407b807b1d8a0c0c932807c82ef05dc76a41e581723b3c27881e51d96073c0ca8ed301723b3c00a8e6101ee01ec762830324ca079c75e823b1dae186476a93b900fa13e412f41e78bfe0654769816501723b3c03d8ec501ee499400a8e610c3e18ac76a8ed703761bac8a482dd1da2250c2ce84f9277507960e780b91d9e08e411e8322839f0654769816501723b3c03780f700f63b141b780151cc20c0c9328023039e3b1c0f28ecd007a06e44d1888f0126002c8e78ed105aa161c9d683ed1d95079605c84f91d9d073e0b280f700f63b141b780151cc249940308091240a005473080f700f63b1418181951da6224c0dc8ecd01723b3c27b82dc837300f4bea41b1845a3b020cac0b92fe9059605c8ecf2fe606c476b80f700f63b141b79265002a39841818165032a073c76580b91d9e01bc2b8856b1db23b4404d9150836303dc03d8ec506de499400a8e61060605940ca81cf1d9602e4767806f004615bc2be85751da63b64768839323d5065605c8ecf032a3b5c2b784fc832b02e476784f70c323b3427e80151cc200f406280b91d9e03dc03d8ec5060615acbea8ed1111e09ec799416581723b3c0078023032a05940c8419581723b3c007802325aa065c0b2c62b0d723b5a08fc1c70321042639d8072817302e476980f700f63b141b780151cc20c0c932950900e701cc76c40b989b203dc03d8ec506de0054730830324ca008c92382cd0ada3b6443c873701723b1c04c838d01ce01ac75e8109023e024c4de8ed10f0a53ca08fc06112f648144d192e5111e2394002807d02e20b52084c239023e3b2a05cc07b1d8a005473080f706060dbc2b6926510f21cdc9238ed909b20b34007828b01723b2c1c98109023e3af498f809701363afc76882370456125c76b8ec110d64f5cb6982dd0f1623cc49b832f03ce149a08fc393004608cc1168ebf1d82025c10e80e6821301ec762828b012215b400a8e6101ee0dbc181926500c2003c011897b240a4b9444788e50bfe01f416a819902e2042205cc07b1d8a0a2c048856d002a398407b836f06064994030800f004602e44bd920525ca223c47285ff00fa0b540cc83f30213064475e40b98ada005473080f700f63b141b7830324ca003c01182391d7a02e416a88eb239e223c0b2807d000e06640c885ff266102e603d83ed1d8901ee03d819501ed01ee03680f7002a398401181091da647ac76880b91d9e0c3403d40b982125fca03dc1091da601b407b80151cc2008c05c8ed70b0619d40738ec700e63b643c9807b1d860c549f28f4f143502e62b9809302123b4c07b9265002a39840398ed906e602e443f89a30e6e00ec9f28ec281730054730800f004606c411e823b1d963af405c818f111e48ea084c0f7072a005473081091d9e047c39b874d1db25f641b9880303720c3493280151cc25f5401a8007007a00ec4c68ecd1d8624bc399828d12020b0c1a383a08373200c2b680151cc249944478899124e2514355411f82123b3c07b8395002a398401193e51d8600ec18497d5112e2404bb0811f05e20a5c4ae411f82123b3c07b839527ca3b0c00a8e61061200ecbea889712025d8476c92650a8a1ffc0be811f1d8d05f61b681fe823f01b407b8395002a3984011867528da3d54760410981ee499400a8e610ea6516c07a8ec31dae00ec184856f02123b6440185170371042607b80151cc2516c76183090ea6008c2c7942f0f0a257207bc0151cc23b2407b811f1da6042476283830ea605f2084c0151cc20c1408f8ed31d9203dc0378109002a398401181e51d860a9476391dd11c6473c8fe888f054e0a04768809b01ce0e1c1c28ed91d9615c43e5428183ca3b0c1528ec71d9204248ee88e323fa473c44782a70502047c76980f700de005473080230a3e15ac3e58ecb070a039c50c87450e961ea476c879314350a9e14582811d9203dc07285870b1e3b4476c923324f50a96140811f1da63b2407b806f002a3984011927f054a536c2c387ff1d9a) (q (ReplayFast.packedGroup 6 0xa347624077800a03a400a8e6100c2001c75e8ecb047201dc90288e512f6223c03e8ec507e6141203ec00b002a398403e803b1d860326146800501a20c54177407d800e3af47658239002a3984030800501d247dc03bc00b1d96001c75e8005019a0054730800f0122024c00080091d8e3b4403b8ec3051e27bc76680b900fa223c45881a7269102e600280d1002a398417c830305de3b1203ec00501d20054730800f004606e403a93b30c1101de76580151cc2001c75e81a7002a398400480071d7a08e400280e907de0322005c0071d7a3b2c11c800501d2033400a8e61001e0fac0058ec500ee024404980091d8e3b4414a807d1d9a27bc76180b91da64ecc0888ec11d92068406440b9801e0244763829501263b4400280cd13de3b0c0478ebf001200041f580071d7a08e407480151cc2164c05c8ec9022603249dc80f7111e22c49a685ff09ee3b3c2a78ed70dfa0d1207bc0151cc20c2403cc00501d201e2064c1752382493a05cc0071d7a001400a8e61021a139476082e70342074418589c880fb01dc004800107d6001c75e8239000a03a400a8e6100fa3b240868ec103424fc491f407d80ee00240038ebd0472001403e93b3302901f61f580071d7a0054730807d1162069c0ba407d802a3984447830d037101de03b80051da64ecc088925280ef001c75e8239002a39841f5807723e63b2203dc28d274901de00280151cc2001c75e83eb021a139476082e72571004e009897b23be223c001923e802700140038ebd01d20054730809100123b1c0ba94db22b63b3444a923c8017001c1658402800f001400a8e61000e043476081b501ee01f48e78005000e01ec07480d301a20054730807707d6214405c8ec500260be41d491b301923b1c1e7800b06fa0dec76c8ecb22e611c441395850c4e3b3a005c0b91d8a01f48e7807707d6004c17c91b31d8e001400380c900f6214407b810d1d8203a400a8e6100c20b54005897b2a0a08ac93a401381723b1400a8e61060a004a07bc005000e0444769807b0ada15bcbfc8ece802702e4762807b00ee061c1f5807d239e24440028007021a3b040888ed301d200547308061002627248d988931d8e032421780f71d9608bcaaa837b237a11ac39b897b1db22164b54856b0f3a3b4207bc07b030e0014003810d1d82111c2258227287a19845ca40c981723b1403e91cf00ee0fac8d98ec712d20014003810d1d820444769807b0bfe03a400a8e61278a3b0c143932301fe4944061837d1d963b648d3886b10b23b5c37786ba817301dc0028007021a608a03bc00700f6001400a8e6100ee3b14272884d019101de011800f031e0014003810d00f6005405c807d124e0014003810d1d820444769807b0bfe03a400a8e61001e15b49ee864709c63b6476887372c3a3b1c1ba807704621422064c023001e063c03e8927000a001c03d85ff01a2005473084e523561cdc761803b019251449118627050a3b3c92884e28193001400a8e61000e139439b81111da6043403d85ff05f24a3405cc1db0c3e3b3a03ec005000e0434760807b01d20054730800f0046223c03e8ec509ca213405c8ed50c2e466407b92232586032207bc005000e0434760807d30423b1205cc07b000a0054730800700fa3b14272884d111e043476080e9019a032c00781b7063648f47618ecd23560a341fc93a480fb223c00a8e61060a004e0028007021a3b0407480151cc206d403e400780f6001c767862b1dae187c76a80151cc23b2405c8ec50606001407482dd1286004c769856f0dd616742d084f92776200c7668ed11db206e43a581e880273b24002810f2fa5001e76480b91d8a0dbc00a8e61060601ec2ff8153111e249c8e7800702120b5c00984e0800f03dc76a807b0bfe054c44789270c8e3b4476480b91d8a0dbc00a8e61000a03a418195091db222644a291cf11de0344066800f00463b4c2b6930113da137476687370922001c00982d5090a0fac4f7828f1d8e0fb476592c7258a3b5c3d5851681ef054c44791cf124e3b2405c8ec506de0054730830300f617fc002800f0046186c76b857901ee1374084801302260b540e382a282a700547308ec901723b14181800501d2003c01181532476063a0a9c0151cc23b2405c8ec5060601ec2ff800501d20fac0a98ed70c3605da0a9c36f002a398418180050af2054c1188ec127665f542828007266223aa0a9c00501d200547308061030a042476992e500025f5205ccec90046003c05c9819031d02e603d800501a2061c05c8ecf0c4e18bc8cc88fa817301ec0c381991d92001407480d1002a398405c888f249e3b0c14682ef01930be403e40b9924e01ec0c381991d9217fc05c8ed70af203241b9836d1db25ffc76340c9802a3984764830d11de0014068802301923b2c07b873727ca448417b84db1d8503de2bc892709c503262bc8927000a03a406880151cc2018411e897b03e2054a05cc07b0bfe00140688015001e189431692af23324ecc17b856d2ff901ee0078023032e02e4764807b30323b1203dc0b91d9201ec767800f0046065c0c892d503320fac00280e901a60054730806105960c0c1b780c90e76042476c811304ee047c138807d05ba223c8e7846505aa1b94005886b109648147659505046a0eba064c0b91d920dbc00a8e61060601ec767800f0046) (ReplayFast.packedGroup 6 0x58f498a423187925b8cb31422faea64aca113c5db0bb244e210ed6af104d07fe333929e83e31f64424886e83d7545cae641e9ad2a36b20f3c6a727d61a1a0f2ce031c81073e36196c2837700c419e8343071a53120dbc533262d06c60d881b71d2a0bfc81a41b786120bec74941b1a0623a44181902e835700b400d82c283431f6443741958fba1f6a0c7d72526e906161e4815507d105f6193843482ef0f244b1866308965df4240417380ae013c0eb416f8792465a0b6c44b234d0596017801f02bd054e09f8141175904ae0958bc3027a34a2095c13f02822eaa07ad4b701ea193c3288dde8213026c03683912b9d03fe5af8b3681ef026c2c493c681eb52dc70694b70c9a3792064c0c91e5e06bc74040c9833e069c73940c381862dec5b1863f16d9031e1e79700818b3aec78e96f9244d030e0618b6716b5030e3258b56818320744128406817f038417840bdaf665ddc073407b80da01ea05cc88f2a2501f69f0947e80f3172cba340778cba4dba039c3370f4d019629987a6807702bc068810522da0cfa01ac55f0aca008e08280ae802b208c40d8404802752e40d581bb29c5004601c805f2db1003e1c993ca801703e40f54009967e118c7cf400784925bfa002c7f30ff6162c3d3400180120fac0058ec5000e3af40008005001e46ac761982b1d8e0c64842400f802a004c000800f0009002600a801300020014004800f9d92044c1b980728013002c7628001000e3af400280cd01960054730800f09ca004476580091d8e60ac1bc8ec31db246ac14683110eba0fd403b400980223b2c0058ec50012001c75e80151cc2004c76081a1000a03a40078295017e3afc942803500763b0c188835512a9004600281111da6002c7628009000e3af400a8e6100263b040d08001018e030c074837f24063b6403a888f00224d72005c009000e3af400a8e6100263b040d080010186001407480d1019a003c011836f25060df41bd83751d923b4c76c8ecb1d8e0fc48f891bb00163afc22393d1278a081c76188d708aa0b6437783410e6e3b5c24087d925d9002e0038ebd000a002400a8e6100263b040d080e92419002600a8e61048e000400a8e6100123b2c1b8837f1d9216fc76c40098002031c00a8e610012002cc0e40138002031c00280151cc20434764836f06e23b14765801300120c240058ec280270004002810d1d920dc4765836d1d8e0dcc76c836f1d8a031c06180071d7a005473080131d9e019444798010bfe0b8c3058ed50a463b5a032c005002a39840038ebd01d205ba009c00106e23b2c1b68ec706e63b641b78ec5018e030c0038ebd000a03a406980cb002a3984007875f225e0fd41fe9639034e17fc9819801111d00060038ebd000a03a400a8e610002031400980652765004e000801500f2001408980132fe901e600080c5000e3af400280e9002a39840888ed300cb5fbc0098ecf002a39842b785711dae3b643af80f48027001c75e8005002a15b42bd85791da64ecc76c80651dad002e00280d1051a0be4178884f019a032c00a8e61001e0fd49d2830d1d9a03047644001800a033406580151cc2003c00580131d8a000417c800907ea0ff4186830b1d923b0c146807780f60304766400985f2001c75e800501d2034400a8e6105de0bd48d68ec306123b24088810d0ea63b4c7608ecf02e6363a000c0071d7a005473081a7000e3af400481b1001203dc44b8901111e249c47780071d7a08ec76b82331d7e002c0098ec5000201dc7648005001e4ecc03c83f507fa01f476780b91d8602f47638295017d02f600280e923ce05f43c587ff10064dc476c40b9800a4ecc0038ebd01a2033406580151cc2003c146807b1d9a0b4c249885d0e6e137476a82f10bfe5f642918ed880fb00149d980071d7a08ec76b82331d7e005473080f5224e0b3a03cc005001203dc44788ef000e3af41198ebf0016004c762800100ee3b24068802307763b1c03c8ec3062a46b203cc289240d002600580131d8a00040038ebd000a03a400a8e6100c2475c001803b23be3b0c1f580c88003001c75e800501d2034400a8e610046024404780bd000200247638ebf00ea111c44788b125ba05d2009c0071d7a05b40098ec3050e01e444791cf07e20b5203cc0131d860054730803b02da01e2009c0151cc2001c75e81a700fa3b240b6800b000e3af400280d1002a398401180b9002608cc11d822d1d7e3b5c76093b301ee223c44c91cf128a03fc76792471db24b1c43583eb090246cc21e40ff800a001c75e822d1d824ecc11d8ed704663afc0b6800b01a6033406580151cc2003c89380ff1d9a0b44401812b08dd03fe02d849b00660a1414882d70c521cdc96d40f7800a03a400a932e802705b400980048173001c75e800501d200547308091011e02f47638ebf294e470a03ec0071d7a001407480151cc20434760822d20e901de0038ebd000a0434760822d002703a400a8e6100c2490a005c0071d7a001407480151cc20184765823900ee3b240868ec10342002c76283f32646004c761400b800e3af400a8e61000a01dc764810d1d8206840058ecb01d246ac761803b00fa476403a80092a9501f600a8e6123563b0c01d8005000e3af40868ec103420444769823901d2018417c90851d8e5ad4449923480ef002c00a8e6100ee0c2418180b91d86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x366c3d68da48fb735fc2078d228f17174c34e81dd0f16344c2078d768f171d6c3c547d5902a35fc6cd8d770f5a11846d2886110c614cc41987bf26ae36823e7c7cf16fe1eb45c147cda60a1f323e9c0ab02bd1f4612482808f9f1ecc3d58b7c8f9b114400885d323362cb432e85f509f21acc3e5caaf2b911e5620484072e1e0cda02fc05f1d6d15162a28bd104b22dda008c0110ef61e523e3c4ff0c651ea6a1c86968f3f107c61c47958f3e108c3ca479f8f2a00443da87770efe568a1f0c90507c11e5600887b508a21e543bb8d688f2b00443da84510efe1ddca9a478ba432340a3aec5d30da253ac42488712b5e0924910465b88562ce230ed0950d7e275c38340118022114430e86670eb918a6a9d8d5c8c3b00443da87b908a219a42c187832c8235722c1c583181210845884583884e107c59a44138c364d2c10b4011802211443dc815b0826061c3ab441388a25514aa143798c3a367a008c4510f721ed400882f79aba108c2108e4b27ee2dfa008c3790d9e174cb9386d308a21afc36882a71306004495987b90f5e150c3c0875905ee214432d42f78f02174cb9386370b0611442269439032a209c8d387852aca551420183d12bc10a9e02f8eb880230de436886bf0d4200443da87b90a86174c22a8451089a0774a6382a72556104c3c0874f05ee18a45e24759ab4a1212314c455089a4d2c2e981ff0da61afc36894c7054e1e0401694d50f0a0754226845524424d2c7bf930d020e03448d3851d05e21e2c314840c85ef1ee43da84130f5e1d6417b8baf090a353c3eb84612a363564464883311190bde3ca878d17aa1f5c230875b05ee2f4a3cace2f0fae11843ad8e2d05ef243c41982f68f1b546c2c3d3850eb5104e5eb8dbd1aba39346f88e31028f1d6c0a2814712190de63da87b90a86174c22a8451089a085c34b934b0c663dd452197c10b0e0de43c58d5d0826392a3c5c4510cb71e14ada458389fe203a008c5d308aa113400886d129d621249a5976c80231134228865b142e1e2c2e985f50b061b3c0084583889a114422a82172c1a4d2c99d85830c6613ec0ec478ba12a1afc8be47618fb24b3232dc65b0cba1d763dc8757af121d5a3adc4612e9900463dc85430ba65c9c22a8451089a17d450b8059045e127429e8a170022466c3ad95452dea1c8c26e84230ead1d6e6af842b08322cd467f84dd0e465bd23acc7b50f7239346b087812a711d5e5c084211abd1d3eaa88d108e8b207c41292568db31b649da412f825e080a3a0ce031c5513760a68157006509a61158268821f043c26e41ff909a07fa39cc4ab24a9081607d8204834b0694bda46d581f6537a23ac83508e914be29797928d7b0244b7446bb8ae2270227ec67309f909ee1fd827a850f0e0c143411f8482047a35cc1c11e951ace32e969e8d570e148f744678b16119a300c601111519d603686748d3f19649c9465390b23852303c8530c0d191e42497788c5f023488346278b9659d22aec1050ab9187e01593c08c3315e4b684615a3265a72307c3d32d7118264e789ea8c0f20ac70b45eb96065a620fcc6d703f116fe1e896088b7704049b045a9ab2659322cec057231509a607682688b1f0e0c9e4458382be058c02c8abc8aff08cc9b642f385e60bc41f5836b23bd156640e94f48a9f16b4b1542f5871e0bd22a2c26515ed149e0ac80768a4b19cc9be45178daa4c9227ec157099617e226fc2eb053d12162428d6509fa359c3d984de8a1319bc9f64505897217d227ec8532ab212143bf946089c7138c59b842b1ace105c42b88451a01138e2718d2109ef19e4ac043458cde0d12272cabd0ab226fa271c4850f6a3592270c70d0e81137e3bd8d5a89bb16140074345a72e4d7c2e583450be9136e331863289b3553c50444858f021e14aac446f98ea10a471d446b8b9a57ec9734465828a17aa21ec145042510d6385850d03a510c62118c0c885f0e6c1fb43fdaa3a103c2118da887ef22248ea43f587ea39543e48e5887eb1f0c3e28e5287bb543cb2c43b59cae397c3e08e5c875f023403080eb27b50e8636b869b0d2e092440e88748713039c36a87eb0d361a5c99c881d1042563443a83bb0f510e063f2935686ff212c202975f08110de64219737104d0dd629997550bb6058402c805128410d563d387a1071a1fea1a2c7032c4a1c121a0c33b053d0cfe1e083e0866f101c204838f07110cbe0f1825908b646549c291e886470f24b1b431f883e2fda0bec45902f90c6e36883178ba629c2188c63f158d0bfe032882115a90bde4dd886085c7118490e42dda4b61e9a16dc5bb0e1500ee38a806501165084147805306ba00ea16cc8470d961fbc43642d7af8250740c593bc85ab464c168c9b5059f24244af8ca1086d0b367b48f631e6239d47a994971eb50a9e0fe820304961a5a152ceff060e3c22021c0370082010c74d42a3803a00b40b0429781a25772145c5510a964382143c31705e10a16423887085034b44438427b849a0e3c23d42718afe14ea0f0d7d50ada282a049c09303c1097e121827f01a211ea123c5d70baa00cc41281870182465c12182eb05c20e3c1468295048e112c2408451044a452cb1e80e7021e097c3c485d310421cd4262945525e632d2135c7270f11097e2e988251042214413394490eee158c6e742478486175c2e5816704d6) (q (ReplayFast.packedGroup 6 0x116c0f1944d29261ada369cb7316a6078c80c93991f3d01d619788690cbe00442ff845508a2113436486c704021e54385888510fa09645b981e300ea09740b186d31e8509762e585f480eb0974286855d1d1e4fe4777803700b2057c08a81211f2626448ad8895083e01d243ec8850cbe1e54226801108aa1b2410086c7065e21a443e8ff0910b11343638885065d1e56008844d0d8e1154364832f10d2197c13c810d0f2a22162108b5290ff15ac05147958d921b1c14b848104021e5480c887d83c659123cad64503c61a262439010865f21a432f80110bfe1154228844d0f2a1a8436486c70d8a08046a68a61167a345c52f8a5d04b246040f18d331fe2189c9af82970dfe09e40af813522c24f24240902901d2045419791951f26404480c88c906e2117c8bd920b0ad61a223cac8690cbe004422a8451089a1f3c382886304a6090412186db14863dd46a68b3d1a2e46040f18d33203250a43ca48698cbe1154228884290c73bdc13c87049087056c43048298b9644ec2fa4813a666043c53647f984a65c223f3c42b1a951f461e081e3086e1a1cacd84590d424fd23e7c4551dee54c438247cd8f9a2f2409f813d1a611f365b18afb028a2cea3cad60f1a2d1d663c283fc8da704f45b246cf9a2a10845a846bf978e5bda209c8132ded0bde22d91e8828f1b44a75884910e212ac3e84011a81600442288147045f08bc3f784230efe1e1468f82a78f66348a117cd25083e31143bf87851ba61ecc6ed418f98821ecc6214147889a11540a3885108a2063c3bf878505ee174c56a934b0a661f9c43185150c6d063e22a844d0a5e1d643698147095621443e685d308a208bc3678789098a1fe439a88230f2a159c055818f08261f3a0c7c6bf0da6208c42885d32e4e0a9c0c7862b0f9d1e56262852f0da61afc42885d32e4e145427f87950a320a9c31b92b3031e061c2ad97be8ff313142268455028e14bc3ac86bf095621442e9972706ce0aec39785672dea145475c479590a21e52367c7650ff20bda218c5330ac508be2d78455045e11340a3885108a21f9c36787ad08611f9e2e98ad50a6645b49a588630a1e18da367c77708a219962119562845f1d6436986cf0d7e113422a814709561f342e9972708a2210c31e82a70fce21a43c285af1306203c3b588290ba6199411785332ab1199625588510ba621f40c3863710c6141c29981d32d52199243ec27d0f2a2b54b69848517b637dc7a48e3a90d31b4c42885d310d20bda3f3c44d08aa051c22887e69087113422a814708a2210c3f3c7e70efe1ddcaac87ab10f7568c6b448438eb21afc2268455028e174c22888430f0a0bdc56a853326965354b97827d10f221ec28785150abd21ee42885d30c6e539c28084fb22d921e65c387b31701210e3ac86d3089a11540a384ab10a2174c421886995aa1fe43cad34b24421e52431c4f909fe157a421c45110850bde34e946105ee1eb4a8a418f831e5bd2430d45910c210ac5da486188425162421d55910531eb4400d77319051fe62e9871b15aa4884a1347f58fea1ecc2c147f58fea2c4c2108c0e8feb107c2138b388fdf108cae347e78ba614cc38a93cf230d1f6e71b8e3b2be239023eac735011629223e7d37b0f291d7641187948eb3174c0a38455089a085c9a5939d0a065f023aacd4f04c22eba3a7c4231a3d1a763d987ab0eb112ae42885d30da24b34a7588710eba11dc23c86970b164d2c255879903fa4e7401687550e4a1ddc3fb46658ba63dfc13f86d30d3118c63b387ce8c2b105c578414788a218540a386651a8118563338146828318545e0814115e518560a2813d16990efe262803a828f11440a3815b04271dfcada41478f9a00442e9845508a211340a382130c621a743ea874f0f5a1f6c6ca8cfd2f3a35c42998a7115aa0efc3eb86a103ba1854b7b47db889a114422a87cd0c621a74008814704261d3c3d685d30fb633dc2428cf314e2118435087811a0a192c4d847db8ba61f6c5de8bb90a6629c456a84610fae1a840ee875b0c2b1e0448789bb0c291f6e3ed87812b291f6e21187db0f0235e23edc423028a174c3c681dd15aa056c6d3474f8e9e33fa3eac6bf2bad1d3e211815b1b391a763188213089a114422a80110f9a051c3ea87db0f5a1a7435086bf102a26e44bc840f1a9e2ebc69697310c96056c6af469d889a114410b869d0f021d3a3edc451081e12123eac63104261154226845100221f340a385d315aa1a743c0878b881e106468a469d906e1154226934b03ba11a490c890f1376462442f86a10f7e18cc2d7880f09f20d942b3463188aa113422880110f9a051c295878107b914ae2e986d129d621249a5863484271144008815b0f95051e10987b30f5614ac0a38d7b081e347a0a3c1470a6656f4a3041478ba61a5c34e933f0d4207743188cff1b062eec6b981471b2518c640a89b5121248642078d108a5714ac2e987d51ba914ae29596471ac114ae29586d1259a212418d863084271e2c3ed82131b3636ac3d6831b1b491f6e2e98ddd0fab1b4496687a90eb9084e29582130faa1b4496688490c6321c43ae863107261d543fb47d59cb61eb472642138ba60c6c9d38ad51bf638fc5ef8dc51ad6077413081452e864e14109478b8ba61e2c3508217269618d442183fc8f171f544da89090f161f6c2999461081e) (ReplayFast.packedGroup 6 0x2c48f595b50b520f74787836b05f20412075c0090cc600fc049815b030e0284008845100ea04a486840758012198c01f809302b6061c226835128e250ec22880748127077c05080090cc600fca388ef7008a066437480110bfe115422883470c6602e409b835706ca0d84104836b01d6140404940eb8272438a049c1dd1f2a04ec0cd8289025615fc7ef8edf1d0603ac049412b916622ec8fe8971065604ac87542098cc618cc2c093b701ce006401381672ef616e41dc41df81420024331803f28e24edc3828ef703321ba400885ff089a077c96986331eea57642c080b928461e9c09b86ab070a49ac9a8880b226255ea09bd0d1219a04dc7df40a18012198c01f8ef7089a02843e381df830e0d4495f926b08f904ee8578fb3026f08dc09d40a18012198c01f870503321ba400885ff08aa0284058835f090e04da0cdd07f1f4a04ee3418575292a15fa09cd0ab20fa3f5c14497b10afd04de87590e3213e08dc34185750d6a25ac4b691e50d7a15fc75891531f9502860048663007e1c140ee81990dd200442ff8347090e43ac11b80a11f9618cc2bf80b91176438c4b8812b8d0615d435a40a19e2a06640c391c5038a4fec758830d014104a634185a882330aa41598032820b1abc1d740b989ee18e2049c08f0d0615d4b248d8500c23a0a01fc0450012198c36486c70dfe00fc05c8093020a12347874105889a471c2448f148127002433180450dfe115422880932cda012a05cc08f033200442ff845508a20d1c77d80b106be0d9c1b2855d20c240f4819904520aa0a241838049092a024c05c97ab0d7204547d0806325d215fa05cc08f03aa3d4c315811907be417446c806710ed024e0ec81db03025eaa01fc6ff0d8a1b1c36486a1008a002433186e908aa11440ad803f03aa0764034804d0216059c013802f024a039c052844d08fa114404995b4814b21448dc97c6807f11440ad809d002211340ee819908aa0d1c0c3818108fa0d44aca95b50b5200fc052820d27f22584bd1851f0a9a15943e540a585f201ac1a380a11d32042c07380938746560a01fc20b045603b413492fb11aa00fc44e89610a9a0292022c0090cc61154228844d0b964d7c1a2825d029a1b242ae804500d6061c316835107b2466c26e859d05360da49488075874656d2022c66304ba0d1437f850d03b10026004845508a2197c9af862702be048412e84f923365c7c32b400980ea2164434865f00221154228844d068e058c00486c90d8a080405c806b0c5601147a18f73011e019c049870b27f23d4c058835f06ce0d942ae822b1ef63d747ac8f631ede15cc24b836d0512012407c81df27cd024e033844d08aa08047a1806b068e0a5c37f827922a64d8c2408f7d01d2043473a93fb000215b47b18037046a0dc411480a304823dea022c44d08aa0804228816310b2050407f81e32042011414b936304c612049fd404580ce11342288455028203fc0f189d90402058c38593f901620d7c1b38365020a039c1b58ff1204e40448048ffd01f20114144812904aa04dc049412980ce04a459782570276024a094c0670272095c04940ff82562d640a28b3081731134008845500121b24100845102c601d442c88690cbe17fc05c847d234e12048e9838507d609e41b583930e164fe405887a501fe05040cd81e3041204ac5b7903d20d21e4c83040ff9ea63d0c7988f631f0a3dec047822b023603e42bb920a81731134008845500121b2410086c508a2058c03a885910d2197c2ff834701fe1c2c13c80e9020e040408693fb04c63d0c7988f631cea000409480371eb60fcc181944d116202e2131c46102831adc0a08b2a82533d0c7988f631efa39d4000823500c60dc401b82291ef60904a6980a313163e142b6889f1ee64794b1084a3025109062a1855128aa3dba114c54710fd03fe226801108aa080422881630bfe44f49fc809501620d7c1b383650aba041407f80e706d608a41c887a504823d4c7a18f691e623e147ac8f7b1eba018c14482628483066c104904f20c240f483484330f261adc5a7419b9fe23e4c8139011205a066c64c4229845209047f88f93203240247fe90112002066c17d932a8483023c10481191f42413c8309033208a415481c8063092a01141f982fb110508a67a98f6909163d8a07fc16300d201b44e182cc8013114422a816300ea21a432f80110bfe11343e787030e0a218c14b80e30482090c11486d3011e00247e593fb00c6046c2bf80b106be0d9c2ae915b21c6427c83d90d705122202004c44d0cbe01d43e7870308aa1c1414b886301c609041218451002221a411486d31eea290c319816310b200241f58851081a0cbc3af911b1f06083478e80b106be44443d090af0f2603fa3afc0110bfe115442d8f851fc2083408b97811e3e22cc058835f117e444c8588433289d1b4e521863310b240ac80c885b001240b4428840d065f1d7c2dc87fa84531c14431824102c608a47c9819f1e8508a63828863048218cc12182290e06058c2ff832f03c604ac2308f68865f1adc7b48f31065e046c0f684632d051ade09e813f1a150cbe7c186831ef616b431c407590d2197c37480110bfe1154228844d065e01d43e787030e0a218c114824104861b6c3198a430da604f441481631e863da47988f830d6e36e434184231ef6371caa686388d6f))) (q (ReplayFast.packedGroup 6 0x4dc3b48061030e5a843a982fa80c31db4a1e40438cc201e4021818708a25e2a021c07910a2002431e95bf0d92010c12e84f90cad010e2268455001218f403c8307031a0a5c159931d08a2058c082810b10a200442ff834710c6077c13c82410d421b14986806f0172032c0748101021a103440783bd1046082427c87bf0ffa1e9c193835b2d220b5407f800100860cac22f845d00c239cc7368e711cce15ac4d240618c7a01840d4819d04523cba195ce6f03523c9a183d67900f10b5657e81e316e5063603c818d0b72024c03c80090c7a1c0c38586c504ee0b5405c8391101d06360498079001218f422a844d031a56fc363930d059b04dc20141df80f22144004863d08aa18cc31b86c7261a0b320c6c44d08a21154004863d012629cc0ef818c820b002431e844d020a18cc36486c705f7214431b80c10336120216ac3ab07062572166c44d018204de24083852b61041608280090c7a13e412e4105801218f4183870b05aa113422a885100f256fc36486c70d42041409b8279234e10341de866105f504de18382d5001218f403c95bf0d8e1b242268137101e486c16a96a0826f002431e870b089a1b1c35596a0820b002431e83070e160b54226801108aa01e4adf86c904021b1c166806f02160fac228834706564fdc13b810509f23cf419786ab13063cec2308136865f3cdc7a081990ffe3ce419785071cd10cbe1b780fd2efe0c0c7d7432b88aa114422682790482058c07491a7021a39a47908f391e6e3cec0d4830306f6117c8e143078b7201e217dc10b08aa11443e680ff0d7e3a9216ac0090c7a01e4adf845101720e941728391101e1bfc280815b154a50f205cc0090c7a01e4adf86c70d92113424080b8859b160423f42b3848612042dc9332817301e442880c123321e14178407980f2542c05c4259826a5cba09bd71d15d902e62268079001218f404980b90d8e077c22a8451026e063212ac7ab0f5e348a0c6c257004e0f4c12a4137889a01e4004863d012602e436381df0d8a09dc09b40b9889a004403c8093030e002431e87031dee4edc3198a431eea160405c818d04b20952144cd4b232a2ed212cc0d70902258a0c6c85110e249ac23b93ad0f4e2d1209ec7ab090901e6004863d08aa11443308079031a1b1cacd40ff88aa114414486c7176e2d945e5813d1a6501e6228845500220024085866100f2118412c87cd05121a8443080ff05aa0a6e0f180fe85131154004863d03190966085845108aa0044004866100f218f412c86a1031b1c14431818d04865f2a12cc4610512096417d864f05662ea212ccd4b176a2cec12c829a8513108c2108b6315f62dc40f185c7286e1d6a03cc8510c7a172c313935f026a057c09086350d420a24166842308422e1c3da887900f22d52166c461059a2cec17dcaf1007e2cc2166c63d10860ace12c87e7053711840f19195119244a44838412851313d4acd4269805e007c0b34263904620840c581328413214410484a32d4e131c0558566833721440cd424188aa041c13c410b801218f422a8451089a056c094823d0126061c120810b0273005c0108069141d042e004863d089a11440ad823d0216115409480930482061c4288255104a0f4c52186370d8e1b140738257020a04e40eb4257830e0754552804d02cd042e13b870b02162a9212ac963232e0e3c240881324d509060c388510b96189c9af84f504ba3adc0a6820d299e1d7211ed4a30d9d08369e7942902be5a9c24d86b284171fa49ab41c583c6171c020d43723d100fe0f182d4801311340048663012600fc999804103be0712104c6392dbe18da0efc18710a201b403780dd0c6e1204412843e838b00240498663007e1c0c38593330d8a09dc020844d0a1204de082818710a2075c09b8139033718dc09dc0c1071e156209cc4e9030e01fc0524137830e214424080c10a0e18ea095c4f90d6504a651f84231509029606b96a70149041622696ad08aa114408286ab0902474c1c7919707a65eaca748368820b061c22a84512e265a849e7867502ce5eaca74801901d7163c1b440a199e62ee40a28d6e80830024331801108aa1144226815b0b52010405081e32a5102c64c08ba481431e2c022ccf3084635e2020c0090cc6113404980b100221154100901900820d8434440418012198c22680930162004422a82012032010480483570d1101060048663089a004422a8093040202c480c80411dde0d9434440418012198c22680930162004422a820120320ddc1938ffd08a2056cada82f9068e02740208369075604141fe403f889a004422a8009012608042288045007e03ac05041058f661eac46e40eb8cc6056c082930d01d64b4c98e901907ba5a542308463084633ca082c66314e63fc48e38489203103ae0c3930d276e18cc7ba97190b024f3c9e685011531028601f844d0022115400480930402198c0cc86e90bfe404405083eb030e3e4c243848d20323fc4986902b0c66290c11d9197017205ec1c79027117612042ba89712ee902860048663012600fc226801108aa0804050901081634e8c96940a1890e123480c8ff1261a4b4a03ac44d08aa01d2049c6632ef901d6100847b2022121c80c403f8012198c0cc801108aa114401f8ef70e0a4edca3880a103be4c740498187038a056c075807521a242e48668eab047a) (q (ReplayFast.packedGroup 6 0x55b20bec17d089a114400880090042042c3b780ef02a6107c0ce95b7016231ba0cec3c103c657fc46688c91206252c8bd8907067e10dc9b9845900925654a3e96968093171cb1393670bd21a943c885490e560124a2f417d889a114400880090042042c3b780ef02a6107c2078d79016230e20a9c23d08422dc45bd8b6303c657fc2e3878d119245ec48387d081df042c0a280ef00421dbc22896970ece37cc3d9876d1bf1050e9fb841f1611050620f842102b619a4582412b883e1084586410b88a21154010812b083e108408593f70ee22bba085c45108aa0084085812b083e21845cd80b1830e02c209fc5cb0b7e01d2095cbb527ee1dc457884271719042e2288455021604ac30a8ba4825711440858d4102161dc4b21410b88a21154010810b176a2e943b884151719042e22a802127ee56e2010c4230041017e32c805f2a06042c359979b09f62a92092c667030e07545528257010e00b42eb812503fe5b5a058d13103fd01d62e580770cba1acc26e849b0be9008621580b100120044228845510a601d42ff844d068e008413e8b2b1a8218245988b33139a21440f182612a36233446488d1129645ec4838919027e2cbcb2f812b00b2540a095c3eb02ca057cb5381150242048c2038f8708b205e42478437087222cc1b68817078e47f434587910659008605880090022114422a8075089a005c09580970032009c527979b147e292c20c826103c628ec79a950b02cd005e00b802100d201ac14181d103b219740b3412b81620024008845108aa01d4226812b1a1e34345fe841904c233cc42881870cce5cbc043810b154a342c32589f512a22524469897504322ab4b9886f91a2e1a842a988712c7a11dc23c88cf1a12039ca8c8246825702c4004801108a2214c03a8419025633f467d8261232a23344a5813f2b2a4c14a2e8cf50f7233fa09fc64b13e904ae214866701620024008845108aa214c03a810b028205f409588cb1292465410c8d431a52301409f809d2ab6021c2f384af0aaa2a942e18d1b119e4c342b3412b88a21154085812b02865e8c39693ce82870044228877f1802054c602412b88a2115408580b1001200440a1819d02a630043c2812a833b26844ba81871a86301409f973128561a846a39131119d05f6333825304c22a94043956c82a7171c05881e30012114422a8075232a2334464894b22f627d42f493670d0e192c2a4851f0d4234742b288cf0bae5eaa0a0c1870852199c429972f03aa05046008c0504a6192c0f1817c8287042c33397a3279e13e4b92412b9a5a1ecc697410b8b9601dca8184fd0972083426e96a70532465a058c00908a211544298bad021619443258af11752540c20c812b0161042e22884552ac21154228952708a2115442988610216004422a8451175600245d68075030e542c5d489f5129e25244d389750dea1a84467913128562ec2085c45108aa00245d6825304ca2bc4050c18718ad01d6429800908aa114409a842301de01d408580a110c210a4b978b8c821704d442981b30282192c0858b2e814301d400484510846214c09a80a1035a09840a0c1431665028603a80ef0022114422a8423014204d421481410536078c0a94141885210ac03a801108a2108c09a81411662054eb978c0482875cbcab64141885210ac03a885101de11440048423002217fc22a844d02a609f40a08b2f0b8e050c0f395f3031a1a84438847904023fc4281851b0a1e14547f68e891fd63fbc24981e0831b589c4b9973082a701d407780090022114422a8423026a11340c3812f031a054a01fc461007d0636b97817d8852214cab695a10b8e079c609817d04fe041cb96417d84861b6a0a9c6671fe104be09782010492258a0a0cd2b02a62cca09fcd430c9634a203ac0ef0012004422884550846214c0508419026a33f467b8cfb14762e9451c864b04c204fc2e381e31652079c683866710920024008845508a21134ada9379010e097cbe2886f10e209fcb9a80d100e9042eb9795a081df04d4b2f40b98fca514c0be976a8147214443840a1826a028403b844d08a2528a050c451089a108c22a8ba70282106405081352e5e2ff2022c4c50115010e353803e8013004422a8451089a0d1c00480430cc2011405c818d083204d49af845b0c7a042c23e87cd012608042078d6d1a962ed452b8d31106e050c0f181c50bc6486435086b10d5e404c48789090e061c14370855d1376245c12990171dd25a4c247854d01de0dcc051418d808a02e422680090c7a010c085866100221154228818d081e35b46a58bb503c64864486890f11a226ec14487f91029063620c804481730114226866108a21e2a022c4510086113422a801100121984022863d02160f74230818d0d4206742118bbf1b22078c05c875a833b33ec5d2803f1a090636230863d021611f43828253031a04d49af819d01620514aca419d826a4d7c31e870319f62e946828cf703c6193c2f18b29012608042859012831b11840c68cfb174a34140f1919510562324894917b120e217c21b85570f7e1e3c40b832709c61a2c28f87a4831b16a405881e30b0e4652085c8490d8e21c4536810584860a0207fc96712ca243c4dc84128173243448789651376569c343407988b60712030c6c92f85010e03c85b9001218f403c804308a2113438193330d92) (ReplayFast.packedGroup 6 0xa6e2b888030b410a5e11c90ba8513070409091ed0321097e38582450e05097638a820b06a9096e2f8914e84b322d42dc9684821f21c4382810f0e05095ea7497a30e69091e071853a848309dc089423d8846196a11acb87084235a2119cdeb1c7a386431f8df884571c8c19a87a2845308148084215842a08cc11682391fd1085610a822b046a3e6210acf8b1f0d08360d3819f1cdd082679381af1cf5079ea46844883c344cc8da840483bf19045b041b3811e4a2a0d4c7890a06452a0cec249088a48820becc3118b631ec6338c1f189611a435681c482b7355c3568d3682a701a4026975a8287174c31a41418ae255a2095c45306ce2382094c3f5076904962b194bb0abd042e0858dd30f7a3392085c7bb0f7232e2077cced01d733943d88e4881730cd439197108163212c360887081470cd414f405f8ba2057a024c5d10fa50086ba388210421005e3398ad8802311542288bb5083e2e6c22a877f17b211540084009801202c422a8021002e107c5cd877f17b200463c287b317b90026004802108aa0044058801708a211340248dbb1c3e078c210924516f6214402f8ded2c460514051890b121a252c46889650bd24e3c9b384af0a96027428f85651b99028e0f1974d0eb611642448e4110e24654350962f1191012601080110162005c02495ef002202c4010804901461dfc71140a38042004405880490f0a1ecc7134049814602c4010844d0092078c3bf8dbf0f0a1ecc6e140a38092078c00b8021016211343cf4049802e02e40a282610042115400880b108a2113421e88cd1192240c4a5917b120e103c0778459084203acaf79627280a1a840248d79014654f2024c33f00924dca075c44d08a211540088021002e02c413080b9028a10f4466894b119245ec483840f01de116407581e9021627d4b1394050c7a1a84b8c8b88821736dc3c68e2a81d7113422884550022008400b80b104c202e40a2843d119a252c464917b120e240c20780ef08b2177c42486db10de21c435085912c4e2b0c5608db716e2364419f93732d420a8419382e5024a039c08080ea81df177cba6823d02522a0c6db8d790b8e27d4b139367280a21442f4863d0d42147c6e384af0a925c644368daf024a043c2af40b984c2008400880b1002e114422680b901de379c6d881e308422d8caca810b2e9a243446882592bfd042e2268455002200840588b63025e061c42883eb1b622a7c54e82f90bfe1164243845f2d765a846fe82e50db621bc438859101ce03a41d480811fce3e24745810102f63b9c8ad8a2881df02e401080b1002e03bca2e9305081e36743dc8d8081df114422a800900be005c01080b128ba1e1421088788173002422a80b108a202e4a1e805f2b6902e601080b108a25a5a058c017089a466c05880b901de1e1c2108143028a0504aff88cd02b6252c31e89f4820f14642b340ef8f0e4fdc22a8017083e108457740b98022005c3c393f7025502c60048017083e10840ad8669161e1e0c3be807796f21ecc5ba407584b601d200bd40b002d01d63269180802f0024008845108aa00842268bb51aaa352c68a826103c601d403b8017004211446b18011001211542268d15176a35541308d4b03c601d40588d6901de121452d8a5912ea26d437b95f10b2635b442486470172116443786db0fc21ebca198d2481730084228844d08aa00440048075016235a400b8d631a2a2ed46aa82611a96078c0778485136a57c46b68647109225d437b8593122e296c52c8347091e0e5440787e30f5e349405c9431013a02a44fb97cd08f2341205cc0b90db609f413f9363020e08040cc8ee92f5a3a32077cd4b1aaa03bc167891712ea26d424786f7072a164c40787bf0fb238946b640ef88b211840f88d6c816334545da8d4b03c6355413080b112ea1bdc2c985971a4a4c1469885c7042a1ecc04e938d1abd02c668a8bb51a96078c6aa826100ef232c4af82892c4e04d4b2f8d3080eb114400486a1004200446a58d550d4e35b4424886d00ea1f6424287ad0eee357a03ac45100121a8401080111a9635543538d6d109221c422c8455176a098403a8917091e35a47e687b30efe357a03ac451089a345422a8bb503c624244af84370872205c193868b0a3e1e44242931725e6054a00bc02100120044228884d0ede005c6aa8d4b00ee1a843538d6d0fbe01d4436407788a200843b7844d002e345408580110012115405880ef00ee50f43b3878502a7357c09fc7b31ad101de6a581e31aaa098403b8d312c4e07144b3895f1a0a246c4ba84f1091e1bdcacc83950b262014a76880f1ad103be0588d151a96078c6aa8261017209f403b8d31038a34140c380c103fd01de52d8a5900ee04fc09a8d0505124e1417b40b99fd24144125820081633454426845908c235b48cf886f00eb35a43f2813c802f00843b7844d002e5a8c226876f0042005c5428a830162114409f823c802f02c401080110ede005c5618ac1084256dc09f8b70802f042c00480210ede03bc0588153078211440f195ff0f1a103c4648907086e107c2108459002e56d41ee8767233e36743d983fc802f172c3b780210012115422885bf0172005c03a96a105ce289205cc4512b3650f405c919f0c61054e4ef8acd081e365c09f9664816303bc004802100221dbc0858451089a054c0be92450162)))) (q (q (ReplayFast.packedGroup 6 0x5a94a29828d06260b9cb5293f329f6013c17880d1239a56ec208872703320facb6a8287004a0e7c1d580470c0a15ec28c877b0eee04a40468493260224a449692011242456c4a183c702f205ec00180b7047212cc7b38f5f0c960a6a046c31305ce013c14682f101a24734add87770ef614641d580470af600941cf860507525a949f9841103320dacb6a82870a26030415c812b022e3c2c85f90b3011a03c40c44117865610bc1fb8397190d0306a7d828d2daa05ac060404787560c4c17394fb009e0a3417880d1239a06641f596d527e60a1c0128513008e146428390f1217a43547b690a30ae203f408b8296808f0eac1d4839f06260b9ca7d804f051a0bc406891cd2b76066407280e107d65b549f98287004a05ac289804723a21464283877b0eee05240ea844b08a60ae4095827f0ace1c0c37383af21ba42d484e90151e26200c349834b051632da1d7d44b26923cfc08a89d682930a34b5293f329f656ec20896d5018303042fc81292ab2324cad087c90f86190470940478a3222ec4a288b312420eac1d4839f051a0c4c17396a527e6013c17880d1239a56ec208872703320394b6a8287004a141c02390dd216a3d9407e88030d760f1c5508543092214f486d40479166248439385070ef61ddc09481491ee2178c02383c7096a124424a85430a7a43f20a4c239116622bc49091e500c615c41d78f61212e045c2f180472d6a052425a80f1040e150c0258f0c875f22ec4a291e501fa200c14d91bd0c8a2ac21d5c39f051a0c4c17396a527e653ec02782f101a24734add84110e4e06641b580e507d65b5414380250a26146428383ab220a432c7bb90df215243cc07e81170bc6011c11c829702ea0cb44598921078e12d424885430a790eae30283af0756436486290a521ee08e407e80910ada579a1d7d78102f608e47b543ab892622cc45d892112620f1c42e8f8087530a3418982e729f6013c17880d7004a05ac034850710a218dca42882501e90e7e146831305ce5a949f994fb009e0bc406891cd2b761044393819907d60a1c01285130a32141c3bd8777075604a41cf83a887575a94b6a93f3222e434c8768f85216244242b680fd0472045c04882f2873f5b549f983ab075e15ec11c83b51efa433c856811701220e7c17943b58af64fcc40190991ec643040488117008e124c17981750b3222cc49084b0875f439440190b88757440440190c6875310a464343a3a2ba4d3a1ced0c310ba43221bdc397073a33ba098c39b02610dde33585fc867f44942fd432b9c360e7463240f5ac625c82061c0f501850c3e1959048826304c48d142d5811e1862169c2d30c0a08cc30190c92206200c88542d380c60b5430591152056446c16990d085ab44048109109218e0b4e047814080e301c420c841518c50ace1f782b30f5a369a159c4290f5a3092038cc1b08523632033c84f059500960128777067d0096189828d05ce0bc407280710dd20384a7d82d31096214437288451036207c40e802506d6035cb5296d527e60a1c1ad851b0a0e14642898067157a0eaa033c78908221ba437282d5005e12b40f391a30a7e3e542a1974706ee0dec1d4830f0566024403392630745019e3758fe100ce3f5216ac6e900d20b541d5c37b061e121c1bb430f9f7a1bac7df42d589ba17e2099c20102650b4e012807106260a3417382f12d4a5b54a7d851b0a0e0b4c37480e501c2066c43786e485673ec47da82b31f650b4e189828d009e0d6c17394fb2daa009416582bf00e21ba417880e1050e020c28d851905a6115413f42d387520eac1eb848b1f450b2e1e4840685431dec20383c9058900960388313051a0b9c17880e501c2035cb5296d527e653ec143835b0a361464289804f00d2485c0e0840107f205fc0c395bb26ea00cc3bd839b004a0d1c0f3887507ae1ba4ac18f51185a10a4b5d8dfc80e30c4c14682e705e2039407080d72d4a5b549f994fb050e0d6c28d85190a26013c15082cb00e201a41d795bb0ef61044397877705a6485c20083f902fe061c1cd803303ce00941a3934510ea560c11982d5185a316c3208c7885ab0e7418788ed225210a40f287da85a70d6c18982e729f6013c14683af2b761ddcb5293f308221c9cb6a82f1050e146c28385190332144c09d85f905aa0ed47dd8fbf1e4a3ee47e180470926178c259891f124a249c4ad82d30caa10a462987c118a10ed607e83b51246250c14d84871f9d0ed624383b4878f178c02384b2876b3c9c7e38fcb1f8a011c249929a875f0c4c14682e72daa0a1c1ad926303820ebc244848d1f6d0ebe7cb84871f310b9e189804f05cd0ea635083a90dda2d2a1d4c3a91fb10eae7de8f970de23efa1d4c6ef1f410e8e7ee8fd91f223f4c7d88f2f10b6178c2198db28737209c1b9c5db06e507fe0ff85d52b0d0dee7ef8fdb1f820acc7f143779f923edc7e582b31f9d0dce2ec803286e30dc46ce842918410dc620c841519050d866d4845b1b85087610e841508522efa10ecb8f08322e6a098c02f026208721adc04f06264734068946b05cf0a343b282e680cf019c0a04351891a417a1a3c86f0dcd0d16320864b18b50cfe189804f05f50cbe6d48415191d0cb62b685710ad643fa195c20521950c1ebfb934485f70a34173d2a108a20b1216acfbd090e3f22167cc8f07362fda159c8030465) (q (ReplayFast.packedGroup 6 0x1a601c8069233a295452084c90f72294204bc0b5012e01b403580b715ce036c52c840f14f2156403780390cf201a48ce87b5151d01be037806b0cce5c5206dc09701b602de06f809701fa02dc53c841501f103f652c841f01f31e1451140df812e1e145118415083e29e406f8a58816b025c05a80f90856108454b8a5881f3025c05a89e908462a5c4e640df88965ab206dcae70f6e114451a40cd8cce0762034c06b00d207641398138816b02d420c842b13a102d653c841713d1025e036806b012e3ab405a409781b603348a5883f0cfa025c350822301bb112c14040cd8f0e03f43b787870f02037408a80df0ff603341dc806d00d203e45378a050f8a423c757908681f31dbc3c38781022a01ac0348417081e10549f48a01138e075c0ec80f902a21984141411594ee105450e40f981f203f653e8415144d03e606e80df0ff6036c24180cd077201bc03580f914de299c50287c5211e3f0c865860521a503e60378463082a285450687c51f4e439c86f40c786023a8205bc84b28e902d63c38559159657e4b56914b0cfa51ca04bc677108102469aa882114e102363208a0880cf0c2475140638b9a4e82025c7a10f4e0e34994404788f21b6a012d6131992190465e400b9926380c211800a801b025ca97400b9a6a056c6a1400380060dac173946a8007000c189828d009e002c02396d4801700940b58313051a013c00593f3210a1d9403382c480171464189800324c60d6c00586a1268a141c012816b29fe066428d8513009e0a34034800d0ede1d443b287470e9a21d4162815902a20f94033844b23560bbc06b80e1073604c4031804b011a0fbc86e4063811a018c04886ef03ca087420d817c81230fbc825408d8c1601c2006c35b0a0e0094005823b0a32000c0cc851b0626498c289828d009e01a414394fb05e25a941f580d701c2031c025856f00c6182c006817b01fa03ec45d9045025640fa031c06301fa0522031c56f0476018c08d902502f23fb4803880301224502025c199034a0624025848d20b5012e2be823b0c1600340bd80b501f222ec8f29063126208a2005c5070a32000c1ad81990a360c4c93180250a260a340058543011a0b9c14394fb27e60bc4b6a804b016e062407c84872099031e1108152816f02dc0638141022a123486741418912437208ac57b0c0a0036af3800d0931031e831905320b615ec249834e816f08b411c904c809705ac0cd813b01ca038406b87bf24c6013c02580b7045a08e410a814120a2048c34980c680970fac931804b01fa03ec8229041207e0e8c42e404ba4c605ac0cd80e501c2035c027804b02a2115415f404b833215c41f5811b02d6018c02780690096054c317817912f6477c401893f022a168437481750dca1b7c4258abd059653a20bacff320561b5481141538246031c0b48033157a112c134411b811e47d2076c68f0b125b7a046c00b0a86141c28c835b0332146c189800324c60094289804f051a02343a887650e8e1d34162815107ca012c08d9119222e441483290f71e36209c302822d092603b42a58499221e15a434796de8237046c0a9820521f6154478f4153a1e6154478c411ba0b2154477e408d8a0e1464001835b0a360c4c931802502d6144c027828d050e53ec9f982f12daa5a9406b80e101ca04ec0cd811b0349002e28c80030626498c146804f001605d40a9808d2daa5a940d2d0e9091241920bac00306b60c4c012816b009e0a3403492a7210a0bbc8d694fb01ae0384072876f0ea21d943a381ff058a5dac1f2844b07360d1c877887505660de20a9c00b02ea141c28c800306b6146c1899263004a05ac289804f051a02349f982f12daa5a9406b80e101ca04ec0cd811b83da046c876848b20d1046e07e83eb0332050408d8123018e1a4c83582052215031e06381e72345046e07e816b042a054c08d856d06a1046e03191df240a046c8f29025034a3fd20a9c091011e40320a0c16b2e260fac0cc8069095a0cb40a98033109604540918215060e477c372814083db0c3c8694175a7de0e0c3b5831c829303ec820400b80060c4c146804f008e1efc28c828d050e203c00541418122023c805400b809e0a34189802502d60d6ca7d96d502ea000cb899263050e146c28382f1033604ec07280e101ae0fac9f987bf0a3206642898149109621d41658153068e12b4b6586810d26002c0a08f56801705ac10a8189001612347f74175908a0a820a4c51b00060d6c18994fb004a05ac283828d05e2066c09d80e501c2035c1f596d527e60a1c3df85190332498c289804f0f121044094814902ea1c2437386810d2608540a08189001640a480f901d1fde18142bd849301f21262005c063011e046c8e888b31176479445f893103da0a2c2bd82290016418a145d0a708664372114c0630af61814980800b20a506268218489216d0506b6a816b042a018c2b8814102f2023c08d91d105e622ec07d8931208a410442e903e82f3403c1148fe6828305044018429143d05d63729046829305acb89926307d61efc0cc8069095a13740198115024657d410a830702ea1b940a488bb05a60f5c4988db502f2440c1ea910c82f3200c1ce90d0829338d4237412b9262180208bc1e31c7103c606a844b0901030620c8be2811b0a34023c76507ce0b12001c51b051a0c4c17394fb2daa) (ReplayFast.packedGroup 6 0x676412819d158918ee02c84d68c6f20942e885cf05a60fa2078c0d701e118d63609733020b0414438463393ea37fa318d6691c0d18be2e782828bbf17ec15e85de86f31b0416c942d0fe20de20efc1df1bc6193c5b5462d908e04aa315ca091725189e32586411a6d187e0ed812103b1186632c938a8a0b130c2b344cb8996015c2fe43898ce617dc33985050711083e7a3820f1dda3f9224ad5d10929178e41685e28a43501c29046158c2a328c3d68ca48c2b1ec43dd8d988c130564ba5460584023bd2301d55d173d18063398abc8bff330465f87b11bdd178e41788311b11168640d85a08bbf0ac411c45d58ba20a0a1d1c419168d0676360819d10e107be1d181ef0d820a022e4c05902c10f661e283d88b570a3417845a38afa212c1d0866f0179168641086c10f52045212ac42304a9167623c97de8b331044979858f8fd614ea2c3d68f02c10d9e26283672a8d1606096840684ab0954242457b878e1b2c08744918af612421c8c84b07aa21bc1c8840c8aff208c19b44db830e136a2bec4770fc6514a156c5d1055915ee3d587b719cd0ade5c187b116490ab615b82ad006515ae11c856a8aef00142084575839a1c0a2b9c7170e3210f22aac81b1046208419b81210322038412685548ae32fd43d88c8a892339443d88ce8868b0d14248456f88660a0a2b6c3a90e0d15ae1c4937e8ad309bc0e845658e2a4f3a2aed3f32d4a1e8a2abc18b066d155638c82f10029154e17896a5283d15468f784028a9b07540eb80811efd152e14187170611152635497308a8f16dc2d380e68a7f034c071827e8a5345d4b4743a1909611e41d0443988722da46f044378ce6285c21b8abc8a432dd43258b5c8a13108c69d45018062007c16144fba9ae162427144f7853a1e92278c67303a9138e2e6975489bb1eb45f944d1819e034c37144b588f211dc24d44b38b9a209a24dc5ab0b7a039a24cd73f1369125e0558560892b599c6f4449198921914625448d8306100a245c47701cd121e0d585dc8537007c14d443d82ba10f2241c47f0bee17d425e838888ff173c11c838909a217f2237c71f10421c741c485f688bf4a841fc403f8d5a00fa22ec2d9073e0f1a224c1230405111e2238e0b0c922de2223c6510c8a2daa222c277001d110e32f808704e62a92220c6c7021d10f60a78032878f19e41eb823b078d10ee38587050d8608ea21cc6490c822d7221bc4b9071110ce1e9971a885f108c69c441b88462eba209c429190110062118d5c87f3183cb6e43e18b8a05141f085e6831b078c0c643f7856a06121fac4231ab10b46234972b0d4e078c16843f38b661c2a1f7c5390f410f7e0ac941487b30ca41ec43dd8bde29fa06fc7d901be06821ecc5210b92078c21d868a87af1b34a38419b842a325a06fc19b01bd0f56a88886e878f5dbc073410f821e21b21dcc1591db50ed60689146875f1d343a197588757090c99b43a981a6038c13c43a3adca468c1d0c6cd10e10e7e23b8a74873b20fc08795d4800f0a040038870867f144c192403980720cfa006c03900190e6e01c839a86e700e41b9410f8072043a07ac03901e9046601c8118871300e426e40a58072029216ec03905b9089e01c822681ef00e407b437980721a521b5c039299d0b5e01c82d6846300e411840bd807202f20cac03903290d6e01c89ee801f00e40074351807240121a7c0392f990d2e01c8c3a865b00e49ba432b807227ea191c03913b50c7601c87e0862700e4783430f80725bd2184c03906450c1e01c96ae85e700e4b3542ef80725a9a173c0390b450b4e01c965c857f00e467542b380725062150c03928450a6e01c861e852f00e44c1428b80724d8a136c03904d90a1e01c9150850700e489c40e78072039a11dc039225900ce01c8032847300e4892422d8e4258ca114c131270106de3608ac519761a6a07cc0390fb24ff429981b701f208941d083331306460c1c442258fb214cc0db9355053a206c111c38b034103e601c80e501a6038c07c42218fb24ac4436881d1036212c34c83bb04cd08563ec86c1022a0544958881d1096099c1dd8ac4840b4ce434d41ff826a3b6a0c6c6a3031907ee147826683db207c41183cb034245c413341e78b66575c385852902020894092801f22a9069601c97b326d6563a0cdc38b053a05ec94b40dfa62e037c1334189903606820bec02d2c7505ee40e96df01da4c6201dc17b103a00ea0bdc5330e2a1e9c2218ad4814f00e456a81fb14e214cc22382dd0f4a45442db80a70ac502ce059941300a6022a0bcd6ef02060eda0bac15b088e2b520adc53300ca1e9438d92ec82a729c4ba2882102b500ee01c844f2f221c540a9803a82b714cc03292f90d35054e03284d3067611041cd41518d82208440d86970f3204520a4c131104d05062118484827320fc336812a826300e492d412b80721b04544810f0229046e13b9732822b1b0443640fd80720aacb2e8721073503e629b838881bf1c8452340db8fca50b2063c6c10e0902de3688634816b12f42fa409782420642037d681032101b618680c680d71fdc436406988c60c4201cc0970852106401c8a050f0a1dfc53b87b314d500e605a806d00d6156403780690cf22a5c01c4069816a01ac036855900de025c21180b728ea01a205bc84b2d5a112c05a806b00da156403780970846))) (q (ReplayFast.packedGroup 6 0x56422983c9037610f41709759053e207419c84c3233a1d7c28d8324810b173452a96fb010a10ec8a28324806b12f4a23803483ff07fc3a185fb03fe056423344a7909604c4413975905c208e21c6c9f1100507fe22981ff08cd056e1e483750a660fa4155838d1042206c56a8a712696056cb8944678856119a0ffc44b0ee6129c3a083f703fe3384421812f0c0e215435a89a083ff129c3a0885d0c0e21544d0894919c21d0c0ff8533103a206c3f0838c894f1dcc3a083f7094e210c35a89a110b11ad63a1894912be1f1c42f87b71be2388435a885a90bf32fc6698b9d2966078c25793670a3e00d23e3c95f12921ecc3dd87c71986335442dd3672966147c25780348883198c2204859a856216472187b719bd21663d987bb19d1129e3a0884b095607fc4a789a7285621544178ccd0f6e384a0ffc74319c21d0425388590f6e37c47078ad303fd21663a08a2d197e07fc66544a78f661eec6618ccf146607fe782885903fd05460a8885a825f0fdc1e4816f025e0b843b384a71042052c951485da73605bc2e982e52e0e233a3e3c7c70f661eec0f18cd490b702c41d086c10d6e11dc9b4820490b314cc155838d07ee0f2407e837302fe5c4c538815ba52e056a0a8c84b07920e8436086b715120544102839b29e60aacb8846578cae157a426c19d018e04ac1f48831903a4cec5624817a2665da23a0c81710621d023edc7b30fb61eec3258cc29087210c3d987bb1959077617b81dd2245210e65587b71b79210628a850f22d920c63d988168bf7130c2fd4447888e18c63d986308ec3196429540df8fb221243b080de90531f6406fc0df10d9205eb2987b72b391d063dd964a88cf119c3a04327882e2c9a0eec32703ba0bfa409c61501dd202e2dc866b0ef9200e09884b28ff316bc28247e78e2a0a7c37040918d421efc04847e380b20144aa3405d8156017225cc4b908791f8601691868e5b1cb467787b319c91e3e018878e8bf75ca42fd47db8f761ecc66d45118cf25dc2286c50b0e15021604285110a1a1df23e9c6151bad1df612f82790e151c26aa3874280eb1c2403a877c8fa314cc3a147cf8e46129a3e6d6ef076d0cae0ae832a8e3b5aacaab44678e3a1ecc590430789aa0c1a16fc467000a0b7c14f45fb8c6e17ea105c71b04164f0c3d347c78f661eec5d0475fac0a0edc0888566894f04c43af80990605083625391572c71082610682088f271e4c3e18e4a8f831c840ddc1bb0eb51e7606880d30ff51d7e3f981310f36035c3af478f8e421e3a0ecc79d06850206040827703b114e63e087b90f7632c2273c5390959128e25184e706a91f0e3d987b91bb51f0665f87bd1b911ebe40d878e8f5329145188a2a871b1e9c1c687a08f3f28dc1948a848f33022c189804a8db73fc481c8fa10db641123cac4171b511e4e3da87b31ba51e3eb5887a08f1b038406783b68f1714e427140758f6e1ecc5908cab197e334c66c807517391c26384871c8efb2c945d08cad1986336c03a8cd48ee32a5454f8acd0c7e2ada3b6c33d0da91da629c9186838b37e46d48bdd1c4e07146e14767af2e03d23afc7210606455c3fd475d8252446a3adc5310f4d1d46b0f86988e871d0c3db87b50f6632ca3a1c74319c61ef46e847438f721eec65b47418e3a2c92396c7b70f76392a0f2ce0303ca1d043518e1c883b178c20e893d0b8a57dc663471d8f6e1eec5bf47098f6e1eec5eb8e311b7a37c403a8e208c2f185c204430b8e120c2c182906c8e133a7417e8ea08def51541aa46ef8f5a1eac64046ed8e261552375c7190e691ba684292a708211b9606b85aa8dc3022c18992f28db70dbc97846d9a9b20c0a36ac0050f450e361c6833c86071e8c3d2809b0261019e03390891d3e0c0c83b4067a106019c837430d80b2161a180c30d06020c14755430d9d460c3484146d397061edc591401f805e007c0b046cf9c32389c3568e5e8d9330640b88c488d8711446eb46bf909604aa35ec32d05de50a235dc25f257509662fe85f50b722a4c12c825f23411a9604385ad0d4902f61d0884b1dc215f405e46b98742212c35c86c1022a08142c5853d036e00bc0fe46b988e202c235bc84b0229046e1d082d9073e0bcc08d80e68ae7130c2b946b597ae078c710434ba7060dac1a546158832185435b84190c2a366435a87bb19491ad622886b48d6f10a43bf8c248d6b1854a8f46b188a21a4a357d1db015e16d438546a58a3a1dcc799855e8c2b1a9430a8451083210a43d8877f17c5185620c861508a21a9642986af0f561a941fe46af8f5a5942267d79902b2133a355c159002d02de2e98849016d17e633984c90e6a20842fc46a58ef256d2109c85304251a561dd88728d2719e43b284c50a9e16b4aa38f330d17238428e46278c4e349c3228d2a8d1306744134687af325e3c23f97468caf3ccc28e45d58d8250b2267c4cf0422195c2ea85fa8d0746bc8ed88e12aad1a063dd8451163119d663f87b3191519b63898aa8860f130418345298a5205822b9c5ad14aa157cbf0938684230844bcc857329310de654483788883212422046698b1260ca24fc64522d5067640f819c886f27c421b425b893e096a32dc8490db1195e2e796608cab0a3c4aa431986325e321bec37d2a1119361e496d68a8b15143d695ad15ea09945e744fb89c614f4071816909f5) (q (ReplayFast.packedGroup 6 0x1f643e385b3101e5b9cb3683c701760624b7747c78fb2006c414881b0b725714407851107611ebe6378c7918c61a8c03c43d998de32345cd8c63185230e41ec8c448f2f10546d3407998de31545cd8c2900f230e23cacf0317ed071671381c52c2a38f23c6cbef17da2fac9128be48f171edc5fb47679b0e105462a46d983561b6224ac9d709291d7e2998a8a887310e420844318862195665c87b519dd0d8e3db81fb8f6a2f9a0efc01b0fb2077c0d5850103f616bc0ffc80f06c64f142b3805b0605077e3ec82b10e2a10440ff83f703bd16662cc8a470caa5624439403985620af4264803883f720a4097881b03f51c1e83885008d8f006c35ac6152d3107fe09781ff04ce57149e146af8a3a1e5c3be469580365a6400d8b0281331f9404c411b95121adc08d87e50d71190e38d87e525ea562c25285dc80c7173403189f12c0e10f200dc787003518de87a87ad2a5518ce67787b11cb11676425859c85bf007c15182de8c63025c204452f9b7e39146f98d9d0a5e3924ab3883b078a4b8200dc78508a2006a303c3b70e6917ee33c884c8adb08149c4869a8037006c3bf872c8a8315048aa856c8b4f19ac56c84c30cd61abcaa3422388ce088c1b6458fa7fa1c8c0a8458d82561b04063881d10c608fc34c457b9afa1fda07ec6790a2203f22bad5531c9d0db63ec836d0341153633c857a8a5f14bc6ce45358b1621b2297ce491b7e524467244f385a600ca273c7a70f421fb49e144e389f6511c27144d79096101cbf1887089732b944fe8a85146e2a447728ac2894f166424e92f289430c0c2c787a680033bac7a68000864f0c9c6544495903a2b12233d135236a21ba223c795170d0d8619e917101c203943f6834710e907161b081c488774614438424b84020924125887088731a5434c4247a2e20e2c23d8031048d10c63de87b71bb5006e228801a87ef14d43f587a086db4c2c4364023ab52014401180af0abe034cac842d586da0b521f7c3072c310ede94c94a48097209440f804b093a067429d92e301c60a0200dc77f00350cfe4328a470f410cae2dc9334862b162c10242df8e4a55ca16bc0f100290b4e1b984e6856b206c219409b8136032c2d78124837704c40dd8032850f59cc373828709190aae2ba870681330c0c04c813107de00ca097c7d9025e20a4407881b2dda099a0ffc7d90b66169c0ef826710360684bb2886c83bf4f0c8b880e10dbe4ac2097c82904e21eba00dc78500350216782863280371dcc3a0801b05a602140ff863d025e18f42e583e70bed04be2e585f7029e05741e4844b285217d43e784a10e4a0b84097833e810b0b4c0ef874107920214155802701aa03c418a840a8557021415a82ab03fe006c31e82390bee12e431e85f4810b07fc0ef87410036114c169863d07923b6c225814f010a0b7c19582d701aa03641db86e710c618c2195c2e1025e5b74192881d281d0b5e3a081ff0c7a006c16b8eda85bf173455e9187093a130c27d40858e82006c76d814f02ba112c16981df03fe18f41e487cf2f2e119c04282df05c25d6414f881d0bea1bdc07191d308150b7e0ae814f0f9e5e5c16bc4b9065502163a0801b08963b6c0ae814f05a61f3cbcb846703fe077c229863d079217348c3878b05ae0b7c17083030672021422342d380360b4c982874285a70b4c67043b7956619244f342d383fe077c3a0801b109618f41e482d305560ad41db8027062a5b721dbc3c9094e08e40a785f685af27c450b878b08790b4e0ff81df0e82006c31e83c91db605740a784a70132026c3d38821233a1d0a0efc741003607fc31e83c907ee05641f482ab0bfa17dc41085d10c6e0c4c04c87a719c1006e3b9801a82f314bc392942682b71c2c381851d0b1a4ad2097c78d2de2471c00a829e81fb039c137843a80c30f240a5843107d1006e670844b08a6056c3a081ff01fa04bc0bc83c903be0aac15a87670e42208431e807500c208043e7801b04c5077e3a081ff01fa04bc0bc863d07923b6c22982a3003e056c03a801b02c21f8c3a1401b804e006c093818b05ae4e64052970682b71d04229812f02b61d0a0bcc8530c861edc0ef412f82f20f9c0974179825e0aac3a083f701fa07fc31e84390f9e5e5c16981bb0e8504be0bc874107ee114c07e81ff1db6052c09787cf09ae1db417083b70fb6125226bc2e52dde021c19241798e8203f40ff863d02f20f9c15583f708a610e43e7979705560dcc3b482d2887305fc21881d71036000c3b6840307260e2c3d141798e8203f422983f707923b6c0a587cf2f2e05e440e87d1230d0ede0438511076e0c920bcc39b05c2485414f40fd81fa07fc31e874110a6114c0bc843900ea12f61d086c710c510e642984390f76190a0bcc84b0c7a04ac25580c281fb1d040ff83f710a603f40bc82ab07ce212c31e83c90862054404c809b06061e9c25e8821273621acaec44bd952a50043a1443182fe10cc00181d682f30fdc425863d07923b6c0a58179273605bc0c382e122660544181809b10d63dd43d34179909605e40988151104e00c48a74179952a50043d44151826200cca2387a10f4e1fb419e40fd87ee114c425863d07920544255877102f20aac07e8373029605fc2a692a282f3021c1fb83c91db6052c098839b00620b8419281790f9a034c08884f30a3a10c426b44679db6) (ReplayFast.packedGroup 6 0xf963c4857d0b565b72097c01b0a021c94097878887b316b42af95470a820a2cb9943cb80360f2a164c2c915fd033e06796168797231cb5243a79db6012a1d1c04b0792212c413872f1db50e6606c87f686db11441b6438b95ea1ecc57c436d8896012c42583c922660db4193882107f10db6025884b08cd0d8606d868f07010c9e425929726521fb4a29431d8c26188c28e404b8896012a17bc80702260c72112c7d90936203a111c14b02aa00ca10bcc8d0f5a320a0f8c53f2299063e1488f2c83131fb43f580e6828f211c3f280db10de088cbb2404b88a6012a038c071031e3202025c04b1092051c36888710502092410b4147844a1dac112804b028e07c430a801b0a4e1d9c17b83270eee1eb40c442f78c2a32246148c6f1076171c17b41478096051c00d86b503e30894025884906da07c43ec8361070a16bc407436190920cbe228882886532e5c3dc8b9085b721242e986d1259a21c41c987f70cb6162cbb1422588a208920c7c7b5031d089600d8225065e089400d8438844b006c88e842900361edc06041938b961c54bc883ef2b5e022c1f2965e8097114402540bb8a061d8a025c04b0ed6012c16d8dd7032602ec00d804b05b6211c38d87e5102e1d8c3b284eb0a0e140c19493550fb60ecc180841504490ca638d88472ece0d8419c9329005a177216dc7650e81092e3db87b317e1064e00d804b108e064c12586790255092e423838b08ce18541d9824b07460ca410e8f03073210541d38d7905b63642194ccef1b862f7472c8e270652078c1cb900283270e2c35a40bb80961dac05d81931bad0e8e1d98bf7191a30e45cd82cf18de0b6e19481e3200502ee0258193108e1f9438d801b102e1d8c27c8503017617f20c9c1930c29088e2c483808327012c423819304463fe20c9c04b0fca211c38d88170ec60e8c39b801b076613e42818507157a5d9c1b0828f005a080c2fe8193223e019a0c9c01b02b2064c13e8b9505b601f436d43a38c2a0e2e06d86cd0fca58d423d838b2ed50c1e2e3967e85ef18546468c89185230e45cd8c6f0e220f140f18819121e0bda112c2251b0d012e228804a844b1ebc6c641ed85ce1582020c6a308b601020c4cc83082a3672075c597093d01c63dc818e8097012c00d80710c6502ee0ac969880f31ef46c0407180f2012c00d81ed0f11012e03c804b07c6208ca96404b80f20f8c0258079079a208c412801b017603ac3e9873500e2461c24e853c81d718544118735060e27c425c40bb879a0f2c411881f104a022c26687988097012c1f18078809701e42e488230096022a042c60310aa26844a4895f010a1eec3c64079803601e405d818907460f6411280ea87b3006c05d80790312042c1d1c615044a10a40c641c58f761ef46e5418d86e210643dc8c1683130fdc05dc0790eee006c05d8189077e375a0c4c01b086202ee30a83bf0ad901e60e2801b017601e40c6818900e3185403883d8864f18543cb40798176071403c801b02b20c9c3e386b4864f06242e440bb8bc601e4193814b01760e8c30a86c287475e443e08283008902ee21881c50a5e006c05d432787460c9c3db8446874701e429781c5018604d41d187b7083914be00d878900f213240ac801b0d6a0f9c04541c580f2071419f86790d290cfe06388310255071603c8695029605640aa833f003616342dc86792cf60aac93186cb038a3b840f383c7026257120e2c01b038a185429787bb0f2916361fb833f867e1a4c2c6433f867e17222fdca89018e213499d82271589172630a8dd8867f163403c833f07ce17ea2c6c079003616341f380450d6916363638079067e1b04b06858d07ce19ac2e4808a867f01e41f387150116096c413850f0976142c19f8702810b021462642db85b619443228b0a85b7316c3248b0e831b1f1c0c64247a4c60b6c8e641c5a7fa1f643e881310f463ccc12392b10b724b8c28e4197987a1ed4629407980361a541f48079038a178c0cb86338c2a03ae3e780eb082a077e3dd8ca8831b18543e78071843a01c43f1818c832f006c0d587d903be088436c86d7009e065c0e883b5261a45e440745e38e821cb20c6c767082a35e46cb818d1b2107163bb807907d21a5400d878b099e178c15081c50ebe18cc20a87b71951071621c81c48fc71d9c20a87af8c7e365a2f1c6150bc61d7c10e911f223a21544d087b712be10a43c6478b80361666218842906c515b688e87b70f6a327a1b1c363092b2fd43de8c42817710a43f187ae80f30fa434a801b00f206ac1fb856d0b6602ec31a84952e6502ee05d867903cd15b61f4807907ee006c28081ab0b321b0410a853d0ada461a2ccc69500f20fdc05d881287ef006c3c440798eee01e21ecc3d917ed01e634a83f700f110e63db879487ef10a4349843080f3006c03c861505431e2c64740798d2a0fa4bc88a8b00f21b04113853708721fb407e40798d2a1a4c1f48a8b2f221c5400d8695281a0af42cc86790a2200bc1fb83d701ce065c3f681d508220a8443986a100f21f8e1b1911c8f9b1f3466e47e1868a31e4631863f18a91f6e64187b918891f463ec93170f42206c111453da0e614f23e7c615191a1ec45fb47cd8f7638ca3e3c7d90b5e203cb7392290dbe4ac41c2933683131f64414881b04ce1e8412392b10b12291c36f803101c20cf205dc01b27fa))))) (q (q (q (ReplayFast.packedGroup 6 0x4ff411280e702065522032c01b0f1201ac1d3804b005e02dc0328ef300f902de05b94030316152a03ec3a7009600bc3d4806480d70e9c01a804b005e0f24035807d0cbe01d4a13831b052605e203ec74300d70e9c025806b005d01961e4854b00ca0c22035c84b0792101420484770c36062c310886d0a961c541cc403588a200d2032c84b04c6062c1008479081900d6017804b079250a400d83a7052600d4161806380b6186201ac69f005f112c01783e7009601942be802f003600d415180630ed60bc2031c02f0096019442583c900c6467c23c863080c71144083802f006a012c032884b0036018c2d7877707de14a402c95fc80c7012c1e4884b005e00d4151806b020e019400d806300fa068413384791042025c19b407d805e007c31d867f009615f442583c9003614a416f804d0a2e0b24b1c83b102221472031c02f0096212c1e4801b0dda0fe201ac04b00ca15f4017884b0792006c0a7815d00fa114401a837f09ae44cc23c827b0242051c3ef80630839051e228804b0792212c0ae80350afa006c19b82f107de17bc2e685f1005256a42a3812d91c2195a090c45100960f2442580351dc200cc14c866b0966099c0f3407d805e05740a7804b00ca212c1e4807d09c604b43ef919f053611e409082eb087a455c065880b0dbd04b6017804b0792212c032807d0afa006c09082f1233217c422886eb1b9d049e40482f68243012c1e4884b005e053cb6e407d82ba053c1c6832e80cb00bc1f384510096212c017806500fa048409383c919c2007c38d83752ae5041e0258107005d0486228812100fa44ccbb48cb48243114409041278e260c3439a4121809601f401780650546212c1e4801b076601ac090867f05920a24aef41218742025caef406b867a45c4035410790960f241d0863080d701ac20640cf8e2a0c34045407d809600bc03282a310960f2400d807d05e25b540708097080d01f6017801b0096212c1e4807d024e048419b407d8096212c1e496dc80cb1144032406b81c2025a032c06b00ca041c03e85cd028e338203ec06b00ca012c42583c9104e1c6c670406b87ee0196025810704fa01ac017814f10960f24096806505364dec38985cd0be2033c113828307f20354001819100fa27544e589e5138a277477289d2844f00bc0a7804b079201ac096806526f617c4a41412dae8e0084bcc862e80cb00bc0ae814f0096212c1e48065071a138a032c02f029e012c42583c90036019441385cf025a0a0c37283f8825b00bc02583c910960194413825b0e6901960258065005d041e017815d0b4e01ac02586bf005e0f2442583a1029e0644083829b025a096c410801b02ba091c43183b3044e119c1f383f909be1d4c21e86af0dfe01f44ea89cb138a277453189d2844f012c35f83c9005e0a6c1d088630d9614ec1c0412d82ba053c2fa82bf0196142c3be410780361e24025884b074201ac1e4802f029e064435f801b025a208412d85cf019e0e440838734825b13242fa4107a3520fe2067d7910506022a035c04b005e212c1e485ef104e01ac38d937b19c101ae00d806b0f1101be00d92e680d7012c1e4884b005e17bc413806580361552017c44b08a200bc3b5804b07462084017857d10960f2400d83ae805f0e8c06785db07ca012c4258065025a00bc56c80c304fa0f240378439074e006c025884b0746208403583c900a6117a037c3e500ca04b40358ad90096030c1c583a3104204b413e80651096041ca73806f049e11e443841078036041a067c01b07460194096806b15b20e7a035c765005f006c3c4812d07462084a96802f1de6089a017c3a3104204b4a9682bd07ca0db4025806510960f641ea802f088e02bc06880d3019e01aa223c4c52b510f5601588212a5a0af4158804b10960f242ee83b7041a511c1ea806f072211dc173868b0ac10f5642580e108f20f521ecc3a300362084096952d0562012c42583c90aba0fe2015c027005617721b6c06515b204b622883d906da04b4bb48dce88734fe49a5869103fa11e443a874d08190f961f283d900ca0e8c025801b0d7e0e7a1f2c04b07460f64032882110963b6c1e4801b07f24a8402d85fc87b31d94096c04b0746208442583c9003604b42be83af875e0e9a096c12d07ed0ebe2d583f8825b0e8c410804b10960f2400d83a705620fe422391a9025a135a1cfc3a70a02121a0bdc17b25e50196228836d074620841f280650cfe1dac1cf85ed0096212c1e48515075e10e21cfc49b0e85019622883e505b2012c1cf83a7074620841b6801b093614040d5849f0cd617740328a890742212c1e483f900f60f6224fc3a70036126c0d5850107ca0e8c1b6804b0cd61774bb486b889371d941f2c4510746126c33f85d1074e012c1e4801b093e212c1f2449f80725e643d4449b88a2126c1d3804b10960f2400d81ab093e02c48d496dc893f0e9c24d801b035614041d1866b0bb9126e1d183a70096212c41083a100de0ac4223445baf220622223c8210792006c1fc813b05e110e62af866910d90d2637d82f308ee21c2083d2c10a26041a164c0c304fa019c5ca82c9206640f41a4904487df03e43e343a388a20e8c02583ef074e0f2400d81ab06fe10e413d84d688730f2442588270e8e102220ec0cf0dbe0ec406c834e87df0e8c1d384510096212c1e4801b0356) (q (ReplayFast.packedGroup 6 0x576a015c099004a012c00f884b0792006c01581ab0a02011c04285dd104e0a440c787c7025d0216042801f004a026401580470096212c1e4801b0afa4f0c2ce81590bee2084133841d0bfa21b4992805b24ce0b0c01480e70106076c96480b6810b007c01280990056011c025884b0792006c2be85010356167420e886d0fb2063c33985dc808f006c28081ab009615f41e4884b0cf202f4414818f0bba168c00c80468057012c012857d0792007c2ce884b00363b6c0158409038606fc0e0967b083a21b49929639010a201c28e40858096212c1e480250036007c2ce857d01323b6c0158409038606fc0e0967b083a4c9443687d902b204d425792990c7616bca188809013a02143f081b106161bc421487cc810b019c10b85ff0c0602141839417105e20b41308e0881bf20bc4a940238ee20254033802281331ddc012c4510096009400f809902de44ccbb48110813311440838025013244cc06f4099820e012c1e4884b004a026420281032ed2338208dc37b059d02662288098819f1bbc33a40998132033c001804b004a006c00f874d023605543b292a08237212ca29886d04f6075c0e886fd03e1033e04c8025003e012c42580cf02b20554090811b229d04861e4937b00dd046e012809900361d9428040cf804a012c1e4801f2bbe212c2028433019e190c088cce1020f1d9401240cf8036026401280cf005200643b295ba819f006c025801f01321c1c425856f002e1d0a04cc04b003e114401281851db6052c3b280cf00360ecc08382eb01323382083c04b003e046c2288edb029605640c2884b0792006c20295df0382070c0818107012a1dc41808f0113fd041e1e4836b04620a7c1b94103a36a0d8419340cf88a2033c89980250eca037e3a3976719c1033e01287650096007c2288edb02b2212c1e484050296577c3218ce080fb0b9c2b3407591c2476c55240258036012c00f802514d205bc42583c9030e0cdc32684510f12174c14c93f32a5a05ec65a4025803600943c4402b9db60564425801b005609ec43796a502fa4662015c3c900360b2c19b817d2da90096015804b0792007c2ce884b003600948d482b10b560af416596a501ae03940bf887505060cb41a385d9104d0096025801f08a200ac1e4884b00363b6c0c28159029600bca9686070e6a5d4428785fb0049019606b82e9044500969f983b300c6019411984310f6e0092032cf0108521952031c7e11e0207ec5fa402f85320cb406b82f08057006c3c4804b10960f2400f8409005e07040e18155086600ac2fd806305620834158804b10960f2439787330736147406580d91de61702031c04b003e00bc42583c90812070c015801b08a20ecc0df81c102aa167421981fd080a11dc03180650faa3bcc173865680cb131465a4063af22022c3f383bf0a165d4408980e7031214dc14e402b803e00bc0aa804b109610cc1e48075056208340ac806508a2101423b84090382070c2ce872f104e1474031802b05ce32d203ac04b003e114442583c9005e05540ac84330c0e1c54571832c805f006c017878880d70cb41cd402f809600bc1e4884b003e10cc2288edb05620af4031872f15c60e6a017c04b0792212c00f843308a23b6c15882bd00c600bc20284770b3a1cbc41385dd0056511c65a82e72c55019639883b680c75e440a8405980b65342017c01b005e1e22023d5bb0052212c2a6402f8a4a007e225801f0ed6114402c802f0096007c02391332ed2338442583c90e2619b42c3830d057a1cd202cc451005e012c255806500c6016403a4065808e007c017874d24d5016600f802f074e114402c404788a2007c3b58063005e011c00f40638eca007a02cc04b10960f2433685cb00de0574031404799c21c6c3f28aaa80473c044ac401f8096006c00f8023051a46a4b5294528047012c011801f1096006c1d382a3006b5b54b52886e8047006c00f802f0096212c1e494290b960a641e596d510dd007e01a807d0546007c032804b004600bc425806b0a521c9400c804d00b20144b669537019e09f4023884b024e12d418e886c819f00bc195802280fb1144035804b00ca008c01787610c8e0f24a1495910afa00d400d807d076248ac05bd61b1b9d01f601793050096212c1e48405005e13d413e85cb2852191c02397510cb217d403e929900521c9203ec57d01ce12d4289811280d71ddc0114065809600bc01186470afa011c01a884b0792006c11693fd01ce01941518225075a48acb76811101be4c5c1e485672a3210240c5831280cb0f24a1487230879008e228803507ce01ac00d802f0a561e24032802f009601f401a801f10960f24204818b02c2016439a8023196901f6a2e802e80d700d41f38065005e0b6c017803500960194035844910960f24202840908ee186c0c5862110da058439c87f700b216142af8cb480d719640174065806a0fdc017804b1096064c067403588a200d4025802f10960f2400d8065008e15f432383a7278601ac255820100fa140405b8103031e512407784090c4a041c50887bb0a41041e13e854520c23fc4833903d08521e446354103809600bc00d81ab008e15f406f93fd0fb2151c0ff40b7809612f4017406b809601941d3802f10960f2400d807d0a0202dc0178647009615f4023806b01bd02de30b818e80fb1ddc032406b8b5e) (ReplayFast.packedGroup 6 0x1f2a038c085084a01c2042c0851aba1ed468f4177828e05da0bcc01b0c9905d600d8a6882071c7c08141538e421d6a05ac5cf0169051e4d4800080df01bc163412f870a5f9a053c0a702ea054a05ec0e504b9028e3f78f56810b1ee415340758b9621440c386b309fa0cdc27482ee80c72af412c404780ea011a027c765009e115401187770efe02f2027c04f0046214c031404f80461ddc12a8147009e0214051812e828f013c2648a5510421cd2088c4291405028ebc8808b0aca0442033c2e10145013e011804f0eee0952027c023009e019c01181470efe56820a3c023009e038c3bb808b095e21544d089491412108c69e87b51a31013e004804e81c720bc416850880cf1dfc0a8404f809e1ddc65a404f8046214c02780638efe50f2027c04f0e2a022cbc880850046018c0a3884b08ee11c43bb877f024213e426684bb0a1e0bbc41381792b3205ec016825702c2019c13d81d680cf0ecc04584af0046019c071882f180505ee38a9791067a0e6c2534179a5da03b43d04147809e1c540459791010a008c3bb8121099a12ec2878147061e15940c386f704ae14fc0e94063809e02cc38a808b2f2202140bc884b03421dfc26684bb05de209c0bd953727e60ecc28788530852018a0bdd79105de1c542b29427087e4fcc2504179809e1c540459791010a008c3bf812109f2133425d850f05de051c2b2818701ea566421f830f04ae074c268824505d214fc4ae41478efe013c0a3816188520d12027c02310a61dfca1e802308ae1c54045877f0eee5e44266808509760bbc011804f08e211b436a833b01ea051c0a8d5a10c82300a027c0b30e2a0484045850b0efe1ddc1d982412f22021402783a10312514a027c08501161334bc884bb05de1c543bb877f02a20d0419d804e82a35e4438a82b30aba2b3a0a3c77f011612bc01188532b42300c26c8c92825f19cc3bf8777099217e439a8157029a208c40d87190e2e049c1969157041a070406594b4824f20842bf41218a261cd2089c50f0e69044626a84c10d79041ebab8a17157a127427d410387a2137a071c85513422524071819708ca18aa05ec0bd084a0d8a074c50f0a19038e60787b517fd02f605e8c9b0f7a348a062c5130a1e076c30f97a2817b1ed43db8c94816f146438e40738a664d5403983550b22038c102409b84de09dc0ca40998a664d541aa879d0b0a0492042c2130047114422987650045020e17584df2bbe54dc0c191d2804710a4011404f85d215da017c5b30555008e225801b10a600040278023005e026a011c0b701061ddc04c80850046193c6fa40b780361c5404dc7772a5a0d8a032c16f27362a9403291ee8133214c000801b2d8900be38c871700363b6c0c2814b044600bc16b408580364e444cf91290ae21244b4587ab1869020e26494830852112c264808b10a6013c041877700021fcc00d83b307925cf40ae814f04221cd4410881b0e2e1c641968a5509c6455c06a80f113fe281c51086e3157d020e02783b910a6000400d96c6809f214c02580450c29012e025804e80eb1ee43dd8be6809f10a400d818c8097006c214877706c5011e5f887bd188100ae2148be2804b09bca38824f08690006229800080470adc3d586d2803f10a45884001889600943b5801f009600040128647030e05bc2be83c90b3a212c00d864d14d24fcc4ae833705323b6c2e9845104ce008c2db94310cce01d2011c01b0096007c012800102de193422893f30532099c3bb8dce800300943b584510132006c02380010096007c012802b0132006c01181ab10960f242be859d27fa040c11283e7009e45e40ed40018132006c000804781de10a402387bb09b9011e5f887b118fd0006025801f0792212c00d80250afa008c2d5840903860264015846b0356011c08f81c90c7a05ac2ce81fd0a02145cb1c83ef27fa1f6411095d32f5e039c35080e9021610a4194820f1cc62b241be8f45085214e419480010bc2037c0e28bea808f212c360821502561ae408f95da8047012c42583c9004a00ac28b96390afa007c2ce801b017a008c4ae8047010616f428e40478096212c00d802500560f2400f859d030a3b6c0a5810302d2011c04c81590222007c02583c9004a212c0158edb013206140a5810301de007c02583c90b3a00942be801b109600ac28b802312ba3b6c0ac8099017a58e417880310c7616f404184af233206140a5810303c205a402381350332026c1ca88092a02021204dc5430b8603a409a80b7013a158c0898f012fc25114bd680c51d4e3a3c7558e8305aa3ad2011c04b003e212c1e480250056061476d814b0206078405e859d02d2011c0ac85172c72006c20284090382026c28e84b5101a008a04dc01f00963b6c42583c9080a1164012802b030a052c08181e10b3a05a4023809902b204d400d84af253218ec2d7809b044651a434c886b101e0e5408381118fc210a4077410781de02162148085102221544d094890bfd040e3ec858f04421e843478826817b012c425801f004a00ac76d83c90b3a05a40238159026a145c04c857d003618f40e18409066e4fcc4ae85c3104216f41338dcf0a1e159c04e80ef016f17fc30185e712a2253c46989a7043250ac130842918e5021600d85ff0c06179c4a8894f1236269c247942b04c231ca023c5170d82085409581b7039a))) (q (ReplayFast.packedGroup 6 0x12e6b68d551a7e0b8c68a404388aa1c9c01f960b0e861e0c085403f807e03ec00d8063085610a43dd8afe807f00fc42980fb00024e6c0b7838f08961204049806301f600fc214939b08b2114c429800100361c9c02587ad0f76011c5f48bf917e62fbc32580910896010a032d5990a0e0192037c1870cc60204050826f02820b9407386c509da136a025d3050b9619740c38851009605cc037403f81f6114c06f8063020602243d687b30f76214c000801b08522fe45f58bf517162fcc22580e917ca00fc5f6408386960dac04140898112114c42980010036018c0b08855134e25e43dd842917f22fac5f785491715040e07d86ab01bd010e5fc8bef17162fb45f29295008503ee07d806308461eec2148be081f71e1403184230381037e03180df00361c9c214804681bf037c03187270582012a06fc0630e4e1d0a044c8530002006c04440cf896e054c298835d066607b203ec4230852302a038c3a110960d22031c4510206002422881191806018c0a8807d0ed60464601806302a201f4ad085c5105e0444038885310aa1ee44d080a308ba324c05580df019e11742d6884f01f650d408e40cf8e4e033a08ec0ab08ba16b442780fb080e10140bf874d043103ee22c89b1234a1a843df93452ed6047419991ee81bf20941de882305de265427584b70e1e12b42989558815702ac263954680fb0464ad085c500e2214c39387890b7219e403e8c930f72028caeb86a1136244ac06f84590f7e05ac4078403063206c203ec0710e4e214c08c8789031a06c2031c119022201c439380630ed6214c07d807d009503ee22e866f08de0834265856b05de0bac0c9866f089a08f427c84ff0a0e056a031c0710232044442987270f12168c031822c80e3114403840e3a3521022044c82b105e10a463240718232214ca1e800900e21dac42981190112055c2a1820f00e21ffc1f58c032ada568407185c510aa26844cf89a7129245dc4bc8adb0276324c354912b0dea1bcc3088aeb132e03ecc13859e827701c4044815710a604642d795a11806171410780e310aa26844a485e5095e044409d81b18f5a556209dc57d109606843ec81b10456531423c8319052e10cc296849722ad022608c807102221dac42981190ce601c40ab8017098646742d788e90ff220744128f33015214740448407081204ec601956d01c611643228855133e44a490e8c930b3a52741a74157823208c2038c45100e2040e08c91c880e30024228872710a604640388157044201f63c4884f0ce6005c261919d2e52209423f844d02060a5419883352bbe08a403e828905ce02a4108c21101cd055e038804a819f033c212946080e30464038815708a208860b08c03105e21544d089a7129225e422a822082af046439388530f1201c43398017233a05640ab8821104a0b1422687ad051e0bacaac97690f461d2c11ec84f2bbe10143b18183243508c6429822d8f72028a038c4510e4e01c2114c0e103061d142044227830615a210cd4c50065079e11482b5270106c63ec93ff034221b41288546834b11e4246411988aa04620a0c08704325a6cb5091c70649046600481b102821dcc3c2801b01c6089c3d9823d0cf21a94257811910aa26844a484231a7a023469741198846079a04ac09505ca212ca00854c812b0e8442585ad0cf2021c219966d0d4a1c0c13b84b70d9602540d280f70516158a04ac2a906b6046404a8562844f006c3b980e3036205043c2814d10aa26844d3894912f208860a687ad0f66108c69e8d53176612146978a0904c212bc37c8aa30b2645b46a4421990a2006cb97843329d105362118626828311540a0405fa33a017c56c4067898618040334141803606c40a68ad110821eb40a0414d803606c43c2821900cf130cb9480870ce6005c2fa80b5029a2084412847f02320b84033832506b256a2024c66b00364c14261919d15b2551c352804883631e140d842198f6608f20d8c01b0e4e06c210bc52d0b0a157a10ac4eb0945084e07b853484231e24277851c841f0d142128626841b00c4acf420583125e1a100c5332ead00ae20c820100361eec228802a84032fec42987b30eb107f6337870a83ef078ca024091a34a02444d841e18ce6120a07cc1dd26aa243c3df81e080ab3b842d9853322da158c02a80a906ca0d7c40782ff05ba07dc0ca40a7a7fa1f6407c93551042206c05381a08203040463641fb8b5a130c9c3866b14aa0ddc38597e123b615820f3cd2f0c8234f20e0c7b30f76326a031c4c300c504061688c3681d316cc299856322da049408080e880c719ac0314085950e3132025c1e70096013c21184290382021200fc42b003d07c6b79835283cf006c027842908a2011a0f0c9bb2b2d074e14b822483831e1460441438012115a025c1c100961ee400d81c507723b6c09a88530002050c2148c47187a2a1c61f41438382012c3dc801b038a114422588530002013c428939b02de061c333838f22665c1cacc8f75028618e43d38dce838b10ac2148b0683831ee43f7804f0f0a06c62118084834b11dc1729453070e0c920cbc84b0a9a03441d0884b031221b4a2986cb091505de9cd8177071e05ba0c9c5cd0b7e10da0c6c84b07421f649fe818c831f17342d08688831b15f40d2886c82f71f14270404b82f62fec4298451009505ee00d88530f72) (q (ReplayFast.packedGroup 6 0x764b604083906628ba02cc31f1939008605a8021055a5d1a025c71526a9010e3c3800500861dec3c0804a80871dec3c380050085012eaaf8d5c8087092c3db918e807f1bcc4fc957c805315c43db87ab17e5006625f84d305dd0016393803f008603ec025800500520064a37844b150a000457680f108a211840f88a36800b012c02c815102ee012c228800502a2016402580fb008600fc0418ced0ed60f9c39385010356213c1e4871b104e112c105809b01da038c2ee85370cf203f438182ed0fd2548a071c3df0cde09c4381409b8a66005c2ee408381f6012c0a8803f000a0f24000844b1db606140a5808306960dac01984a5095208f489987a719d9001602584510e4e03ec002803f01dd00be1468156800b012c225800502a2016407d8001008600fc01780f7013603843ee973b238e0054b77409b8002112c01791690136206c0ad87a281370f24b8680e2805f1c9c14681570e5900160a8805901f6012c00080430e4e112c76d8451000a1e2401780e1013659ec2dc80e5837e0b3204dc2e902ad00be017973b0ffa16442c282aa805f45e4b3d400582a2012c76d814b08a2112c229805901f60004021872702922074002809b005e1da48c3853704460ce407e402f81ca00c419c8789005e056c27b973b2dce14ea017c06f005e0a1cb3983b12e7503968b8833d0806038407294450dce2b7a04dc0fb009601640a88005030a3b6c0a5813108a2112c1e4800106061e9c14f8f330626162c01982d3050e026c1c98403288a2b7a04dc76d01365792002c04b02a2061476d814b0262016407d800100864fcc2ae830305d200140adc09b2cf5052676d814b030a0ee422583c9000205240ad8405081205b4a22818303861c2c8e992bf0605056e09893f30aba1e9c0be82e90a6e03f20abd6a505e20e0cb9d4151809611440ab40598096114402c410b82a22fda02cc0fb00960004021872702ae056c2808059273605bc0ba828d0006088c225813e80b303ec025815708a600fc021815b00b2000422587bb01772e8c66e8cf119a2331454d8cae80b3114c00083c90e4e112c0ac810b00b202ea085c7270f762e8c66e8cf119a232bc23082610ca61aa4517863d15b2042a0adc0fb007e012c0ab84530002112c1dc815b273605bc1c797072a1a1eec5d18cdd19e2331465780ff19ad056e07d804b02ae00fc1dc8edb026a00043dd8cdd19e2334409d8cc482af03ec021803f02ae1eec0a841578f762fda0a8c427164d05066478427170d02ee42782fb0176101209fc2ed07f65c1205dd1a7109e06ac950836b2bbe08f4126848104fe0e4c05d850703b503de02180fb04d5012e07d8043007e2b8402180fb0282012c07b884b0e4e04fcbd9857d078d04fe22e878881ef03ec01f81510086012c09f81410f76327411685b90cf20fccaeb825f04ee1eb42428195101e0e9407b83570f4904fe07d803f027e05460a0804b0cf2055c01f804301f61ee405185ad01561eccad1967b0ed6575c13b87ad2ab2026c4078319074a079c07b9707002a1e82025c0fb008605440b5817302d611540b5844d007e03ec021956d02b6324c025800902d503fe23086a703ee078c07f404b9a2a11845da82611a7e012c41a86a9062226d45178d3112be1eb43dc863d244a121469282011a95056e02180fb02a205ac0ad8173836215f442581a108f205cc32381d282e7212c0d084790afa05cc28b81d282e7212c0d084790fb221b42be86df044a16241ab931682b705ac22a816b089a010c07d81b1007e010c07d95b3192605acab6815b02e60024b5e4173883e30e462a846129c1056e02180fb192655b43dc80a3028600fc02180fb2b665af420f86a9106a30e40ad826108c226d4517895f0c7a48941008c6e82d703ec01f81570f7632720adc2e31871055e01f804301f61eec18f415181f600fc0a8813e82a7165c0514151808603ec01f87b32b45050607d804328790476228811c8277278c2448e4681c70f2407182ca81f72114a08813b08a203ea09dc0430e4e1e043fa4103908a504207dc8452822040c3b788450f0203ec0218727281604761e48453017e0fa408cc1ab020f5b748d485ab080e03840c840fb808603ea081c8450ce2215a05fc2a3012f025cb6a956f2db9025e2038405017e025a07dc7270fe9034e0f18d4a81730f4cb91408187a20202050c7f30eb901be069852d0b4a0492031c2150a6212b2021c7870f0a00fc00d80430f6608d2021c787007e010c3d9878515d1010e05c80430f0a1134a4380fa808702e4a43803f008611043c28063012a1f0a031c7850141010e02180b90ee619e40439487007e01bc3c2806302061f0c05586a5096e041c2e294e505de006c39387b30c6e35a46e18e551cbe02041e084610e1a00cc4c2817f0d421b3cb0681d682071e14081406f888601ba031c78500c5041e3d98e1882071ecc6fc40b98f0a02e206fc49908e902e63c3803f0e4e037c02180b900361ecc01f8d691bf2386411980fb0e5611346e183c107c211545ee40fb807e018a05cc7870f66010c00d803f0e4e1dcc72a80b901bf002439640b98e1a00fc6fc8d690e4e08cc70c85c5107228244a388871b86113439640a1a90e018e393872c80871e14021803f0f0e018c03387c2811319cc226810681030aa405c4063807e1c9c3c287870e59) (ReplayFast.packedGroup 6 0xa43e08362807f002c00c803307920fa415e82b108a2112c00d805d288e1ddc54585152c5632d201cc3c907d20af4158844b003608e483885f7007e05fc141403380160f2400c83e9057a112c012800108a2006c019802f018619fc3bb83b3008e01bc2018459234e47341808013007101be1d9827d2352560a023c3b3018619fc13e83ff2b0500be1e483e90e5e00ba01ccb95162e2c245878311161500be00d83c907d200bc0834033879200e41f4402f87f246a409840258ef600660058451004a002c019800100360014017813500c610a4019802500160004037801b005e04d402380190296055422580ef00fa59ec2dc826f01c901f69f9815b0605011e00280470852393c7088df3027638ca023cc5d18e2321409d8c4c805f0014005801b0066010c012806f00020f2422583e900fa00bc21481ab17b2393c7088dbf0f7a03bc6e985b301d207fc71187bf22bd00be62e8c85190630cc62684610c8226c43d886ad18fe011c0488c68804b01bc00580330002006400d844b07720564228807d0cde00bc9bf96772a6e00942dc813680fb0014021807d085201fe5ec8e4f1c2215d47198397243a09844f9407d98ba31c45cb8c85190630cc63e86a904c21914230808280df002c00d80330f11018e62e8c85010a320a021cbf108523392019c00b0206006600d80050032007e00f8c83084e2e0200cc3c90036211408e8019012e053cb6e829907ba209a00cc3c900360fa422881188017010c22a80f70016010c002948700ce01fc3b280090032019c00580f7290e028c0318067001603dca4380050eee01fa00cc067001603dca43806f0cf2010c002807f0a9e16b426286570032212c08786bf06ce065c36595910e690066033800b01ee521c002807f0cf2010c34380330b8a13143bb95470152153c28f85ad00321a8404093448033324c07e807d2afa26d44af87ab2ab21c5403986850031020600580f7290e0014033807f00861ddc07e8679264e020439a800306ba100c1a8841102ad020640d812680ff19944004075899a12ec04482b28017002c22a8042801702343bb800a80df300cb5f403f81f613c2005c043011a019c005801d005a1c64157809d0eca1dec090811309921314285956d287a03f40b380a3018a075c2cb89990b76061c1b493f302a500d62bd95d4801702343b2800a80675684b4b401980de5bf2005c0f7011a019c0058851030e5b5c3338127104a0f4cb4480750a0e095c0eb400b80ce02343bd80fd028a010c03380f7011a1dec04a80330016212c07e814d003200d40d28433007e01fc196805d019e1cd201fc84b0866069432b85b105ce09fc23b81db002a095a019d56d041e5edcb5f400b80ce02343bd807d01fa324c3e280192ada010c0b580630e2a028c03986dd001600fc88d8b1d0101006607b808d0ef600cc42580b9034a0064033814501f9054e027830b2d7e5a5cae594b1182100663bd806701fa010c00c81132a820174067c0cf02ad02e60338033006b212c01a4033811a019c3bd863d00c6146c05180b9103a00ca031c7b501f900ce046804301ee019c3bd956d01fa02540a6816b01160aec2a9871500fa324c3e2807300c6002c019912b02fe5afc1e196968173023402180f700ce1decab680fd012a18f40a6816b01160aec28185530e2a324c03e80b90c1e017412b84f303a2002c0c1803f019e054a0b5c0fd02af1eacaac414d80ce1dec26281458f6a028a04ac0f7011a010c04a838880fb01f4b6d40fd81fa21ea07dc3b5038e0bc42a840b9876a14fc9f181c705e21fec2048403079e0eaa02ec2ef0171006600c8717024e1cbc0bf81c9038601740194019897e006426980b881ef019ca1e877b011902964108717014903ae98981d08143079405040b9806605fc21996d5080d029642882ef0aae00ca044c18b01120294178409d8e320abc39a4095904254fc11c408d80ce0014332808d00ce0014400408d80ce001442294110b05019e03380090085022642880b880cf1e143bf8066810320148684067800a03ec04094870c52019c04a94870f25020600287870c521e1c0408067000a0234044816a811b00140ab4089800a010c044808d012b1ed43a7408d800a374c6af859729620042044d64f1be5020602184550f0e019c07d8043000a18a40b5815701021e4c3a780eb01ed020621b80810111019e07d8043000a1e1c3b980670cf218a40b5816d0d4a12bc261809508aa5b3c04e964f011a1904aa7409d9abe2f646f981450b8a17a44a391292a6611342ba40678086115402180fb0ee61e1c00280670c5205ac0b681571072027420d814d2c9e21542e289a1134e24f44a48979028a28243aa84af0df22a8c2c980f722da1a7204ecd5f17b237cca58814504c218fc2c98adb12a2252446989752afe2a8c04e8e230ac614cc3d58e4882db0fd4722416b885e38420abd6551c6504c62c0882681f71dfc00287870ead01be21195ec80b316b4335938703f6097c03786e68087001409880430cca1ddc098804301f61edc07e40438262010c00288010eee010c09880590f6e21ea0a8c715011614cc2734149993a1edc6b441318efe1e14098800508021edc8c641318f0a1dfc021872c81fb108ca9a40fb88525aca07bc4231a8903b6299918681c70bac1b940b580a657a204dd1350f36)))) (q (q (ReplayFast.packedGroup 6 0x575401a926b022a207456290a10d8257540008091010e010a048d2870e02075a046d5070a9a09e2006c10d0d8221c4439881d070e1a5c2c5800c807f1ddc360808d007e1a6c34b823f103a21c41408067022a0eec0fa92f30fee19e41d4408d8d820244aea808c81231ddc360858b01221fdc049800d012b3bdc33b8034801b2a24360800d001e578c562409384ee09bc22d40918d8235f4046c0010111022e3388673006901cea1085cd273e01cc56a4027911e009a044c77f0085021620a8032810709dc01a4081995e1184678407f8ef2010a03cc785008500ce03f8003169234140408d9d08a232a401987b11b4d00ce225845300f2000c6bc8bbf000211f451e8451185200b415886e9010600cc6c8820303c63ffc17e8ffa8107000c5df8ca9185236040598777013e0ecc152407980061144225800114f6020c045808509a601e2042c08b010a0fa40a5822306261b843c780bd0679021638a8825103e0f343cc4083800236b42258d7908a62efc51e8ca914f60af41f383e30f7a360426781bb0066361c6c880ff03c6365c71c8d8d0302175c049813280f3000c2288079195102060018d050f761144654407f833200d203ecab50875016667c801b183500ee3358ad100b100d601d8034809f4ac464b4045808a013a03dc85300eb000c1fe407380a2048c10f815e80c700d43c38063160101beabc8c0e80d709b4033c6c1022a0e4c438404d809a072c931801b02bd0196225816280c7107c00184151651018600183708077006c01d405d8006594202dc5f32e05015e09a82530641014e15c80228097000c5fd4043800656d201dc0030bd500e6001802a806b000c6a04033806600ec02d8d9c8067015c0218d97007236a401980a71b5a14cc3eb8da300b6367402592f3013600d4016805301d9016e0ef8057807236a401980a71b5a2efc0218d970a661f5c6d1844d001207a46c682610d52020c188863d0402361a019c207007236a40088032808700e46d48055006700cc6544039808614cc01c8057177e13142278533015a054202bc207077d014e2e685d31b0e3634354863f08ea037c4dc84af12f249dc8b6404780e60262021c7b31b3900ce3dd8032807f1a340954039898a1c543bb876506aa085c9bb40358f7e1f240258da680671ddc6ce40318cd62b62017c5ad0a0900a645889270c1615e4aba94a0804f00f491f977f01e640da012c243048a548200ccc151855005637e89d70d31002ea2395c2800b0bd455c917e8007002c00c80032c7e0002001c0030032006c0028015004e1d9401240278ede005600180d901aa006407883c90036035c065800512ba101400a88452f2e00943bb845115c50096509842915ad007e3cf8ae48033000c002806700321dec0888ae08033294c20f8a128017002c07b87650792006c001800b2f22036406b80d50196009c4ae840b01e20004425914b06fe1dd4204861b0069002e001800513c210842138a530036284a001c01f0eca006400583c9003e595c012939b02de0bac9fb8223089600041f48003027d007e00c800b003e00a40bc8175273605bc0c3871905d2112c39a93f7000247bc28980cc8053002c00f801900521ddc01840298052006c02b802e8063002c00c801f08a2006c1d980290896114c01180310002042c08d945d054601d40458735068604a43f980a520f2426c028834d1e2100c63bd801e805f0ac4052830880530f2400d83e905620af405280f4803f0064005801f02f205d49cd816f00620ba42258edb27ee0004b83866700c9007e014800b003600143c0801e80530064005801b004a4fdc3c44025800a002c00d801f28160066012876b0031009600c87650032002c019800b08a2002c014802f02b204d400d8005004a018c214872c805f002c00c802f00671dbc000402f80160f2422883e908a60094017803300a6016c38440338052002c00c83c90066213c202844b2bbe060c240839307d2006c22886d919c100ce005802908a6009401783c9003611441f481ab0032213c176800300f6089c288867904760842017c00500361144021844b005e1edc209402f80fe320a014c0050016006c00f80258ede00660058453001600641f380288033002c00c8451005e00940118777086100be0058019005200bc0aa814b065a54b2017c01b0dda54b2014c00b004a0064228803300521ac43bb878a805300cc0058019004a00a43bb83c907d2114400d8039007e1314017403f838a0d8c3da87bd085a2c9201cc10b0f6e0502017d5470b5a02d43854029801600640128777005e206c1e483e9057a0ac4228844b00361ccc28a80290ace1662014c001003602bc068876d0052375a019c00b0032114422580250002006c0198039007e01743bb806f008d01761e483e9089607540eb83b500061542023c00b003211441e4801b0766017440d881d007e0094000803307d20ac4225818326960ffc3a880470eda0ed4ac1405d807e002c00c8025000200cc01c83c907d20af415884510896006c02e806100d6511c3bb8a8b008e01be0b082330f6e02ea023c0010dba006c0508029885200a201fc00b00320094000803307920fa4158844b003603ec07587770016006422883c900360ecc01f881d004a0004019844b07d20ac407d818302fe0ffc9a582830ea21b7482381e50852) (q (ReplayFast.packedGroup 6 0x9201ec41f000600f468287811a061ecc3bd8cfe807b0be4025401f88a2114c01e89f108965e6451b89fd2f222b0c548801f150100f6264804f02ba053c01e832d0b9e0a0c39a404f8992177cb9e403d8992299401a403bac1600d201bc05d0076357a014c0d31a29009e09e8022804b1edc651400584ee16d40fe4001800259bc000963f00021dbc0318067000601a40138005084e10543408b42800b000400d940b0ce218f402780050346067c3648025082e306a012c01b00022b6c4a489750dea1a84b168028800b18f400d8001000a20fc02b940b00fa19c428781a90a365bac02780371cf239f473f803d026a112c791802500b21a841404059835a18f400d86f512ee255c02c8c2318be313c2f0883c80b33a1409a8f230c7a006c1ed873b0e7a3a1c291820907da016460c85e10c2100f600d804f04ca000441f801b281601f402781bd1cee22f4012897d0dea1a8406e40378036015c01f8597009e06d40d781a700da00dc01e8fa8806f006c0278057007e0004a05806b0036015c01f85950b3600044ba86f50d4254840378f9b1e5200940978fb906de01947c6808f046e268c01b92411db901be2cb803d837200f4249889112421ecc258406d8036015c01f85950b36013c00081a928163eac7e88f2b1f3a06e4447806d12ea1bd43509521025e3eec1b781b31f1e019699d821b00c901b600d806b9292020a014c60d02e2182c7fb8c2318422534386873e804f00040318057003601a4338851b0a2a143c001883f281601f40d4800500ce18f403586a12a42009c01f804f019204d401486f92836068c740402992ea252403d8adb00ed009e036806f025e01c40398ea1211a422c7d681b50052009a039c3051d023acc1f881a30c162d02035c00100c6015c00d80690ce2146c28a850f000620fca05807d000a019c31e806b00da006c01f804f01921bcc09a8975129201ec56d89f500e6317462c87ab0f7611448b68bf2810701dc7fb807b8f66313203bc7b318b901ce56d8c3f0f723172035c01b00ae00040018005107e502c03e80630a2a146c035806e80e33a5c182903680df3aa48408fbd060a069c02740698ef60002033c0010ef6019c02b806880d711441d94069884e01da033c01b00ce000c60f40678036105c0274063a296000202bc7810001013e02780571629013e0278b110f021ecc01f4057809e00e4588404f8ef600d201fc04d007e303a026c003184e013c0018c27009a323c0038c770cfa452c648940b18c2015c6298453089618240808b9880af118c03489e300ae487a003c003184e001c20c8c8e809f105c58940078006309c20b8b13000e013c61b405b8006087201dc0032a890086bcc80208057000cb08402380f635a2007c0030b51001e001806f000e31b401d8b9903c6000c6138147192219840078c60800f000c6138007192200fc607804f186e008c647867b10ae114440d8bf50f62322c07c83628047001c6488003184e00ac30a8c810e2a03e401182b90929013e01f844b181d00fe0019578807700fc5898417007500fe139803f009a323a01fc661007d0136001911c807f19eca43870b016e1c1201dc003184d00564c289b50e525cfa009c013002a1dbc6a84015802600546ab87811aa6000c67e948f136e25fc3bd8d4f02f61e1c6034015802658fc0318003082e33f2009c00303d5003e2348e38801b01d41ed801b010a323a005d3050075001e007804d001a17543f886c1050a0b645448007158a09240054007800e003c22685db0ba600343168847151216b405597330c6a047c0274007801e013400685d50fe21b0414282d91512001c0fc800b85e6002a003c007009a000422b400f801a0b6436080db036e0a141248a890baa1fc4026823b0017004cb994007801a17543f88a8906f2001c412800e800f005400688471512113c1bc862d0d8200fc00580710ab6001a005c03f001a0de436080db108e002a01fc00d108e113c36081f3007e1a6a00ac04d000200342ea805b002a06740b185cd0e91005603380030d82003406d884706f2005441285ad0015019e02d80030d8258340268001001a211c4df869b02c607d40f7405b801a19e43164015809a000400685d50fe21b0406d82850c5a211c5448ac504920a0417993950029013e0718558809b003433b862c807f000c0f7400d807e003433b80c6807f003404380c6802b570c0b2866f04d1003e0e7823a801b2a24360800f001a09d410d8ac50d362074033821300d50036360800f2c1a00fc0068105067e207400a400d801e00fc04180010d8258340268a8903f2016c40e881b0d2e2b1403987031dee0c8c2398873001a013c0c4810909ca095ca74905680e7003c01f8083039a00d202dc00f007e020c00086c12c1a04ac0338115039a0ea40b1805b0336063c03987f681071b04544883f073a04e433d802500ca0a0201fc19d0d82003cb0683a10d7e212cae0803f02d21c0430e94d702c6006c05f403f81621adc36095c107422a2413983150889003e001800e8027111401a400f807e2a24360800f2a4221c4439931d103a2b14850823f0106062404687010c2a14640eb8013170a1eb45c0408d8d821c0ca9080878cf200d2041c00f0d825484041400f8d82003c13b8094801f090c54486c1010e003c1c988670b16023423d40878d82) (ReplayFast.packedGroup 5 0x3e299800e8027006c02640118022008c3d9801f002d0046008802f0f761ddc00b40118022014c3dc805e8023011c01c80270022004c02a844d00ad004e0238039004e0044009804b0006012440a89b51212113402781dd00ad009e00e8061004d0046014801108aa0162008c777002e1eec008802e80af015c00740618f5a017e03f801680af081c0278461022e050c02b404b8d421a9c354800f062e015a00fc77f003d00d600d8034808f1e040254021800e00ba00fc025004100760018047004a103c00f801b0909001e003801c801b001c006405d800e020202dc0070541016600381488023001c0084057800e34fa029c0071a4901460038ba2809f001c68a4049800e3412023c0071b4d01160038cc48083001c66e403d800e33c201dc007195d00e60038d6c806f001c6544035800e3112018c00719a100be0038c9c805b001c5fb4029800e2ed2010c0071821007e0038c8c8033143caf540078072214c00b80890072214c00b8025003600643bb80070f6e007c01280030181006600186150072214c00b804507ce00e442980170eee006c00080250006112c00c847d0042214c02d86150072005c02282b1057a007c38a80290eca011c3b680d101c20ed405786048053007c00d802506c5008622988530072022400b401f8072214c00b8053011100760019600802f018400d803680171aec3854005800a19c453f9424800b00d4002801702b219cc02b80210085001600f801702b200ec26186730bea170c002801d00064c14014800b0ce600bc0168021005500be00b86730076000c98286830ff100b6005872c8053003c0098bb51a2a341469f80290081002e2619729002e05640f084c3013a00dc02187850f6601d2002c02d098629544108031007600140ac800b0092010a016c031005e0144335803b00be0004228800a803f113c2619729005a007c01a867303c21134261930501de1cb419d85af0ff23fe4096401f805a007c044402d8072112c02740058ae65e5c002401d81162b42007c00f005a103c00e400f8f0e003a016c00f000600943c38c1c801f00b4007401d803a00b6016878100ba006c01e802500361ecc026402d80360164016405d88a2016402e877b19ae1edc713405d80b2006c3ba802c80b3000c00d80252cb500f60128c68805b0094637401d804a3012002c66f09061c8c016801d07ae00141028189007a039a02bc03900b9013e044805c8097000403c403d86720c0a019c4510085005623483c5106e1714354921d0c7e0052012c415083e0be40128429006500960128003007a1e043bd8d9b08a21eec65340258ef6000c01e87b308a2))) (q (ReplayFast.packedGroup 3 0x1ee40134001800e00040048011002e1eb400e87bb003e00ac018802d002a0084028803b007a16bc02e8117001e04942b180190a22002a010c7bb08a6008200ac02b0022005c3dd802d007600f402280090062010400a8022805b004400b87bb0056112c010402b803e1e1401940098012004400b87bb004a00b400d8020803f001c0064011800e1ddc00640078f6e007c00387ff0022006c015401f803e1144008401f8f66007c00b40018002011c03a402b804a016a014cc09081e3082009c0250026009e01a822e802700943dc87b5002e009c3bb8012804f1ee400b87b500861de403a4023800600da00fc77f0055) (q (ReplayFast.packedGroup 1 0x9401f80050f66009401440018f020002004c00108a21dec00d8781004a092c01f40078f0e0002002c77b0003004c0028007000200940068777002e) (ReplayFast.packedGroup 0 0xc00080070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40661 : (runProg 6 (evenMask 217) (s40661,get4 s40661 0) p40661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h94 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s40661 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u54 Z2881 54),Z7328,(R u1 Z4 1)⟩,⟨Z649,Z4126,Z649,Z649⟩,⟨Z1387,Z5078,Z1387,Z1387⟩,⟨Z2194,Z5791,Z2194,Z2194⟩⟩,⟨⟨Z184,Z3323,Z7583,Z184⟩,⟨(R Z809 u96 96),Z4408,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1603 u96 96),Z5180,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2295,Z6759,Z2295,Z2295⟩⟩,⟨⟨(R u71 Z362 71),Z3550,Z7823,(R u71 Z362 71)⟩,⟨(R u28 Z975 28),Z4752,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u100 Z1851 100),Z5323,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2498,Z6955,Z2498,Z2498⟩⟩,⟨⟨Z523,Z3789,Z523,Z523⟩,⟨(R u71 Z1158 71),Z4892,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),Z5462,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z7166,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z2961 121),Z7379,(R u65 Z25 65)⟩,⟨(R u94 Z684 94),Z4180,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5096,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2225,Z5825,Z2225,Z2225⟩⟩,⟨⟨Z268,Z3382,Z7659,Z268⟩,⟨Z864,Z4586,Z864,Z864⟩,⟨(R u65 Z1695 65),Z5212,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,Z6813,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z415 65),Z3633,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u116 Z1012 116),Z4778,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1879,Z5369,Z1879,Z1879⟩,⟨(R u121 Z2550 121),Z7037,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z551,Z3859,Z551,Z551⟩,⟨Z1205,Z4934,Z1205,Z1205⟩,⟨(R Z2055 u36 36),Z5500,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7198,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u121 Z3046 121),Z7437,(R u1 Z41 1)⟩,⟨(R u71 Z736 71),Z4270,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u94 Z1478 94),Z5142,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2245,Z5852,Z2245,Z2245⟩⟩,⟨⟨(R u7 Z312 7),Z3445,Z7708,(R u7 Z312 7)⟩,⟨Z912,Z4642,Z912,Z912⟩,⟨Z1746,Z5273,Z1746,Z1746⟩,⟨Z2430,Z6886,Z2430,Z2430⟩⟩,⟨⟨Z456,Z3690,Z456,Z456⟩,⟨Z1073,Z4804,Z1073,Z1073⟩,⟨Z1923,Z5389,Z1923,Z1923⟩,⟨(R Z2635 u52 52),Z7063,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z574,Z3967,Z574,Z574⟩,⟨(R u57 Z1242 57),Z4969,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2080,Z5576,Z2080,Z2080⟩,⟨Z2826,Z7245,Z2826,Z2826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3234 u61 61) u64 64),Z7475,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u32 Z774 32),Z4312,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1557 32),Z5162,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2274,Z6713,Z2274,Z2274⟩⟩,⟨⟨(R u71 Z330 71),Z3498,Z7782,(R u71 Z330 71)⟩,⟨Z945,Z4707,Z945,Z945⟩,⟨(R Z1789 u36 36),Z5299,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2450,Z6918,Z2450,Z2450⟩⟩,⟨⟨Z488,Z3737,Z488,Z488⟩,⟨(R u94 Z1113 94),Z4865,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R Z1973 u118 118),Z5407,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2659,Z7121,Z2659,Z2659⟩⟩,⟨⟨Z605,Z4028,Z605,Z605⟩,⟨(R (R Z1313 u30 30) u58 58),Z5057,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2145,Z5755,Z2145,Z2145⟩,⟨Z2859,Z7289,Z2859,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u116 Z2911 116),Z7339,(R u1 Z12 1)⟩,⟨Z653,Z4146,Z653,Z653⟩,⟨(R Z1391 u92 92),Z5082,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2206,Z5797,Z2206,Z2206⟩⟩,⟨⟨Z188,Z3328,Z7602,Z188⟩,⟨(R u1 Z817 1),Z4532,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5185,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6764,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z3591,Z7829,(R u71 Z366 71)⟩,⟨Z982,Z4758,Z982,Z982⟩,⟨(R u100 Z1855 100),Z5329,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2505 u128 128),Z6983,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z531,Z3822,Z531,Z531⟩,⟨(R u71 Z1167 71),Z4903,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),Z5476,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z2714 116),Z7177,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3018,Z7388,(R u65 Z29 65)⟩,⟨Z705,Z4196,Z705,Z705⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5100,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2232,Z5836,Z2232,Z2232⟩⟩,⟨⟨Z289,Z3388,Z7672,Z289⟩,⟨Z891,Z4596,Z891,Z891⟩,⟨(R u65 Z1703 65),Z5220,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2407,Z6834,Z2407,Z2407⟩⟩,⟨⟨(R u65 Z424 65),Z3644,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1032,Z4784,Z1032,Z1032⟩,⟨Z1898,Z5374,Z1898,Z1898⟩,⟨(R u54 Z2566 54),Z7045,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨Z555,Z3864,Z555,Z555⟩,⟨Z1220,Z4942,Z1220,Z1220⟩,⟨(R u100 Z2061 100),Z5506,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2771 u125 125),Z7219,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z3056 121),Z7443,(R u1 Z45 1)⟩,⟨(R u71 Z745 71),Z4282,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1499 u125 125),Z5148,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2252,Z5858,Z2252,Z2252⟩⟩,⟨⟨(R u7 Z317 7),Z3451,Z7715,(R u7 Z317 7)⟩,⟨Z916,Z4660,Z916,Z916⟩,⟨(R u100 Z1752 100),Z5278,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2434,Z6890,Z2434,Z2434⟩⟩,⟨⟨Z462,Z3708,Z462,Z462⟩,⟨Z1077,Z4811,Z1077,Z1077⟩,⟨(R u54 Z1930 54),Z5394,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u116 Z2644 116),Z7071,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z581,Z3979,Z581,Z581⟩,⟨(R u121 Z1265 121),Z5019,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),Z5711,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2836,Z7260,Z2836,Z2836⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3256,Z7485,(R u71 (R u65 Z115 65) 71)⟩,⟨Z780,Z4342,Z780,Z780⟩,⟨Z1566,Z5166,Z1566,Z1566⟩,⟨Z2278,Z6732,Z2278,Z2278⟩⟩,⟨⟨Z334,Z3505,Z7790,Z334⟩,⟨Z954,Z4724,Z954,Z954⟩,⟨(R u100 Z1793 100),Z5304,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2454,Z6923,Z2454,Z2454⟩⟩,⟨⟨Z492,Z3750,Z492,Z492⟩,⟨(R Z1125 u118 118),Z4870,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1977,Z5415,Z1977,Z1977⟩,⟨(R u116 Z2697 116),Z7141,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z620,Z4042,Z620,Z620⟩,⟨(R (R Z1338 u92 92) u122 122),Z5063,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5768,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2864,Z7298,Z2864,Z2864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2940 57),Z7349,(R u1 Z16 1)⟩,⟨(R Z674 u46 46),Z4166,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u28 Z1397 28),Z5086,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2212,Z5805,Z2212,Z2212⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3352,Z7627,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z845 65),Z4548,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,Z5191,Z1659,Z1659⟩,⟨Z2334,Z6779,Z2334,Z2334⟩⟩,⟨⟨(R u71 Z370 71),Z3606,Z7837,(R u71 Z370 71)⟩,⟨Z997,Z4762,Z997,Z997⟩,⟨(R u100 Z1859 100),Z5334,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2518 57),Z6991,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z541,Z3830,Z541,Z541⟩,⟨(R u71 Z1174 71),Z4910,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),Z5486,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u54 Z2729 54),Z7183,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z3022 57),Z7400,(R u65 Z33 65)⟩,⟨(R u7 Z714 7),Z4240,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1458,Z5108,Z1458,Z1458⟩,⟨Z2236,Z5840,Z2236,Z2236⟩⟩,⟨⟨Z295,Z3422,Z7684,Z295⟩,⟨Z899,Z4611,Z899,Z899⟩,⟨(R Z1735 u36 36),Z5258,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2417,Z6852,Z2417,Z2417⟩⟩,⟨⟨(R u65 Z431 65),Z3651,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1050,Z4791,Z1050,Z1050⟩,⟨Z1903,Z5380,Z1903,Z1903⟩,⟨Z2596,Z7049,Z2596,Z2596⟩⟩,⟨⟨Z561,Z3880,Z561,Z561⟩,⟨(R Z1229 u96 96),Z4947,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u100 Z2069 100),Z5549,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7233,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 Z3060 121),Z7458,(R u65 Z66 65)⟩,⟨(R u71 Z751 71),Z4290,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5153,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2261,Z5863,Z2261,Z2261⟩⟩,⟨⟨(R u71 Z321 71),Z3456,Z7727,(R u71 Z321 71)⟩,⟨Z926,Z4675,Z926,Z926⟩,⟨Z1756,Z5283,Z1756,Z1756⟩,⟨Z2439,Z6895,Z2439,Z2439⟩⟩,⟨⟨Z478,Z3715,Z478,Z478⟩,⟨(R u54 Z1086 54),Z4824,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1937,Z5398,Z1937,Z1937⟩,⟨(R u116 Z2648 116),Z7077,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R Z593 u92 92),Z3990,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u121 Z1276 121),Z5038,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),Z5740,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2849,Z7265,Z2849,Z2849⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3260 u125 125) u128 128),Z7503,Z141⟩,⟨Z795,Z4351,Z795,Z795⟩,⟨Z1592,Z5172,Z1592,Z1592⟩,⟨(R u100 Z2282 100),Z6742,(R u100 Z2282 100),(R u100 Z2282 100)⟩⟩,⟨⟨(R u7 Z338 7),Z3519,Z7798,(R u7 Z338 7)⟩,⟨Z966,Z4735,Z966,Z966⟩,⟨(R u100 Z1799 100),Z5312,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2472,Z6929,Z2472,Z2472⟩⟩,⟨⟨Z503,Z3757,Z503,Z503⟩,⟨(R u7 Z1137 7),Z4881,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z5424,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2701 116),Z7153,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨Z631,Z4060,Z631,Z631⟩,⟨(R u28 Z1349 28),Z5067,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2171,Z5776,Z2171,Z2171⟩,⟨Z2869,Z7303,Z2869,Z2869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R u57 Z2948 57) u58 58) u61 61),Z7366,(R u65 Z20 65)⟩,⟨(R (R Z678 u30 30) u46 46),Z4172,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5092,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2220,Z5814,Z2220,Z2220⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3359,Z7639,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z853 65),Z4564,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1674 1),Z5204,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6789,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z3618,Z7847,(R u1 Z392 1)⟩,⟨(R u116 Z1003 116),Z4769,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5364,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u121 Z2542 121),Z7021,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z546,Z3839,Z546,Z546⟩,⟨Z1195,Z4918,Z1195,Z1195⟩,⟨Z2046,Z5495,Z2046,Z2046⟩,⟨Z2757,Z7193,Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z3032 57),Z7419,(R u1 Z37 1)⟩,⟨(R u7 Z722 7),Z4254,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5113,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2240,Z5846,Z2240,Z2240⟩⟩,⟨⟨(R u7 Z305 7),Z3428,Z7701,(R u7 Z305 7)⟩,⟨Z908,Z4618,Z908,Z908⟩,⟨(R u100 Z1740 100),Z5266,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2425,Z6875,Z2425,Z2425⟩⟩,⟨⟨Z446,Z3666,Z446,Z446⟩,⟨Z1062,Z4796,Z1062,Z1062⟩,⟨Z1914,Z5384,Z1914,Z1914⟩,⟨Z2629,Z7057,Z2629,Z2629⟩⟩,⟨⟨(R u28 Z565 28),Z3885,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1233 u96 96),Z4952,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u100 Z2073 100),Z5565,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7240,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3211,Z7467,(R u65 Z70 65)⟩,⟨(R u32 Z770 32),Z4306,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1553,Z5157,Z1553,Z1553⟩,⟨(R u100 Z2270 100),Z5869,(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨(R u71 Z326 71),Z3488,Z7775,(R u71 Z326 71)⟩,⟨Z941,Z4695,Z941,Z941⟩,⟨Z1765,Z5292,Z1765,Z1765⟩,⟨Z2444,Z6900,Z2444,Z2444⟩⟩,⟨⟨Z482,Z3722,Z482,Z482⟩,⟨Z1105,Z4860,Z1105,Z1105⟩,⟨Z1951,Z5403,Z1951,Z1951⟩,⟨Z2655,Z7091,Z2655,Z2655⟩⟩,⟨⟨(R Z597 u92 92),Z4012,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1282,Z5045,Z1282,Z1282⟩,⟨(R u121 Z2126 121),Z5748,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2853,Z7283,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3318,Z7521,(R Z164 u36 36)⟩,⟨(R Z805 u96 96),Z4362,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1598,Z5176,Z1598,Z1598⟩,⟨(R u100 Z2286 100),Z6751,(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨(R u7 Z342 7),Z3525,Z7812,(R u7 Z342 7)⟩,⟨Z970,Z4748,Z970,Z970⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5318,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6939,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z517,Z3762,Z517,Z517⟩,⟨(R u7 Z1145 7),Z4886,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),Z5429,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2705 116),Z7158,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z641,Z4103,Z641,Z641⟩,⟨Z1381,Z5072,Z1381,Z1381⟩,⟨(R Z2186 u122 122),Z5786,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2875,Z7309,Z2875,Z2875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2888,Z7332,(R u1 Z5 1)⟩,⟨Z650,Z4128,Z650,Z650⟩,⟨(R Z1388 u92 92),Z5079,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2196,Z5794,Z2196,Z2196⟩⟩,⟨⟨(R u100 Z185 100),Z3325,Z7584,(R u100 Z185 100)⟩,⟨(R Z810 u96 96),Z4414,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1604 u96 96),Z5181,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2310,Z6760,Z2310,Z2310⟩⟩,⟨⟨(R u71 Z363 71),Z3566,Z7824,(R u71 Z363 71)⟩,⟨Z976,Z4753,Z976,Z976⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5324,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6973,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨Z525,Z3806,Z525,Z525⟩,⟨(R u71 Z1161 71),Z4898,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),Z5467,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z2710 116),Z7167,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z2962 121),Z7380,(R u65 Z26 65)⟩,⟨Z689,Z4182,Z689,Z689⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5097,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2226,Z5826,Z2226,Z2226⟩⟩,⟨⟨Z270,Z3384,Z7660,Z270⟩,⟨Z877,Z4590,Z877,Z877⟩,⟨(R u65 Z1698 65),Z5216,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2402,Z6814,Z2402,Z2402⟩⟩,⟨⟨(R u65 Z418 65),Z3635,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u116 Z1015 116),Z4780,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1893,Z5370,Z1893,Z1893⟩,⟨(R u121 Z2551 121),Z7038,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u28 Z552 28),Z3860,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1209,Z4935,Z1209,Z1209⟩,⟨(R u100 Z2057 100),Z5501,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7199,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z3047 121),Z7439,(R u1 Z42 1)⟩,⟨(R u71 Z739 71),Z4274,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u94 Z1481 94),Z5145,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2246,Z5854,Z2246,Z2246⟩⟩,⟨⟨(R u7 Z314 7),Z3446,Z7709,(R u7 Z314 7)⟩,⟨Z913,Z4644,Z913,Z913⟩,⟨(R u100 Z1749 100),Z5274,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2431,Z6887,Z2431,Z2431⟩⟩,⟨⟨Z458,Z3691,Z458,Z458⟩,⟨Z1074,Z4807,Z1074,Z1074⟩,⟨Z1924,Z5390,Z1924,Z1924⟩,⟨(R u116 Z2640 116),Z7064,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z576,Z3974,Z576,Z576⟩,⟨(R u57 Z1244 57),Z5013,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,Z5584,Z2083,Z2083⟩,⟨Z2827,Z7247,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3235 u61 61) u64 64),Z7479,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u32 Z775 32),Z4316,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R u32 Z1560 32),Z5163,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2275,Z6715,Z2275,Z2275⟩⟩,⟨⟨(R u71 Z331 71),Z3500,Z7783,(R u71 Z331 71)⟩,⟨Z947,Z4712,Z947,Z947⟩,⟨(R Z1790 u36 36),Z5300,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2451,Z6919,Z2451,Z2451⟩⟩,⟨⟨Z489,Z3738,Z489,Z489⟩,⟨Z1114,Z4866,Z1114,Z1114⟩,⟨(R (R Z1974 u110 110) u118 118),Z5410,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2665,Z7124,Z2665,Z2665⟩⟩,⟨⟨Z609,Z4031,Z609,Z609⟩,⟨(R u94 Z1319 94),Z5058,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2151,Z5758,Z2151,Z2151⟩,⟨Z2860,Z7291,Z2860,Z2860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z2914,Z7340,(R u1 Z13 1)⟩,⟨Z654,Z4150,Z654,Z654⟩,⟨(R Z1392 u92 92),Z5083,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2207,Z5799,Z2207,Z2207⟩⟩,⟨⟨Z194,Z3333,Z7607,Z194⟩,⟨(R u1 Z823 1),Z4535,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 Z1614 32),Z5187,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6768,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z3593,Z7831,(R u71 Z367 71)⟩,⟨(R u28 Z984 28),Z4759,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5330,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6984,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z535,Z3823,Z535,Z535⟩,⟨(R u71 Z1169 71),Z4904,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),Z5477,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2719,Z7179,Z2719,Z2719⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 Z3019 57),Z7392,(R u65 Z30 65)⟩,⟨(R u7 Z707 7),Z4212,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5101,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2233,Z5837,Z2233,Z2233⟩⟩,⟨⟨Z292,Z3390,Z7674,Z292⟩,⟨Z892,Z4602,Z892,Z892⟩,⟨(R u65 Z1704 65),Z5229,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2408,Z6835,Z2408,Z2408⟩⟩,⟨⟨(R u65 Z427 65),Z3645,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1044,Z4785,Z1044,Z1044⟩,⟨Z1899,Z5375,Z1899,Z1899⟩,⟨(R u54 Z2579 54),Z7046,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u28 Z556 28),Z3866,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1221,Z4944,Z1221,Z1221⟩,⟨(R u100 Z2062 100),Z5507,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7220,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z3057 121),Z7454,(R u65 Z62 65)⟩,⟨(R u71 Z746 71),Z4284,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5150,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2254,Z5860,Z2254,Z2254⟩⟩,⟨⟨(R u71 Z318 71),Z3452,Z7717,(R u71 Z318 71)⟩,⟨Z917,Z4666,Z917,Z917⟩,⟨(R u100 Z1753 100),Z5279,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2435,Z6892,Z2435,Z2435⟩⟩,⟨⟨Z469,Z3710,Z469,Z469⟩,⟨Z1079,Z4812,Z1079,Z1079⟩,⟨Z1931,Z5395,Z1931,Z1931⟩,⟨(R u116 Z2645 116),Z7073,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z583,Z3984,Z583,Z583⟩,⟨(R u121 Z1270 121),Z5020,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),Z5719,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2838,Z7261,Z2838,Z2838⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3257,Z7487,(R u71 (R u65 Z125 65) 71)⟩,⟨Z785,Z4346,Z785,Z785⟩,⟨Z1579,Z5168,Z1579,Z1579⟩,⟨(R u100 Z2279 100),Z6733,(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨(R u7 Z335 7),Z3506,Z7791,(R u7 Z335 7)⟩,⟨Z958,Z4730,Z958,Z958⟩,⟨(R u100 Z1794 100),Z5307,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2459,Z6924,Z2459,Z2459⟩⟩,⟨⟨Z493,Z3753,Z493,Z493⟩,⟨Z1129,Z4873,Z1129,Z1129⟩,⟨(R u7 Z1981 7),Z5416,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z7144,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z621,Z4044,Z621,Z621⟩,⟨Z1341,Z5064,Z1341,Z1341⟩,⟨(R (R Z2162 u46 46) u58 58),Z5771,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2865,Z7299,Z2865,Z2865⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2941 57),Z7362,(R u1 Z17 1)⟩,⟨(R (R Z675 u30 30) u46 46),Z4168,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u28 Z1398 28),Z5087,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2216,Z5808,Z2216,Z2216⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3353,Z7631,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z847 65),Z4554,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1663 1),Z5192,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2336,Z6780,Z2336,Z2336⟩⟩,⟨⟨Z386,Z3610,Z7839,Z386⟩,⟨Z999,Z4765,Z999,Z999⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5337,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u121 Z2535 121),Z7002,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z543,Z3833,Z543,Z543⟩,⟨(R u71 Z1175 71),Z4912,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,Z5488,Z2030,Z2030⟩,⟨Z2735,Z7184,Z2735,Z2735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u57 Z3029 57),Z7407,(R u65 Z34 65)⟩,⟨(R u7 Z716 7),Z4244,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1461,Z5109,Z1461,Z1461⟩,⟨Z2237,Z5841,Z2237,Z2237⟩⟩,⟨⟨Z298,Z3424,Z7697,Z298⟩,⟨Z902,Z4612,Z902,Z902⟩,⟨(R Z1736 u36 36),Z5262,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2422,Z6864,Z2422,Z2422⟩⟩,⟨⟨Z436,Z3661,Z436,Z436⟩,⟨Z1053,Z4792,Z1053,Z1053⟩,⟨Z1905,Z5381,Z1905,Z1905⟩,⟨(R u116 Z2602 116),Z7050,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u28 Z562 28),Z3881,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1230 u96 96),Z4949,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2070,Z5550,Z2070,Z2070⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7234,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3071,Z7463,(R u65 Z67 65)⟩,⟨Z758,Z4292,Z758,Z758⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5154,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R Z2264 u36 36),Z5864,(R Z2264 u36 36),(R Z2264 u36 36)⟩⟩,⟨⟨(R u71 Z322 71),Z3458,Z7729,(R u71 Z322 71)⟩,⟨Z935,Z4684,Z935,Z935⟩,⟨Z1757,Z5286,Z1757,Z1757⟩,⟨Z2440,Z6896,Z2440,Z2440⟩⟩,⟨⟨Z479,Z3716,Z479,Z479⟩,⟨Z1088,Z4825,Z1088,Z1088⟩,⟨(R u54 Z1940 54),Z5400,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u116 Z2649 116),Z7078,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z594,Z3996,Z594,Z594⟩,⟨(R u121 Z1277 121),Z5042,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2121 121),Z5741,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2850,Z7267,Z2850,Z2850⟩⟩⟩,⟨⟨⟨Z155,(R (R Z3261 u125 125) u128 128),Z7508,Z155⟩,⟨Z797,Z4354,Z797,Z797⟩,⟨Z1594,Z5173,Z1594,Z1594⟩,⟨(R u100 Z2283 100),Z6743,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨(R u7 Z339 7),Z3521,Z7802,(R u7 Z339 7)⟩,⟨Z967,Z4737,Z967,Z967⟩,⟨Z1817,Z5313,Z1817,Z1817⟩,⟨(R (R Z2475 u46 46) u64 64),Z6933,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z506,Z3758,Z506,Z506⟩,⟨(R u7 Z1139 7),Z4882,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z5425,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 (R u100 Z2702 100) 116),Z7154,(R u116 (R u100 Z2702 100) 116),(R u116 (R u100 Z2702 100) 116)⟩⟩,⟨⟨Z632,Z4082,Z632,Z632⟩,⟨Z1358,Z5069,Z1358,Z1358⟩,⟨Z2177,Z5777,Z2177,Z2177⟩,⟨Z2872,Z7304,Z2872,Z2872⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2955 121),Z7367,(R u65 Z21 65)⟩,⟨Z679,Z4176,Z679,Z679⟩,⟨(R u28 Z1403 28),Z5093,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2222,Z5815,Z2222,Z2222⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3372,Z7642,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z854 65),Z4571,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5205,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6798,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z3619,Z7850,(R u1 Z398 1)⟩,⟨(R u116 Z1006 116),Z4774,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5365,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u121 Z2544 121),Z7030,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z547,Z3841,Z547,Z547⟩,⟨(R u32 Z1197 32),Z4919,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2050,Z5496,Z2050,Z2050⟩,⟨Z2758,Z7194,Z2758,Z2758⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z3033 57),Z7420,(R u1 Z38 1)⟩,⟨(R u7 Z723 7),Z4256,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5114,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2241,Z5848,Z2241,Z2241⟩⟩,⟨⟨(R u7 Z306 7),Z3430,Z7702,(R u7 Z306 7)⟩,⟨Z909,Z4619,Z909,Z909⟩,⟨(R u100 Z1741 100),Z5268,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2426,Z6878,Z2426,Z2426⟩⟩,⟨⟨Z447,Z3670,Z447,Z447⟩,⟨Z1067,Z4797,Z1067,Z1067⟩,⟨Z1919,Z5385,Z1919,Z1919⟩,⟨Z2632,Z7059,Z2632,Z2632⟩⟩,⟨⟨(R u28 Z566 28),Z3886,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1234 u96 96),Z4960,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u100 Z2074 100),Z5570,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7241,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3231,Z7469,(R u65 Z71 65)⟩,⟨Z771,Z4308,Z771,Z771⟩,⟨(R u32 Z1554 32),Z5158,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2271,Z5870,Z2271,Z2271⟩⟩,⟨⟨(R u71 Z327 71),Z3489,Z7776,(R u71 Z327 71)⟩,⟨Z942,Z4699,Z942,Z942⟩,⟨Z1779,Z5295,Z1779,Z1779⟩,⟨Z2446,Z6901,Z2446,Z2446⟩⟩,⟨⟨Z485,Z3729,Z485,Z485⟩,⟨(R u94 Z1107 94),Z4861,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1954,Z5404,Z1954,Z1954⟩,⟨Z2656,Z7103,Z2656,Z2656⟩⟩,⟨⟨(R Z598 u92 92),Z4014,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1288,Z5052,Z1288,Z1288⟩,⟨(R u121 Z2128 121),Z5750,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2854,Z7284,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3319,Z7535,(R Z165 u36 36)⟩,⟨Z806,Z4364,Z806,Z806⟩,⟨(R Z1600 u96 96),Z5177,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2287,Z6755,Z2287,Z2287⟩⟩,⟨⟨(R u7 Z343 7),Z3545,Z7814,(R u7 Z343 7)⟩,⟨Z971,Z4749,Z971,Z971⟩,⟨(R u100 Z1848 100),Z5319,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2485,Z6942,Z2485,Z2485⟩⟩,⟨⟨Z518,Z3763,Z518,Z518⟩,⟨(R u7 Z1146 7),Z4887,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z5458,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7159,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨Z644,Z4114,Z644,Z644⟩,⟨Z1384,Z5073,Z1384,Z1384⟩,⟨(R (R Z2187 u110 110) u122 122),Z5787,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z2876,Z7311,Z2876,Z2876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u54 Z2894 54),Z7334,(R u1 Z6 1)⟩,⟨Z651,Z4130,Z651,Z651⟩,⟨(R Z1389 u92 92),Z5080,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2198,Z5795,Z2198,Z2198⟩⟩,⟨⟨(R u100 Z186 100),Z3326,Z7585,(R u100 Z186 100)⟩,⟨Z811,Z4416,Z811,Z811⟩,⟨Z1605,Z5182,Z1605,Z1605⟩,⟨(R (R Z2316 u46 46) u61 61),Z6761,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z3570,Z7826,(R u71 Z364 71)⟩,⟨(R u28 Z978 28),Z4754,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u100 Z1853 100),Z5325,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6976,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z526,Z3818,Z526,Z526⟩,⟨(R u71 Z1163 71),Z4899,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),Z5469,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 (R u100 Z2711 100) 116),Z7169,(R u116 (R u100 Z2711 100) 116),(R u116 (R u100 Z2711 100) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z2963 121),Z7382,(R u65 Z27 65)⟩,⟨(R u94 Z692 94),Z4184,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u28 Z1409 28),Z5098,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2228,Z5830,Z2228,Z2228⟩⟩,⟨⟨Z271,Z3385,Z7666,Z271⟩,⟨Z885,Z4594,Z885,Z885⟩,⟨(R u65 Z1700 65),Z5218,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2403,Z6815,Z2403,Z2403⟩⟩,⟨⟨(R u65 Z421 65),Z3637,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1017 u92 92),Z4781,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1894,Z5371,Z1894,Z1894⟩,⟨Z2556,Z7042,Z2556,Z2556⟩⟩,⟨⟨Z553,Z3861,Z553,Z553⟩,⟨Z1212,Z4937,Z1212,Z1212⟩,⟨Z2058,Z5503,Z2058,Z2058⟩,⟨(R (R Z2769 u118 118) u125 125),Z7211,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z3048 121),Z7440,(R u1 Z43 1)⟩,⟨(R u71 Z740 71),Z4276,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1485,Z5146,Z1485,Z1485⟩,⟨Z2248,Z5855,Z2248,Z2248⟩⟩,⟨⟨(R u7 Z315 7),Z3447,Z7711,(R u7 Z315 7)⟩,⟨Z914,Z4646,Z914,Z914⟩,⟨(R u100 Z1750 100),Z5275,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2432,Z6888,Z2432,Z2432⟩⟩,⟨⟨Z459,Z3696,Z459,Z459⟩,⟨Z1075,Z4809,Z1075,Z1075⟩,⟨Z1925,Z5391,Z1925,Z1925⟩,⟨(R u116 Z2642 116),Z7067,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z577,Z3976,Z577,Z577⟩,⟨(R u57 Z1248 57),Z5015,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),Z5585,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2830,Z7257,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3254,Z7482,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u32 Z777 32),Z4330,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1562 32),Z5164,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u100 Z2276 100),Z6716,(R u100 Z2276 100),(R u100 Z2276 100)⟩⟩,⟨⟨(R u71 Z332 71),Z3501,Z7787,(R u71 Z332 71)⟩,⟨Z948,Z4716,Z948,Z948⟩,⟨Z1791,Z5301,Z1791,Z1791⟩,⟨Z2452,Z6920,Z2452,Z2452⟩⟩,⟨⟨Z490,Z3739,Z490,Z490⟩,⟨(R u94 Z1116 94),Z4867,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5412,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7138,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z612,Z4036,Z612,Z612⟩,⟨Z1322,Z5059,Z1322,Z1322⟩,⟨(R (R Z2157 u46 46) u58 58),Z5759,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2862,Z7294,Z2862,Z2862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u116 Z2923 116),Z7342,(R u1 Z14 1)⟩,⟨Z657,Z4154,Z657,Z657⟩,⟨Z1393,Z5084,Z1393,Z1393⟩,⟨Z2208,Z5800,Z2208,Z2208⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3341,Z7613,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z840 65),Z4540,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5188,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R Z2321 u61 61),Z6770,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z3595,Z7834,(R u71 Z368 71)⟩,⟨(R u28 Z987 28),Z4760,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u100 Z1857 100),Z5332,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z2509 57),Z6985,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z538,Z3824,Z538,Z538⟩,⟨(R u71 Z1171 71),Z4905,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),Z5479,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u54 Z2722 54),Z7180,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z3020 57),Z7394,(R u65 Z31 65)⟩,⟨(R u7 Z710 7),Z4232,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 Z1414 28),Z5105,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2234,Z5838,Z2234,Z2234⟩⟩,⟨⟨Z293,Z3410,Z7678,Z293⟩,⟨Z894,Z4603,Z894,Z894⟩,⟨Z1706,Z5232,Z1706,Z1706⟩,⟨Z2413,Z6836,Z2413,Z2413⟩⟩,⟨⟨(R u65 Z428 65),Z3647,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1046,Z4788,Z1046,Z1046⟩,⟨Z1900,Z5376,Z1900,Z1900⟩,⟨(R u116 Z2589 116),Z7047,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u28 Z558 28),Z3868,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1224,Z4945,Z1224,Z1224⟩,⟨(R u100 Z2067 100),Z5508,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7222,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z3058 121),Z7456,(R u65 Z63 65)⟩,⟨(R u71 Z748 71),Z4286,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5151,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2255,Z5861,Z2255,Z2255⟩⟩,⟨⟨(R u71 Z319 71),Z3454,Z7719,(R u71 Z319 71)⟩,⟨Z921,Z4668,Z921,Z921⟩,⟨(R u100 Z1754 100),Z5280,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2437,Z6893,Z2437,Z2437⟩⟩,⟨⟨Z470,Z3712,Z470,Z470⟩,⟨Z1082,Z4816,Z1082,Z1082⟩,⟨(R u54 Z1934 54),Z5396,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u116 Z2646 116),Z7074,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z585,Z3986,Z585,Z585⟩,⟨(R u121 Z1271 121),Z5022,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),Z5736,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2839,Z7262,Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3258 u125 125) u128 128),Z7496,(R u71 (R u65 Z126 65) 71)⟩,⟨Z788,Z4348,Z788,Z788⟩,⟨Z1590,Z5169,Z1590,Z1590⟩,⟨Z2280,Z6735,Z2280,Z2280⟩⟩,⟨⟨(R u7 Z336 7),Z3508,Z7793,(R u7 Z336 7)⟩,⟨Z961,Z4732,Z961,Z961⟩,⟨(R u100 Z1796 100),Z5308,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2461,Z6925,Z2461,Z2461⟩⟩,⟨⟨Z499,Z3754,Z499,Z499⟩,⟨(R u7 Z1132 7),Z4874,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),Z5417,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2699 116),Z7145,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z625,Z4046,Z625,Z625⟩,⟨(R u28 Z1346 28),Z5065,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2164,Z5772,Z2164,Z2164⟩,⟨Z2866,Z7300,Z2866,Z2866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z2946 57),Z7363,(R u1 Z18 1)⟩,⟨(R (R Z676 u30 30) u46 46),Z4170,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5088,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2217,Z5809,Z2217,Z2217⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3355,Z7634,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z849 65),Z4556,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),Z5197,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2339,Z6782,Z2339,Z2339⟩⟩,⟨⟨Z387,Z3613,Z7843,Z387⟩,⟨(R u116 Z1000 116),Z4766,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5338,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u121 Z2538 121),Z7005,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z544,Z3835,Z544,Z544⟩,⟨Z1182,Z4914,Z1182,Z1182⟩,⟨Z2038,Z5490,Z2038,Z2038⟩,⟨Z2738,Z7185,Z2738,Z2738⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z3030 57),Z7412,Z35⟩,⟨(R u7 Z719 7),Z4246,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5111,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2238,Z5844,Z2238,Z2238⟩⟩,⟨⟨(R u7 Z302 7),Z3425,Z7698,(R u7 Z302 7)⟩,⟨Z904,Z4614,Z904,Z904⟩,⟨(R Z1738 u36 36),Z5264,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2423,Z6865,Z2423,Z2423⟩⟩,⟨⟨Z440,Z3663,Z440,Z440⟩,⟨Z1056,Z4793,Z1056,Z1056⟩,⟨Z1909,Z5382,Z1909,Z1909⟩,⟨(R (R Z2611 u118 118) u122 122),Z7053,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u28 Z563 28),Z3882,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1231,Z4950,Z1231,Z1231⟩,⟨Z2071,Z5556,Z2071,Z2071⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7237,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z3092 u52 52) u58 58) u64 64),Z7464,(R u65 Z68 65)⟩,⟨Z759,Z4295,Z759,Z759⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5155,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R Z2268 u36 36),Z5866,(R Z2268 u36 36),(R Z2268 u36 36)⟩⟩,⟨⟨(R u71 Z324 71),Z3470,Z7769,(R u71 Z324 71)⟩,⟨Z938,Z4686,Z938,Z938⟩,⟨Z1758,Z5289,Z1758,Z1758⟩,⟨Z2441,Z6897,Z2441,Z2441⟩⟩,⟨⟨Z480,Z3718,Z480,Z480⟩,⟨Z1103,Z4857,Z1103,Z1103⟩,⟨(R u54 Z1943 54),Z5401,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2651,Z7079,Z2651,Z2651⟩⟩,⟨⟨(R Z595 u92 92),Z4008,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u121 Z1279 121),Z5043,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),Z5742,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2851,Z7274,Z2851,Z2851⟩⟩⟩,⟨⟨⟨Z162,(R Z3263 u125 125),Z7513,Z162⟩,⟨Z799,Z4356,Z799,Z799⟩,⟨Z1595,Z5174,Z1595,Z1595⟩,⟨Z2284,Z6744,Z2284,Z2284⟩⟩,⟨⟨(R u7 Z340 7),Z3522,Z7809,(R u7 Z340 7)⟩,⟨Z968,Z4745,Z968,Z968⟩,⟨(R u100 Z1845 100),Z5316,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6937,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z514,Z3759,Z514,Z514⟩,⟨(R u7 Z1141 7),Z4883,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z5427,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2703 116),Z7155,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z635,Z4084,Z635,Z635⟩,⟨Z1378,Z5070,Z1378,Z1378⟩,⟨(R (R Z2183 u110 110) u122 122),Z5783,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z2873,Z7306,Z2873,Z2873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2956 121),Z7372,(R u65 Z22 65)⟩,⟨(R u94 Z681 94),Z4178,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u28 Z1404 28),Z5094,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2223,Z5816,Z2223,Z2223⟩⟩,⟨⟨Z247,Z3373,Z7653,Z247⟩,⟨(R u65 Z856 65),Z4582,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),Z5206,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6801,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u1 Z402 1),Z3620,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1008,Z4775,Z1008,Z1008⟩,⟨(R u100 Z1866 100),Z5366,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2547 121),Z7031,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z548,Z3854,Z548,Z548⟩,⟨(R u32 Z1200 32),Z4931,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2052 u36 36),Z5497,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2761,Z7195,Z2761,Z2761⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z3034 57),Z7430,(R u1 Z39 1)⟩,⟨(R u7 Z725 7),Z4258,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u94 Z1475 94),Z5138,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2242,Z5850,Z2242,Z2242⟩⟩,⟨⟨(R u7 Z308 7),Z3439,Z7705,(R u7 Z308 7)⟩,⟨Z910,Z4631,Z910,Z910⟩,⟨Z1743,Z5270,Z1743,Z1743⟩,⟨Z2427,Z6884,Z2427,Z2427⟩⟩,⟨⟨Z452,Z3675,Z452,Z452⟩,⟨Z1070,Z4798,Z1070,Z1070⟩,⟨Z1920,Z5387,Z1920,Z1920⟩,⟨Z2633,Z7060,Z2633,Z2633⟩⟩,⟨⟨Z568,Z3903,Z568,Z568⟩,⟨Z1235,Z4962,Z1235,Z1235⟩,⟨(R u100 Z2075 100),Z5574,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7243,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3232 u61 61) u64 64),Z7470,Z87⟩,⟨(R u32 Z772 32),Z4310,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 Z1555 32),Z5159,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2272,Z5871,Z2272,Z2272⟩⟩,⟨⟨(R u71 Z328 71),Z3491,Z7777,(R u71 Z328 71)⟩,⟨Z943,Z4702,Z943,Z943⟩,⟨(R Z1787 u36 36),Z5296,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2448,Z6909,Z2448,Z2448⟩⟩,⟨⟨Z486,Z3733,Z486,Z486⟩,⟨Z1108,Z4862,Z1108,Z1108⟩,⟨Z1963,Z5405,Z1963,Z1963⟩,⟨Z2657,Z7114,Z2657,Z2657⟩⟩,⟨⟨Z599,Z4020,Z599,Z599⟩,⟨(R u28 Z1290 28),Z5054,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2131,Z5751,Z2131,Z2131⟩,⟨Z2855,Z7286,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3321,Z7553,(R Z166 u36 36)⟩,⟨(R Z807 u96 96),Z4366,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R Z1601 u96 96),Z5178,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u100 Z2288 100),Z6756,(R u100 Z2288 100),(R u100 Z2288 100)⟩⟩,⟨⟨(R u7 Z344 7),Z3546,Z7818,(R u7 Z344 7)⟩,⟨(R u28 Z972 28),Z4750,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u100 Z1849 100),Z5320,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2487,Z6945,Z2487,Z2487⟩⟩,⟨⟨Z519,Z3764,Z519,Z519⟩,⟨(R u7 Z1148 7),Z4890,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),Z5460,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2707 116),Z7163,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨Z646,Z4116,Z646,Z646⟩,⟨Z1385,Z5074,Z1385,Z1385⟩,⟨(R (R Z2188 u110 110) u122 122),Z5788,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z2877,Z7316,Z2877,Z2877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u116 Z2910 116),Z7336,(R u1 Z7 1)⟩,⟨Z652,Z4136,Z652,Z652⟩,⟨(R Z1390 u92 92),Z5081,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2200,Z5796,Z2200,Z2200⟩⟩,⟨⟨(R u100 Z187 100),Z3327,Z7587,(R u100 Z187 100)⟩,⟨(R u1 Z814 1),Z4418,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5184,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6763,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),Z3589,Z7827,(R u71 Z365 71)⟩,⟨(R u28 Z981 28),Z4757,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5326,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6978,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z529,Z3821,Z529,Z529⟩,⟨(R u71 Z1165 71),Z4901,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),Z5471,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 (R u100 Z2712 100) 116),Z7173,(R u116 (R u100 Z2712 100) 116),(R u116 (R u100 Z2712 100) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R u121 Z2964 121) u122 122) u125 125),Z7384,(R u65 Z28 65)⟩,⟨(R Z700 u110 110),Z4186,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5099,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2230,Z5835,Z2230,Z2230⟩⟩,⟨⟨Z286,Z3386,Z7668,Z286⟩,⟨Z887,Z4595,Z887,Z887⟩,⟨(R u65 Z1701 65),Z5219,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2404,Z6825,Z2404,Z2404⟩⟩,⟨⟨(R u65 Z422 65),Z3642,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1023,Z4782,Z1023,Z1023⟩,⟨Z1897,Z5373,Z1897,Z1897⟩,⟨Z2560,Z7044,Z2560,Z2560⟩⟩,⟨⟨(R u28 Z554 28),Z3863,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1215,Z4938,Z1215,Z1215⟩,⟨Z2059,Z5504,Z2059,Z2059⟩,⟨(R (R Z2770 u118 118) u125 125),Z7218,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z3055 121),Z7441,(R u1 Z44 1)⟩,⟨(R u71 Z742 71),Z4278,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1487,Z5147,Z1487,Z1487⟩,⟨Z2249,Z5857,Z2249,Z2249⟩⟩,⟨⟨(R u7 Z316 7),Z3449,Z7714,(R u7 Z316 7)⟩,⟨Z915,Z4655,Z915,Z915⟩,⟨(R u100 Z1751 100),Z5277,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2433,Z6889,Z2433,Z2433⟩⟩,⟨⟨Z460,Z3707,Z460,Z460⟩,⟨Z1076,Z4810,Z1076,Z1076⟩,⟨Z1928,Z5392,Z1928,Z1928⟩,⟨(R u116 Z2643 116),Z7069,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z579,Z3978,Z579,Z579⟩,⟨(R u57 Z1253 57),Z5017,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2089 57),Z5586,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2834,Z7258,Z2834,Z2834⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3255,Z7483,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u32 Z778 32),Z4334,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1563 32),Z5165,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u100 Z2277 100),Z6731,(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨(R u71 Z333 71),Z3503,Z7788,(R u71 Z333 71)⟩,⟨Z952,Z4722,Z952,Z952⟩,⟨(R u100 Z1792 100),Z5303,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2453,Z6921,Z2453,Z2453⟩⟩,⟨⟨Z491,Z3741,Z491,Z491⟩,⟨(R u94 Z1119 94),Z4869,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5413,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u116 Z2696 116),Z7140,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z615,Z4040,Z615,Z615⟩,⟨(R u94 Z1331 94),Z5062,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5766,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2863,Z7296,Z2863,Z2863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2928 u118 118) u128 128),Z7346,(R u1 Z15 1)⟩,⟨Z663,Z4162,Z663,Z663⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5085,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2210,Z5804,Z2210,Z2210⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3351,Z7615,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z843 65),Z4546,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5190,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2332,Z6775,Z2332,Z2332⟩⟩,⟨⟨(R u71 Z369 71),Z3596,Z7836,(R u71 Z369 71)⟩,⟨(R Z993 u52 52),Z4761,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5333,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u57 Z2512 57),Z6988,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z540,Z3825,Z540,Z540⟩,⟨(R u71 Z1172 71),Z4906,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),Z5484,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u54 Z2723 54),Z7181,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z3021 57),Z7398,(R u65 Z32 65)⟩,⟨(R u7 Z713 7),Z4235,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1447,Z5106,Z1447,Z1447⟩,⟨Z2235,Z5839,Z2235,Z2235⟩⟩,⟨⟨Z294,Z3413,Z7682,Z294⟩,⟨Z897,Z4610,Z897,Z897⟩,⟨Z1712,Z5233,Z1712,Z1712⟩,⟨Z2415,Z6838,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z430 65),Z3649,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1049,Z4789,Z1049,Z1049⟩,⟨Z1902,Z5379,Z1902,Z1902⟩,⟨(R u116 Z2590 116),Z7048,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u28 Z560 28),Z3875,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1227,Z4946,Z1227,Z1227⟩,⟨(R u100 Z2068 100),Z5540,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7224,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z3059 121),Z7457,(R u65 Z64 65)⟩,⟨(R u71 Z749 71),Z4288,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5152,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2258,Z5862,Z2258,Z2258⟩⟩,⟨⟨(R u71 Z320 71),Z3455,Z7723,(R u71 Z320 71)⟩,⟨Z924,Z4670,Z924,Z924⟩,⟨Z1755,Z5282,Z1755,Z1755⟩,⟨Z2438,Z6894,Z2438,Z2438⟩⟩,⟨⟨Z476,Z3713,Z476,Z476⟩,⟨(R u54 Z1083 54),Z4822,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u54 Z1936 54),Z5397,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u116 Z2647 116),Z7075,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z590,Z3988,Z590,Z590⟩,⟨(R u121 Z1274 121),Z5036,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),Z5739,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2848,Z7264,Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3259 u125 125) u128 128),Z7497,(R u71 (R u65 Z127 65) 71)⟩,⟨Z791,Z4350,Z791,Z791⟩,⟨Z1591,Z5170,Z1591,Z1591⟩,⟨Z2281,Z6739,Z2281,Z2281⟩⟩,⟨⟨(R u7 Z337 7),Z3517,Z7795,(R u7 Z337 7)⟩,⟨Z964,Z4733,Z964,Z964⟩,⟨(R u100 Z1797 100),Z5310,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2463,Z6928,Z2463,Z2463⟩⟩,⟨⟨Z500,Z3756,Z500,Z500⟩,⟨(R u7 Z1135 7),Z4879,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),Z5421,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7148,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨Z629,Z4058,Z629,Z629⟩,⟨(R u28 Z1347 28),Z5066,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2166,Z5775,Z2166,Z2166⟩,⟨Z2868,Z7302,Z2868,Z2868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z2947 57),Z7364,(R u65 Z19 65)⟩,⟨(R (R Z677 u30 30) u46 46),Z4171,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5091,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2219,Z5810,Z2219,Z2219⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3357,Z7636,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z851 65),Z4562,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),Z5202,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6788,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z3615,Z7845,(R u1 Z389 1)⟩,⟨Z1002,Z4767,Z1002,Z1002⟩,⟨(R u100 Z1862 100),Z5339,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2541 121),Z7017,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z545,Z3837,Z545,Z545⟩,⟨(R u32 Z1193 32),Z4915,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2044,Z5492,Z2044,Z2044⟩,⟨(R Z2745 u61 61),Z7191,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z3031 57),Z7418,(R u1 Z36 1)⟩,⟨(R u7 Z720 7),Z4248,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5112,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2239,Z5845,Z2239,Z2239⟩⟩,⟨⟨(R u7 Z304 7),Z3427,Z7700,(R u7 Z304 7)⟩,⟨Z906,Z4616,Z906,Z906⟩,⟨(R u100 Z1739 100),Z5265,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2424,Z6866,Z2424,Z2424⟩⟩,⟨⟨Z441,Z3665,Z441,Z441⟩,⟨Z1058,Z4795,Z1058,Z1058⟩,⟨Z1911,Z5383,Z1911,Z1911⟩,⟨Z2613,Z7055,Z2613,Z2613⟩⟩,⟨⟨Z564,Z3883,Z564,Z564⟩,⟨(R Z1232 u96 96),Z4951,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2072,Z5564,Z2072,Z2072⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7239,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3120 u92 92) u122 122) u128 128),Z7465,(R u65 Z69 65)⟩,⟨(R u32 Z761 32),Z4305,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5156,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2269,Z5868,Z2269,Z2269⟩⟩,⟨⟨(R u71 Z325 71),Z3471,Z7772,(R u71 Z325 71)⟩,⟨Z940,Z4688,Z940,Z940⟩,⟨Z1763,Z5290,Z1763,Z1763⟩,⟨Z2443,Z6898,Z2443,Z2443⟩⟩,⟨⟨Z481,Z3719,Z481,Z481⟩,⟨(R u94 Z1104 94),Z4859,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z1946 u46 46),Z5402,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2652,Z7081,Z2652,Z2652⟩⟩,⟨⟨(R Z596 u92 92),Z4010,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u121 Z1280 121),Z5044,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),Z5747,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2852,Z7279,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3317,Z7518,(R Z163 u36 36)⟩,⟨Z802,Z4358,Z802,Z802⟩,⟨Z1597,Z5175,Z1597,Z1597⟩,⟨(R u100 Z2285 100),Z6749,(R u100 Z2285 100),(R u100 Z2285 100)⟩⟩,⟨⟨(R u7 Z341 7),Z3524,Z7811,(R u7 Z341 7)⟩,⟨Z969,Z4747,Z969,Z969⟩,⟨(R u100 Z1846 100),Z5317,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6938,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z515,Z3760,Z515,Z515⟩,⟨(R u7 Z1143 7),Z4885,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z5428,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z7157,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨Z638,Z4086,Z638,Z638⟩,⟨Z1379,Z5071,Z1379,Z1379⟩,⟨(R (R Z2185 u110 110) u122 122),Z5784,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z2874,Z7308,Z2874,Z2874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2957 121),Z7378,(R u65 Z23 65)⟩,⟨Z683,Z4179,Z683,Z683⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5095,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2224,Z5821,Z2224,Z2224⟩⟩,⟨⟨Z267,Z3375,Z7656,Z267⟩,⟨Z859,Z4584,Z859,Z859⟩,⟨(R u65 Z1694 65),Z5211,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2347 u125 125),Z6802,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z410,Z3632,Z410,Z410⟩,⟨(R u116 Z1009 116),Z4777,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1871,Z5367,Z1871,Z1871⟩,⟨(R u121 Z2548 121),Z7033,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u28 Z549 28),Z3858,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u32 Z1202 32),Z4933,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2053 u36 36),Z5498,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2764,Z7197,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u121 Z3045 121),Z7436,(R u1 Z40 1)⟩,⟨(R u71 Z733 71),Z4260,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u94 Z1476 94),Z5139,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2243,Z5851,Z2243,Z2243⟩⟩,⟨⟨(R u7 Z309 7),Z3443,Z7707,(R u7 Z309 7)⟩,⟨Z911,Z4636,Z911,Z911⟩,⟨Z1744,Z5271,Z1744,Z1744⟩,⟨Z2428,Z6885,Z2428,Z2428⟩⟩,⟨⟨Z453,Z3689,Z453,Z453⟩,⟨Z1072,Z4799,Z1072,Z1072⟩,⟨Z1921,Z5388,Z1921,Z1921⟩,⟨(R Z2634 u52 52),Z7061,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z573,Z3955,Z573,Z573⟩,⟨(R u57 Z1239 57),Z4964,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2076,Z5575,Z2076,Z2076⟩,⟨Z2825,Z7244,Z2825,Z2825⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3233 u61 61) u64 64),Z7473,Z88⟩,⟨Z773,Z4311,Z773,Z773⟩,⟨(R u32 Z1556 32),Z5160,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u100 Z2273 100),Z5872,(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨(R u71 Z329 71),Z3495,Z7781,(R u71 Z329 71)⟩,⟨Z944,Z4703,Z944,Z944⟩,⟨(R Z1788 u36 36),Z5298,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2449,Z6913,Z2449,Z2449⟩⟩,⟨⟨Z487,Z3735,Z487,Z487⟩,⟨(R u94 Z1110 94),Z4864,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5406,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2658,Z7119,Z2658,Z2658⟩⟩,⟨⟨Z602,Z4022,Z602,Z602⟩,⟨(R u28 Z1302 28),Z5055,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2136,Z5754,Z2136,Z2136⟩,⟨Z2856,Z7287,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3322,Z7561,(R u100 Z182 100)⟩,⟨(R Z808 u96 96),Z4403,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1602 u96 96),Z5179,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2291,Z6757,Z2291,Z2291⟩⟩,⟨⟨(R u71 Z361 71),Z3547,Z7822,(R u71 Z361 71)⟩,⟨Z973,Z4751,Z973,Z973⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5321,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2489,Z6950,Z2489,Z2489⟩⟩,⟨⟨Z522,Z3787,Z522,Z522⟩,⟨(R u7 Z1149 7),Z4891,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),Z5461,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 (R u100 Z2708 100) 116),Z7164,(R u116 (R u100 Z2708 100) 116),(R u116 (R u100 Z2708 100) 116)⟩⟩,⟨⟨Z647,Z4124,Z647,Z647⟩,⟨Z1386,Z5077,Z1386,Z1386⟩,⟨Z2189,Z5790,Z2189,Z2189⟩,⟨Z2878,Z7323,Z2878,Z2878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40661 ok40661)
