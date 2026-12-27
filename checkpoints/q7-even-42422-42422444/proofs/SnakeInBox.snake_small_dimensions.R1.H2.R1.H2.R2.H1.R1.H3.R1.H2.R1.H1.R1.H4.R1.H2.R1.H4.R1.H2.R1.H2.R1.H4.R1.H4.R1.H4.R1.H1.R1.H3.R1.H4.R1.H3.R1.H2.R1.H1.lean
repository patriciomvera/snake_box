import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s25694 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85769960472604) (lf 90117) (lf 90117)) (node (lf 57727649128485) (lf 1080976068271849548) (lf 57727649128485) (lf 57727649128485)) (node (lf 16174948559) (lf 8560181054193896308774) (lf 16174948559) (lf 16174948559)) (lf 3375413)) (node (node (lf 80999653353768227677749252) (lf 1008918473160097832) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 1080983765390327898) (lf 7449600047) (lf 7449600047)) (lf 14832738461) (lf 3424613)) (node (node (lf 14295474325) (lf 8855419034664868462636) (lf 14295474325) (lf 14295474325)) (node (lf 1548445) (lf 8559955859918876213260) (lf 1548445) (lf 1548445)) (lf 1630361895557480490) (lf 981879282806915083)) (node (node (lf 990895282651824268) (lf 1008918473160097846) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1044953874766020804) (lf 8560027925209495666714) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 3285391) (lf 125351037157387))) (node (node (node (lf 1204359) (lf 85769960734748) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 116555078352980) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933972369477) (lf 7674728341350577111096) (lf 48933972369477) (lf 48933972369477)) (lf 3277119)) (node (node (lf 647199) (lf 123152148201512) (lf 647199) (lf 647199)) (node (lf 16174686353) (lf 1080992560946430054) (lf 16174686353) (lf 16174686353)) (lf 123709823844560) (lf 3285391)) (node (node (lf 14563860617) (lf 1026919677798301748) (lf 14563860617) (lf 14563860617)) (node (lf 5033746499) (lf 6789149493632830849036) (lf 5033746499) (lf 5033746499)) (lf 15906480301) (lf 1008905279020367883)) (node (node (lf 2617548835) (lf 1053962166686400566) (lf 2617548835) (lf 2617548835)) (node (lf 1053962173263995074) (lf 1044926379994693664) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3244303) (lf 1053965467167572064))) (node (node (node (lf 4630814725) (lf 1053928082765594652) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 1080980466318491732) (lf 26941055082509) (lf 26941055082509)) (lf 1540279456911474758) (lf 3195211)) (node (node (lf 5435957261) (lf 810742496698466348) (lf 5435957261) (lf 5435957261)) (node (lf 103915996881045) (lf 6789140484234552836104) (lf 103915996881045) (lf 103915996881045)) (lf 129757943210180) (lf 3539321)) (node (node (lf 85232590831888008332066826) (lf 954862082821095476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295867589) (lf 8560262104693537964044) (lf 14295867589) (lf 14295867589)) (lf 62129856716849) (lf 128649974431751)) (node (node (lf 125905692565667) (lf 918836586618650682) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 6789194542823244169252) (lf 112713566560397) (lf 112713566560397)) (lf 3375389) (lf 8053899275))) (node (node (node (lf 1368199) (lf 98962892029992) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 125352379449430) (lf 130303739076749) (lf 130303739076749)) (lf 190221619118106) (lf 3490133)) (node (node (lf 1812127763) (lf 8855355984270085161004) (lf 1812127763) (lf 1812127763)) (node (lf 1515701) (lf 8560181037701221892104) (lf 1515701) (lf 1515701)) (lf 66527500755045) (lf 3624206347)) (node (node (lf 18143888236557) (lf 1008905279423381556) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564335815) (lf 6125057705276382412822) (lf 14564335815) (lf 14564335815)) (lf 8121032793) (lf 1026932871938015243)) (node (node (lf 95668720124038) (lf 8855446063959214129210) (lf 95668720124038) (lf 95668720124038)) (node (lf 7449731147) (lf 8560081975002093977638) (lf 7449731147) (lf 7449731147)) (lf 3309863) (lf 8633850931400998748188)))) (node (node (node (node (lf 155655) (lf 918820093944234012) (lf 155655) (lf 155655)) (node (lf 31339370061833) (lf 1008918473562914892) (lf 31339370061833) (lf 31339370061833)) (node (lf 132506252353741) (lf 8560262118987189125158) (lf 132506252353741) (lf 132506252353741)) (lf 3506485)) (node (node (lf 112710479093893) (lf 1026937269984591912) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 1026943868396666976) (lf 1450033) (lf 1450033)) (lf 1843359) (lf 3359079)) (node (node (lf 117110136348821) (lf 8634085127377715462188) (lf 117110136348821) (lf 117110136348821)) (node (lf 1432179320012783646) (lf 6272586616372495335436) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 129758144315562) (lf 94564845453323)) (node (node (lf 4228128799) (lf 1008922871206674486) (lf 4228128799) (lf 4228128799)) (node (lf 1044953874766020744) (lf 7305658335394219212826) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 3211529) (lf 8053768203))) (node (node (node (lf 1597587) (lf 8412724189696705167388) (lf 1597587) (lf 1597587)) (node (lf 102816082649251) (lf 8265123246295321624660) (lf 102816082649251) (lf 102816082649251)) (node (lf 1531272257522515988) (lf 1044953867785797694) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178821)) (node (node (lf 1433745) (lf 125351171489832) (lf 1433745) (lf 1433745)) (node (lf 3557187619) (lf 5460866824533992112136) (lf 3557187619) (lf 3557187619)) (lf 6913024067) (lf 3359091)) (node (node (lf 14564139157) (lf 98964100005940) (lf 14564139157) (lf 14564139157)) (node (lf 1613893) (lf 8560036924712169029644) (lf 1613893) (lf 1613893)) (lf 62129856897103) (lf 1053941277911760948)) (node (node (lf 11476967587) (lf 123152148201526) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 6494001601647080685604) (lf 44535388921869) (lf 44535388921869)) (lf 3195157) (lf 123153356161031))) (node (node (node (lf 10000375941) (lf 954857684640038952) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510409228) (lf 1080980466855444564) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 66526426882133) (lf 3490125)) (node (node (lf 3288604689) (lf 810742497772208172) (lf 3288604689) (lf 3288604689)) (node (lf 31339772796951) (lf 6789149491433807593480) (lf 31339772796951) (lf 31339772796951)) (lf 1062977070777794724) (lf 3383707)) (node (node (lf 120407194837147) (lf 8855392017465150701620) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377247941) (lf 6125012668180596998164) (lf 125908377247941) (lf 125908377247941)) (lf 132507057856689) (lf 9060679734)) (node (node (lf 810742502000967812) (lf 8855392020763685584954) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121510062301325) (lf 8560081973902582349860) (lf 121510062301325) (lf 121510062301325)) (lf 3490077) (lf 128650914381835))) (node (node (node (lf 1188959098322862084) (lf 116553870131240) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8707709976289488486540) (lf 128650914381910) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14832853147) (lf 3227993)) (node (node (lf 84672462880915) (lf 8265096202707324796972) (lf 84672462880915) (lf 84672462880915)) (node (lf 1414164371814629402) (lf 666609712812425228) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 66527500754985) (lf 123151745089547)) (node (node (lf 1279038238836817932) (lf 1026919677932896308) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14564253833) (lf 6789149499130388987926) (lf 14564253833) (lf 14564253833)) (lf 1941725) (lf 112159246712908)) (node (node (lf 26940786663461) (lf 1026922977675739194) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712335) (lf 7453313359374526644262) (lf 1712335) (lf 1712335)) (lf 3457321) (lf 7822230220953321111580)))) (node (node (node (node (lf 286739) (lf 8412670146501176623132) (lf 286739) (lf 286739)) (node (lf 89464347826477860678582308) (lf 8855464088253328293964) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15101206673) (lf 7969786166841337839658) (lf 15101206673) (lf 15101206673)) (lf 3424567)) (node (node (lf 918828891648401540) (lf 123151745466408) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11215841098488869093392) (lf 8855491120846208843872) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1843297) (lf 3359083)) (node (node (lf 10256632915856606773254) (lf 1026915281094344748) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12617973936) (lf 76969974956044) (lf 12617973936) (lf 12617973936)) (lf 15906726117) (lf 94566053412875)) (node (node (lf 10671579287) (lf 116556286296118) (lf 10671579287) (lf 10671579287)) (node (lf 99739700883462732043010058) (lf 747682207921127450) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3326217) (lf 1080983766396960858))) (node (node (node (lf 872488965) (lf 1008892086491807772) (lf 872488965) (lf 872488965)) (node (lf 1053937981860438178) (lf 8412724220483030745172) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 121510330671253) (lf 8560262138778398425162) (lf 121510330671253) (lf 121510330671253)) (lf 3342661)) (node (node (lf 1695879) (lf 8053899304) (lf 1695879) (lf 1695879)) (node (lf 1482805) (lf 6493884492663606050824) (lf 1482805) (lf 1482805)) (lf 57731139018789) (lf 3506547)) (node (node (lf 118759605059732) (lf 837768494790950964) (lf 118759605059732) (lf 118759605059732)) (node (lf 55531042021381) (lf 7453277316283856453644) (lf 55531042021381) (lf 55531042021381)) (lf 110620845065368920025317422) (lf 98964099989511)) (node (node (lf 55528894275619) (lf 1080989262411497526) (lf 55528894275619) (lf 55528894275619)) (node (lf 1495239061920104460) (lf 7453232293481722200100) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3162391) (lf 1053967664244621323))) (node (node (node (lf 13221666949) (lf 94564845453352) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059301) (lf 119854821228630) (lf 103915460059301) (lf 103915460059301)) (lf 1549304248956297302) (lf 3244369)) (node (node (lf 11879456909) (lf 1080958476085542956) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 8560036922513145774088) (lf 34638307581975) (lf 34638307581975)) (lf 57731273252903) (lf 1026906483658555403)) (node (node (lf 120409073901723) (lf 1080962874132316212) (lf 120409073901723) (lf 120409073901723)) (node (lf 12027736546106338197510) (lf 81368021467156) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 132506990739632) (lf 1008908577555300359)) (node (node (lf 8412526040113556504708) (lf 1080966172667199546) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854109071898132676) (lf 7305676356389798494246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3244321) (lf 85765531172892))) (node (node (node (lf 1122437) (lf 6845546536) (lf 1122437) (lf 1122437)) (node (lf 3288719399) (lf 8634085152666482901082) (lf 3288719399) (lf 3288719399)) (lf 14832853205) (lf 3440987)) (node (node (lf 10182836931262867980292) (lf 8855392013067104190508) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103366643761306) (lf 6493920523659648335884) (lf 103366643761306) (lf 103366643761306)) (lf 66528037642281) (lf 6845431819)) (node (node (lf 121506572230805) (lf 98964100399156) (lf 121506572230805) (lf 121506572230805)) (node (lf 14027366537) (lf 7453250300183650320406) (lf 14027366537) (lf 14027366537)) (lf 991345) (lf 1008922871206674443)) (node (node (lf 31339370061863) (lf 1080966173204283450) (lf 31339370061863) (lf 31339370061863)) (node (lf 1712209) (lf 828753598283710502) (lf 1712209) (lf 1712209)) (lf 3391789) (lf 8855247889082935050268)))) (node (node (node (node (lf 1106053) (lf 981870486714236956) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 1053954471044661324) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 8560118009296671146032) (lf 6107603027) (lf 6107603027)) (lf 3473723)) (node (node (lf 253969) (lf 1008926169741606952) (lf 253969) (lf 253969)) (node (lf 11879702701) (lf 125352379465828) (lf 11879702701) (lf 11879702701)) (lf 6510223393) (lf 3506539)) (node (node (lf 10134659209) (lf 1053936878858616876) (lf 10134659209) (lf 10134659209)) (node (lf 12617973936) (lf 7674584201973245181964) (lf 12617973936) (lf 12617973936)) (lf 16175177933) (lf 954862082686615563)) (node (node (lf 10625756950164884652048) (lf 131948912230454) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129206509461699) (lf 765703198936973344) (lf 129206509461699) (lf 129206509461699)) (lf 3260685) (lf 1026943869403299936))) (node (node (node (lf 1409392645) (lf 1053928081826037788) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 1008922872817385556) (lf 1417261) (lf 1417261)) (lf 990910679573102740) (lf 3260743)) (node (node (lf 1187857) (lf 810742494550982700) (lf 1187857) (lf 1187857)) (node (lf 1387137825643986964) (lf 693629111553441800) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1603338648727093284) (lf 3408249)) (node (node (lf 1269787) (lf 8412634130898297126964) (lf 1269787) (lf 1269787)) (node (lf 11953940565911115702276) (lf 7453313345080875483148) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 62129856913489) (lf 123154362794038)) (node (node (lf 29139809902597) (lf 1080992560946430006) (lf 29139809902597) (lf 29139809902597)) (node (lf 121510062301387) (lf 747687705479266340) (lf 121510062301387) (lf 121510062301387)) (lf 3293463) (lf 125352379449355))) (node (node (node (lf 319495) (lf 98961818288168) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 1080987063388209238) (lf 97318390243469) (lf 97318390243469)) (lf 1843417) (lf 3375445)) (node (node (lf 14027202705) (lf 8855274919476792344620) (lf 14027202705) (lf 14027202705)) (node (lf 31339772813353) (lf 7453277314084833198088) (lf 31339772813353) (lf 31339772813353)) (lf 13208337187768711561254) (lf 85769960259595)) (node (node (lf 981886983818403986) (lf 981883681659109428) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14027382981) (lf 8560036929110215540756) (lf 14027382981) (lf 14027382981)) (lf 811091) (lf 1080966172666970123)) (node (node (lf 88859811084653856798556166) (lf 981886981401952314) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 7231916401692590342182) (lf 5436465227) (lf 5436465227)) (lf 3162407) (lf 1080949679992406044))) (node (node (node (lf 352267) (lf 1008908577555300392) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 1026940569861783642) (lf 4228243499) (lf 4228243499)) (lf 15101305037) (lf 3318163)) (node (node (lf 14295408787) (lf 1053936877918928940) (lf 14295408787) (lf 14295408787)) (node (lf 12685107373) (lf 7305577262904345001996) (lf 12685107373) (lf 12685107373)) (lf 61030076604459) (lf 8053391371)) (node (node (lf 846763051944411276) (lf 981886979388424246) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15638143185) (lf 84666556350490) (lf 15638143185) (lf 15638143185)) (lf 3187075) (lf 1080980466318344203)) (node (node (lf 57728185999399) (lf 8855392030659290234956) (lf 57728185999399) (lf 57728185999399)) (node (lf 12396716473473078771728) (lf 91266847588390) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3522861) (lf 1008892084880850972))))) (node (node (node (node (node (lf 155653) (lf 8412553052910864777244) (lf 155653) (lf 155653)) (node (lf 31338833158153) (lf 112158239801420) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101206733) (lf 8560199068592405823526) (lf 15101206733) (lf 15101206733)) (lf 3391797)) (node (node (lf 81000833945388945089052676) (lf 112158239719464) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 1026943867188707424) (lf 11879702699) (lf 11879702699)) (lf 8265136760400524181660) (lf 3457381)) (node (node (lf 14295408773) (lf 981879284820557868) (lf 14295408773) (lf 14295408773)) (node (lf 12685058221) (lf 666609718046916620) (lf 12685058221) (lf 12685058221)) (lf 130307900137643) (lf 1008900883591462956)) (node (node (lf 1302559) (lf 1080976068271767606) (lf 1302559) (lf 1302559)) (node (lf 972891882010476680) (lf 6272640667264605274138) (lf 972891882010476680) (lf 972891882010476680)) (lf 3318163) (lf 6845808651))) (node (node (node (lf 1335431) (lf 8412697168098940895260) (lf 1335431) (lf 1335431)) (node (lf 102815948431523) (lf 1053958868151484500) (lf 102815948431523) (lf 102815948431523)) (node (lf 46734814781461) (lf 891813888671662136) (lf 46734814781461) (lf 46734814781461)) (lf 3309887)) (node (node (lf 81605370723245044590002182) (lf 1053965465221333032) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080961229026328720) (lf 128650914381926) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6913040483) (lf 3309935)) (node (node (lf 14564139159) (lf 98962892046388) (lf 14564139159) (lf 14564139159)) (node (lf 13356277955) (lf 7305658327697637818380) (lf 13356277955) (lf 13356277955)) (lf 8855504637150434525356) (lf 1026919680147488820)) (node (node (lf 2885984291) (lf 1080983764853276726) (lf 2885984291) (lf 2885984291)) (node (lf 1053962173398212802) (lf 91266847391776) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 3260687) (lf 1053965465221333003))) (node (node (node (lf 9463472261) (lf 1080949680529866780) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510458404) (lf 116556286443604) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1540279456911474710) (lf 3342667)) (node (node (lf 2214731785) (lf 8043591158634331406380) (lf 2214731785) (lf 2214731785)) (node (lf 103366442524836) (lf 7453223270889304653832) (lf 103366442524836) (lf 103366442524836)) (lf 129757943210148) (lf 3187075)) (node (node (lf 85232590957989897410068490) (lf 8265096207105371308084) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15369609413) (lf 5682272796012252938260) (lf 15369609413) (lf 15369609413)) (lf 62129454063665) (lf 128649974431755)) (node (node (lf 125906229436579) (lf 954865381355978810) (lf 125906229436579) (lf 125906229436579)) (node (lf 121509793849485) (lf 7453277329477995986980) (lf 121509793849485) (lf 121509793849485)) (lf 3391773) (lf 1080992562489983082))) (node (node (node (lf 1630343) (lf 1080962874132037672) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 131948912361558) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1558295504352788506) (lf 3539285)) (node (node (lf 10134659219) (lf 918828890037256236) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 8560262102494514708488) (lf 1531963) (lf 1531963)) (lf 57731273498665) (lf 102258474024971)) (node (node (lf 15944730714125) (lf 8634085131775761973300) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638077639) (lf 6789140491931134230550) (lf 15638077639) (lf 15638077639)) (lf 8121032761) (lf 1053954470104891403)) (node (node (lf 11208507526) (lf 1008908579166224442) (lf 11208507526) (lf 11208507526)) (node (lf 7449731143) (lf 828753595062485030) (lf 7449731143) (lf 7449731143)) (lf 3326247) (lf 8855211860285916020764)))) (node (node (node (node (lf 155659) (lf 954848888681562140) (lf 155659) (lf 155659)) (node (lf 57728186064937) (lf 8855446073854818779212) (lf 57728186064937) (lf 57728186064937)) (node (lf 123709085556881) (lf 972868786359828518) (lf 123709085556881) (lf 123709085556881)) (lf 3522869)) (node (node (lf 112711552966797) (lf 116555078336552) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189365801) (lf 1053965465221382240) (lf 26941189365801) (lf 26941189365801)) (lf 1794255) (lf 3408231)) (node (node (lf 7822230220957683957892) (lf 8855446056262632734764) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1432179319744348190) (lf 693631312589963276) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 129758144315562) (lf 1053936877918584843)) (node (node (lf 2080595991) (lf 1026937269984591926) (lf 2080595991) (lf 2080595991)) (node (lf 1044953874766004360) (lf 7453232287984164061210) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 3227913) (lf 1008926172358901850))) (node (node (node (lf 1597603) (lf 1008892085283848220) (lf 1597603) (lf 1597603)) (node (lf 129204361715875) (lf 8412697198885266473044) (lf 129204361715875) (lf 129204361715875)) (node (lf 1531270608053633044) (lf 8560199086184591867974) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195205)) (node (node (lf 1695889) (lf 1080989262411497512) (lf 1695889) (lf 1695889)) (node (lf 3557187603) (lf 5682227753418909384712) (lf 3557187603) (lf 3557187603)) (lf 6913024035) (lf 3391859)) (node (node (lf 14564139145) (lf 8264979113515059462196) (lf 14564139145) (lf 14564139145)) (node (lf 55531042021443) (lf 747674511339733004) (lf 55531042021443) (lf 55531042021443)) (lf 62129856897071) (lf 1053941275965161483)) (node (node (lf 11476983971) (lf 1053965465221333046) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 6789149506826970382372) (lf 42336231399437) (lf 42336231399437)) (lf 3227925) (lf 123154362990688))) (node (node (node (lf 11074117765) (lf 94563771711528) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 1008926169741606998) (lf 97318390292645) (lf 97318390292645)) (lf 66526963769431) (lf 3539277)) (node (node (lf 5436088337) (lf 8855247897879028072492) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930791) (lf 7231871349203642138632) (lf 34638441930791) (lf 34638441930791)) (lf 57731273482311) (lf 9060532235)) (node (node (lf 102814874558611) (lf 954862085102796852) (lf 102814874558611) (lf 102814874558611)) (node (lf 8412670172895966150788) (lf 693635710636474388) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507057660081) (lf 8053506059)) (node (node (lf 1026919682631049378) (lf 954865383637680186) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 130306155323533) (lf 828752495550857252) (lf 130306155323533) (lf 130306155323533)) (lf 3522845) (lf 131950456012912))) (node (node (node (lf 9740061023700435124228) (lf 5771804712) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8707709974640019669132) (lf 131949449314390) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14698504347) (lf 3277145)) (node (node (lf 1220629) (lf 8412670155297269645356) (lf 1220629) (lf 1220629)) (node (lf 1414162721943142426) (lf 6051198665889813790732) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 66528037642341) (lf 125353386082344)) (node (node (lf 1279039888305586188) (lf 8855464075059188760628) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15637995657) (lf 7305658333195195957270) (lf 15637995657) (lf 15637995657)) (lf 1941693) (lf 112158239719435)) (node (node (lf 31338833174565) (lf 1080966172667330618) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893198023) (lf 7674674288259443916838) (lf 13893198023) (lf 13893198023)) (lf 3522857) (lf 810733700605444124)))) (node (node (node (node (lf 548883) (lf 954848889755303964) (lf 548883) (lf 548883)) (node (lf 89464347826474012186542088) (lf 1026932873280389196) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 16174948497) (lf 909820588183765034) (lf 16174948497) (lf 16174948497)) (lf 3359035)) (node (node (lf 918828892453732493) (lf 125351037157416) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 91882494582086001678942224) (lf 1053965466160939104) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6510288977) (lf 3391851)) (node (node (lf 10256777031044682629126) (lf 1080958476085936172) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1540280) (lf 972854491231813644) (lf 1540280) (lf 1540280)) (lf 15906726093) (lf 98959670804491)) (node (node (lf 1302683) (lf 123151745466422) (lf 1302683) (lf 1302683)) (node (lf 99740291179273090748661770) (lf 6494019610548032061466) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3178765) (lf 1080983764853276683))) (node (node (node (lf 1409359877) (lf 1026906483793362972) (lf 1409359877) (lf 1409359877)) (node (lf 1053944579064430763) (lf 1008922871609426004) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120960776315076) (lf 1044946171607187530) (lf 120960776315076) (lf 120960776315076)) (lf 3162439)) (node (node (lf 1433759) (lf 1080992560946429992) (lf 1433759) (lf 1433759)) (node (lf 1387139475112869924) (lf 8559919828922833928200) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1603338648727339076) (lf 3539315)) (node (node (lf 972878684649324680) (lf 7822338320538517733428) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11953868503918561476612) (lf 7969786150348663422988) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 13503521126143666798638) (lf 98965107179572)) (node (node (lf 29140078370853) (lf 125352379449398) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495237412451287052) (lf 7674593222366639472676) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3211543) (lf 1080989262411497483))) (node (node (node (lf 13221798021) (lf 1053936877918584872) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 1026943867054456918) (lf 95119232770189) (lf 95119232770189)) (lf 15101272277) (lf 3260753)) (node (node (lf 14026940557) (lf 94566053494828) (lf 14026940557) (lf 14026940557)) (node (lf 11437260579666835947558) (lf 7453250292487068925960) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 61029808365639) (lf 1080949681536499740)) (node (node (lf 837756402579759250) (lf 98964100268084) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12027736550504854511622) (lf 8560027921910960783380) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 132506990543024) (lf 1008908577555300363)) (node (node (lf 1026919682631049348) (lf 102262635151418) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8707854107422429315212) (lf 7453250308979743342630) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3277089) (lf 1008892084880736284))) (node (node (node (lf 1187977) (lf 128649974431784) (lf 1187977) (lf 1187977)) (node (lf 4228259887) (lf 8855446081551400173658) (lf 4228259887) (lf 4228259887)) (lf 14832853197) (lf 3473755)) (node (node (lf 10182981046450943836164) (lf 954857687056285740) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103366643761306) (lf 6789068428839538032652) (lf 103366643761306) (lf 103366643761306)) (lf 16175145189) (lf 131948911853575)) (node (node (lf 103914386186381) (lf 8855491096656953032756) (lf 103914386186381) (lf 103914386186381)) (node (lf 15638143173) (lf 8560262110191096102934) (lf 15638143173) (lf 15638143173)) (lf 991329) (lf 1026937269984591883)) (node (node (lf 26940786663433) (lf 954875276960628812) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192781) (lf 891803990382592038) (lf 62128917192781) (lf 62128917192781)) (lf 3440941) (lf 810733702887145500)))) (node (node (node (node (lf 1204357) (lf 1008892084881113116) (lf 1204357) (lf 1204357)) (node (lf 32438747488291) (lf 1080976068808933452) (lf 32438747488291) (lf 32438747488291)) (node (lf 6107619411) (lf 8560181059691454447664) (lf 6107619411) (lf 6107619411)) (lf 3506491)) (node (node (lf 647185) (lf 1080983764853276712) (lf 647185) (lf 647185)) (node (lf 16174686383) (lf 8855491123045232099428) (lf 16174686383) (lf 16174686383)) (lf 15101305049) (lf 3539307)) (node (node (lf 12416376981) (lf 1080958476622889004) (lf 12416376981) (lf 12416376981)) (node (lf 1597507) (lf 7969732107153134878732) (lf 1597507) (lf 1597507)) (lf 16175177901) (lf 981883680853491723)) (node (node (lf 1297089471455674384) (lf 8053768246) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 981897982156300482) (lf 828753594659684384) (lf 981897982156300482) (lf 981897982156300482)) (lf 3326221) (lf 1026943867054456843))) (node (node (node (lf 2483134469) (lf 1080949679992913948) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 1026937270118940756) (lf 26941055131685) (lf 26941055131685)) (lf 48934106587159) (lf 3293511)) (node (node (lf 1140957193) (lf 6862999537914772619308) (lf 1140957193) (lf 1140957193)) (node (lf 1387139475112755220) (lf 6272586614173472079880) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 130307766132901) (lf 3424633)) (node (node (lf 32437673631771) (lf 918833286875807796) (lf 32437673631771) (lf 32437673631771)) (node (lf 14295802051) (lf 7674674273965792755724) (lf 14295802051) (lf 14295802051)) (lf 62129856913457) (lf 123151745204235)) (node (node (lf 55528894308389) (lf 128650914381878) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323595) (lf 7453250307880231714852) (lf 130306155323595) (lf 130306155323595)) (lf 3162395) (lf 128649974824971))) (node (node (node (lf 581639) (lf 981883680853491752) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 123153356161110) (lf 130304007577765) (lf 130304007577765)) (lf 1794139) (lf 3391829)) (node (node (lf 1204243) (lf 837764096744439852) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 8560081958509419560968) (lf 66524279136309) (lf 66524279136309)) (lf 13208364209366475784230) (lf 94560953106443)) (node (node (lf 981886983952621714) (lf 8855419039062914973748) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14564253893) (lf 747678909386244116) (lf 14564253893) (lf 14564253893)) (lf 811059) (lf 102263642062906)) (node (node (lf 88859811120685952419553286) (lf 8412724206189379584058) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 7305703377987562766374) (lf 5436465223) (lf 5436465223)) (lf 3211559) (lf 85769960357916))) (node (node (node (lf 614411) (lf 1026922976333217832) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 1080983764853375066) (lf 7449468971) (lf 7449468971)) (lf 15101304989) (lf 3514795)) (node (node (lf 99516339626131) (lf 1080958476085805100) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685107357) (lf 7453151215494289850380) (lf 12685107357) (lf 12685107357)) (lf 1630363545429098570) (lf 810742494416699403)) (node (node (lf 990878240020267148) (lf 1008908577555300406) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14564335753) (lf 6125057707475405668378) (lf 14564335753) (lf 14564335753)) (lf 3195139) (lf 116557293224020)) (node (node (lf 57727112241161) (lf 954875279242330188) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448525) (lf 7305793449980110340134) (lf 14027448525) (lf 14027448525)) (lf 3178801) (lf 1026906483658768412))))) (node (node (node (node (node (lf 286725) (lf 8855274910680699322396) (lf 286725) (lf 286725)) (node (lf 57728185999397) (lf 981896877006602316) (lf 57728185999397) (lf 57728185999397)) (node (lf 16174948557) (lf 909818391576526886) (lf 16174948557) (lf 16174948557)) (lf 3424565)) (node (node (lf 81000834017446539126980612) (lf 116554004594728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 8634103170363527299168) (lf 11879702695) (lf 11879702695)) (lf 1843419) (lf 3506533)) (node (node (lf 14295670933) (lf 8412724198492798189612) (lf 14295670933) (lf 14295670933)) (node (lf 12685058205) (lf 6051225687487578062860) (lf 12685058205) (lf 12685058205)) (lf 15839617226) (lf 1008900880973791243)) (node (node (lf 2214846491) (lf 112158239719478) (lf 2214846491) (lf 2214846491)) (node (lf 1044949476048404616) (lf 6789149501329412243482) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 3350935) (lf 131950455947350))) (node (node (node (lf 1597575) (lf 8855419025868775440412) (lf 1597575) (lf 1597575)) (node (lf 129204227498147) (lf 1080980466318360660) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933972254741) (lf 7674755362948341383224) (lf 48933972254741) (lf 48933972254741)) (lf 3350935)) (node (node (lf 1187975) (lf 1080987063388209192) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 131949449314406) (lf 3691421747) (lf 3691421747)) (lf 7181475939) (lf 3342703)) (node (node (lf 12416360585) (lf 1053941275965177908) (lf 12416360585) (lf 12416360585)) (node (lf 13624713411) (lf 7453232280287582666764) (lf 13624713411) (lf 13624713411)) (lf 62129856929895) (lf 1026919677798285323)) (node (node (lf 2886000675) (lf 119854821228598) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 909820588183601184) (lf 1679437) (lf 1679437)) (lf 3293455) (lf 1080987064931844192))) (node (node (node (lf 10000343173) (lf 94561624227880) (lf 10000343173) (lf 10000343173)) (node (lf 1351106279510458380) (lf 8855491114249139077204) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 1777753) (lf 3440973)) (node (node (lf 3288473609) (lf 8264952087519248678956) (lf 3288473609) (lf 3288473609)) (node (lf 103366442524820) (lf 8560027915313891016712) (lf 103366442524820) (lf 103366442524820)) (lf 127558718357668) (lf 3219847)) (node (node (lf 87421711769747) (lf 8412670159695316156468) (lf 87421711769747) (lf 87421711769747)) (node (lf 15369674949) (lf 675621310113693716) (lf 15369674949) (lf 15369674949)) (lf 7583965233) (lf 131950455947318)) (node (node (lf 125906229502117) (lf 8265096210403906191418) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886871693) (lf 7674638258362913259556) (lf 130305886871693) (lf 130305886871693)) (lf 3440925) (lf 1080992560946429963))) (node (node (node (lf 1122313) (lf 98964099989544) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 8053899350) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1558295504352788506) (lf 3359063)) (node (node (lf 10403094675) (lf 954857684774584364) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 5534689831825006821388) (lf 34638576050203) (lf 34638576050203)) (lf 66528037642343) (lf 112155286634507)) (node (node (lf 18143888187405) (lf 8855446060660679245876) (lf 18143888187405) (lf 18143888187405)) (node (lf 14027382921) (lf 738672806421889046) (lf 14027382921) (lf 14027382921)) (lf 8120901689) (lf 1080976069815566412)) (node (node (lf 11678310534) (lf 8634103149472806371386) (lf 11678310534) (lf 11678310534)) (node (lf 14027448523) (lf 7231952430489609371686) (lf 14027448523) (lf 14027448523)) (lf 3408169) (lf 774704905868115996)))) (node (node (node (node (lf 286731) (lf 8043735265026314502172) (lf 286731) (lf 286731)) (node (lf 57727649128457) (lf 1008918474770874444) (lf 57727649128457) (lf 57727649128457)) (node (lf 132505178579089) (lf 1044926380397887526) (lf 132505178579089) (lf 132505178579089)) (lf 3359031)) (node (node (lf 774704907479523460) (lf 1080980466318344232) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055115281) (lf 1080987063388258400) (lf 26941055115281) (lf 26941055115281)) (lf 1794207) (lf 3424615)) (node (node (lf 1237015) (lf 1008900882584829996) (lf 1237015) (lf 1237015)) (node (lf 11732412989545260630046) (lf 738667307118886924) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15772237994) (lf 1080958476085461003)) (node (node (lf 4228112411) (lf 1053958868151468086) (lf 4228112411) (lf 4228112411)) (node (lf 1663051) (lf 7969741122048971030554) (lf 1663051) (lf 1663051)) (lf 3260681) (lf 1026940568519524363))) (node (node (node (lf 873787397950718084) (lf 8634085118581622439964) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129205167055019) (lf 8855419056655101018196) (lf 129205167055019) (lf 129205167055019)) (node (lf 1531272257522401300) (lf 909835983762571334) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227973)) (node (node (lf 1302663) (lf 125352379449384) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 630578716770140168) (lf 3959873587) (lf 3959873587)) (lf 1876069) (lf 3424627)) (node (node (lf 101165137297544) (lf 8412553066105004310580) (lf 101165137297544) (lf 101165137297544)) (node (lf 55531042086981) (lf 7453250294686092181516) (lf 55531042086981) (lf 55531042086981)) (lf 61030076833871) (lf 1080962875676033076)) (node (node (lf 1351717) (lf 1080987063388209206) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 747687702258040868) (lf 44535388872717) (lf 44535388872717)) (lf 3277077) (lf 123153356161035))) (node (node (node (lf 13221601413) (lf 1008900880973791272) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 1026940568519524438) (lf 97318390292621) (lf 97318390292621)) (lf 66526963769429) (lf 3178833)) (node (node (lf 5436219409) (lf 810742498980167724) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930775) (lf 7305658325498614562824) (lf 34638441930775) (lf 34638441930775)) (lf 61029942616135) (lf 837755296490422283)) (node (node (lf 120409073885339) (lf 1008905279020646452) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630279) (lf 738671705165398036) (lf 1630279) (lf 1630279)) (lf 132506789224625) (lf 954865381221548043)) (node (node (lf 1026915284114751620) (lf 1008908577555529786) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793800333) (lf 8560118002699601379364) (lf 121509793800333) (lf 121509793800333)) (lf 3178785) (lf 131949449314315))) (node (node (node (lf 1188972292462395396) (lf 123151745204264) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8707709976289488437388) (lf 8412724223781565628506) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 120960977551514) (lf 3359067)) (node (node (lf 46732801122323) (lf 954857685848326188) (lf 46732801122323) (lf 46732801122323)) (node (lf 12617998506) (lf 6124985642184786214924) (lf 12617998506) (lf 12617998506)) (lf 62129454227497) (lf 125351036780555)) (node (node (lf 86322065875085) (lf 1026919679140855860) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564335813) (lf 8560036930209727168534) (lf 14564335813) (lf 14564335813)) (lf 1810621) (lf 116557292945492)) (node (node (lf 22542605918217) (lf 102262635282490) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695947) (lf 7969822193439333613606) (lf 1695947) (lf 1695947)) (lf 3195179) (lf 8264952078723155656732)))) (node (node (node (node (lf 548899) (lf 8855392004271011168284) (lf 548899) (lf 548899)) (node (lf 89464347826477860678582280) (lf 1080976068271980620) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8855446076609906966672) (lf 7969903260431649685546) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3391803)) (node (node (lf 918828892453707908) (lf 131948912230440) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11216124826914795126800) (lf 1080987063925211232) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 53332287299617) (lf 3441003)) (node (node (lf 84023517546408279781031942) (lf 94566053888044) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1540272) (lf 6125057699778824273932) (lf 1540272) (lf 1540272)) (lf 15906726061) (lf 837768490630152203)) (node (node (lf 1302679) (lf 125351037157430) (lf 1302679) (lf 1302679)) (node (lf 99740291233317385788735498) (lf 747687700647411744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3195149) (lf 119855828107354))) (node (node (node (lf 2483101701) (lf 8855464061865049227292) (lf 2483101701) (lf 2483101701)) (node (lf 1053944578930204834) (lf 8634085149367948017748) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 120960776315028) (lf 3211591)) (node (node (lf 1695919) (lf 128650914381864) (lf 1695919) (lf 1695919)) (node (lf 1387139475112869908) (lf 5682263782215928414216) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1603338648727339044) (lf 3252619)) (node (node (lf 118759605059720) (lf 8043699249423435006004) (lf 118759605059720) (lf 118759605059720)) (node (lf 11953940561512599404548) (lf 8560081960708442816524) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 13503521126143398363182) (lf 98964099989515)) (node (node (lf 24741763391493) (lf 131948912361526) (lf 24741763391493) (lf 24741763391493)) (node (lf 1495239061920055308) (lf 7969741127546529169444) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3227927) (lf 125352379449351))) (node (node (node (lf 73735) (lf 1080958476085461032) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 123152148201558) (lf 130303739125901) (lf 130303739125901)) (lf 15101272277) (lf 3293521)) (node (node (lf 11879456905) (lf 7822257251347178405932) (lf 11879456905) (lf 11879456905)) (node (lf 11437233557518980268054) (lf 6789194527430081380360) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 61029808136231) (lf 1080949679992307723)) (node (node (lf 981871590655615122) (lf 8265123228703135580212) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 98531217821735768159698950) (lf 6789149498030877360148) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132506722107568) (lf 1026922976333217803)) (node (node (lf 56628540153895) (lf 8412697184591615311930) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854109071898083468) (lf 8560054953404329705510) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3326241) (lf 1026906483658653724))) (node (node (node (lf 106507) (lf 131948911968296) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 1008926171352268890) (lf 7449485359) (lf 7449485359)) (lf 14832853149) (lf 3490139)) (node (node (lf 10182981059645083369476) (lf 1008900880974135340) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548475) (lf 666609714825691148) (lf 1548475) (lf 1548475)) (lf 16108036324) (lf 131948911853579)) (node (node (lf 103914386137229) (lf 1053941276905127988) (lf 103914386137229) (lf 103914386137229)) (node (lf 14564237449) (lf 738675003700281370) (lf 14564237449) (lf 14564237449)) (lf 925793) (lf 1053958868151468043)) (node (node (lf 57727649128487) (lf 8265096220299510841420) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396644407632502292496) (lf 909818389160509478) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3457325) (lf 954848888547098652)))) (node (node (node (node (lf 1335429) (lf 1026906483659030556) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 1008922871206690900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151171) (lf 8560262124484747264048) (lf 5839151171) (lf 5839151171)) (lf 3522875)) (node (node (lf 253963) (lf 119854821228584) (lf 253963) (lf 253963)) (node (lf 11879686289) (lf 1053967665184194660) (lf 11879686289) (lf 11879686289)) (lf 15101305041) (lf 3162479)) (node (node (lf 14563860629) (lf 98961818304564) (lf 14563860629) (lf 14563860629)) (node (lf 4765294659) (lf 8560027917512914272268) (lf 4765294659) (lf 4765294659)) (lf 15906676941) (lf 1008905279020367879)) (node (node (lf 1297089471455658000) (lf 1008926169741606966) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1053955576194228418) (lf 909818389160312864) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 3162383) (lf 123154362843232))) (node (node (node (lf 4630618117) (lf 85769960865820) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 8855464092651374805076) (lf 26941055131661) (lf 26941055131661)) (lf 48934106488855) (lf 3342663)) (node (node (lf 2214731789) (lf 7527082324569524437036) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447589) (lf 6125057697579801018376) (lf 103916265447589) (lf 103916265447589)) (lf 128108474179749) (lf 3449251)) (node (node (lf 50031738724379) (lf 8855355988668131672116) (lf 50031738724379) (lf 50031738724379)) (node (lf 15369543875) (lf 8560199054298754662412) (lf 15369543875) (lf 15369543875)) (lf 7584211025) (lf 125351036895243)) (node (node (lf 55528894341157) (lf 131949449314358) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082829) (lf 7674611236765148987428) (lf 114912724082829) (lf 114912724082829)) (lf 3195163) (lf 131948912361483))) (node (node (node (lf 1122439) (lf 1008905279020367912) (lf 1122439) (lf 1122439)) (node (lf 130304007577741) (lf 125351171489878) (lf 130304007577741) (lf 130304007577741)) (lf 190221619183690) (lf 3424597)) (node (node (lf 1543675923) (lf 8265060173910305767468) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136297) (lf 8560117987306438590472) (lf 66524279136297) (lf 66524279136297)) (lf 1908841) (lf 98965106622504)) (node (node (lf 1286173) (lf 981883682867068980) (lf 1286173) (lf 1286173)) (node (lf 15637995717) (lf 7674755343157132083220) (lf 15637995717) (lf 15637995717)) (lf 679987) (lf 102262634921995)) (node (node (lf 88859811120685952352403462) (lf 1008908577958264890) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 7453277330577507614758) (lf 7449747535) (lf 7449747535)) (lf 3227943) (lf 8264916049926136627228))) (node (node (node (lf 1155085) (lf 1080966172666970152) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 119854821326938) (lf 4228243495) (lf 4228243495)) (lf 14832804045) (lf 3375461)) (node (node (lf 117108525670547) (lf 94566053756972) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548469) (lf 7674512144379207122956) (lf 1548469) (lf 1548469)) (lf 1630363545429098538) (lf 837764092583575563)) (node (node (lf 990895282651873428) (lf 1080966172666970166) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15638077577) (lf 6272631660065350516762) (lf 15638077577) (lf 15638077577)) (lf 3227907) (lf 116556286296075)) (node (node (lf 31339370061861) (lf 1008918473160179788) (lf 31339370061861) (lf 31339370061861)) (node (lf 123709085573325) (lf 7453376409769309945894) (lf 123709085573325) (lf 123709085573325)) (lf 3244337) (lf 1053928081825644572))))) (node (node (node (node (node (lf 548869) (lf 837755300651417628) (lf 548869) (lf 548869)) (node (lf 57727112224777) (lf 8412724216084984234060) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432081) (lf 8560226090190170095654) (lf 14027432081) (lf 14027432081)) (lf 3473717)) (node (node (lf 112710479126669) (lf 1008922871206674472) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 8855464099248444571744) (lf 11745452199) (lf 11745452199)) (lf 1843407) (lf 3539301)) (node (node (lf 99516339626117) (lf 1008900881376870444) (lf 99516339626117) (lf 99516339626117)) (node (lf 12684992669) (lf 6125012663782550487052) (lf 12684992669) (lf 12684992669)) (lf 15839617194) (lf 1026915279751708683)) (node (node (lf 2214846487) (lf 116554004594742) (lf 2214846487) (lf 2214846487)) (node (lf 1044953874094915720) (lf 7231871359099246788634) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 3178761) (lf 9060679766))) (node (node (node (lf 1335443) (lf 981870488727535644) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 116556286312532) (lf 129205167038635) (lf 129205167038635)) (node (lf 1531272257522516036) (lf 8560262128882793775160) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3547567)) (node (node (lf 1302673) (lf 123153356161064) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 1080992561483350122) (lf 3959857203) (lf 3959857203)) (lf 7181492323) (lf 3482023)) (node (node (lf 14563844233) (lf 1080962874132054068) (lf 14563844233) (lf 14563844233)) (node (lf 13624729795) (lf 7674593209172499939340) (lf 13624729795) (lf 13624729795)) (lf 62129856929839) (lf 98962892029963)) (node (node (lf 11208532131) (lf 1026943867054456886) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 1044953867785797664) (lf 44535388921925) (lf 44535388921925)) (lf 3326223) (lf 1080987063388209163))) (node (node (node (lf 11074084997) (lf 837764092583575592) (lf 11074084997) (lf 11074084997)) (node (lf 1351104630041640972) (lf 1053958869091172436) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 53332287348821) (lf 3457357)) (node (node (lf 5435957257) (lf 8412526040109193527340) (lf 5435957257) (lf 5435957257)) (node (lf 103366241058964) (lf 6494001586253917896712) (lf 103366241058964) (lf 103366241058964)) (lf 129757741613220) (lf 3416479)) (node (node (lf 102815008792731) (lf 954862083894837300) (lf 102815008792731) (lf 102815008792731)) (node (lf 15369543813) (lf 6051225691885624573972) (lf 15369543813) (lf 15369543813)) (lf 132507057856721) (lf 131948911968267)) (node (node (lf 125906229436549) (lf 8412670162993851039802) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912724033677) (lf 7969786163542802956324) (lf 114912724033677) (lf 114912724033677)) (lf 3473693) (lf 128651921129578))) (node (node (node (lf 9740061023700435124228) (lf 102258474139688) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8707655931444491223180) (lf 1080992560946430038) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14832853195) (lf 3424599)) (node (node (lf 10403111059) (lf 8043735273822407524396) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629418) (lf 5682263784414951669772) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 62129454243881) (lf 123154362794024)) (node (node (lf 1279039888305635340) (lf 1008905280631341108) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15638143175) (lf 8560027923010472411158) (lf 15638143175) (lf 15638143175)) (lf 1693419987324829752) (lf 1080976068271767563)) (node (node (lf 95668720124038) (lf 8855464078357723643962) (lf 95668720124038) (lf 95668720124038)) (node (lf 14027448519) (lf 7305739406784581795878) (lf 14027448519) (lf 14027448519)) (lf 3424553) (lf 810733698457960476)))) (node (node (node (node (lf 548875) (lf 8265096193911231774748) (lf 548875) (lf 548875)) (node (lf 57728185999369) (lf 1026932872072429644) (lf 57728185999369) (lf 57728185999369)) (node (lf 16175079633) (lf 7453277332776530870314) (lf 16175079633) (lf 16175079633)) (lf 3408183)) (node (node (lf 918820095555379332) (lf 116556286296104) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 62125695672361) (lf 123153356210272) (lf 62125695672361) (lf 62125695672361)) (lf 123159933730974) (lf 3457383)) (node (node (lf 47832446984211) (lf 8855464070661142249516) (lf 47832446984211) (lf 47832446984211)) (node (lf 12685090993) (lf 747674506507845644) (lf 12685090993) (lf 12685090993)) (lf 16175177963) (lf 94567060668460)) (node (node (lf 4228112407) (lf 1080980466318344246) (lf 4228112407) (lf 4228112407)) (node (lf 58829979623499) (lf 8560036932408750424090) (lf 58829979623499) (lf 58829979623499)) (lf 3293449) (lf 119853613269003))) (node (node (node (lf 1089541) (lf 8855446047466539712540) (lf 1089541) (lf 1089541)) (node (lf 837765199746654370) (lf 981901275053113428) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 119311307415701) (lf 8560262136579375169606) (lf 119311307415701) (lf 119311307415701)) (lf 3260741)) (node (node (lf 1433735) (lf 131948912361512) (lf 1433735) (lf 1433735)) (node (lf 3691405347) (lf 6124949611188743929864) (lf 3691405347) (lf 3691405347)) (lf 57731139264581) (lf 3473779)) (node (node (lf 118757323341960) (lf 8855274923874838855732) (lf 118757323341960) (lf 118757323341960)) (node (lf 46734412128261) (lf 7969759128750899150860) (lf 46734412128261) (lf 46734412128261)) (lf 61030076833839) (lf 1080962874132037643)) (node (node (lf 29139809902627) (lf 123153356161078) (lf 29139809902627) (lf 29139809902627)) (node (lf 1495239061920104516) (lf 7305658340891777351716) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3326229) (lf 125351171489803))) (node (node (node (lf 11074183301) (lf 1026915279751708712) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577771) (lf 1080983764853276758) (lf 130304007577771) (lf 130304007577771)) (lf 1549291054346977364) (lf 3211601)) (node (node (lf 9731940489) (lf 1008900880973873196) (lf 9731940489) (lf 9731940489)) (node (lf 31339772698647) (lf 7453232278088559411208) (lf 31339772698647) (lf 31339772698647)) (lf 61029942616103) (lf 1008892087498440732)) (node (node (lf 102815008776339) (lf 1026919677798563892) (lf 102815008776339) (lf 102815008776339)) (node (lf 12027664488512300269574) (lf 747678904554356756) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 132506990739664) (lf 981886979388424203)) (node (node (lf 1026919682161262724) (lf 1026922976333447226) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886822541) (lf 6789167522324991524902) (lf 130305886822541) (lf 130305886822541)) (lf 3211553) (lf 810733698323644444))) (node (node (node (lf 1188972292932182022) (lf 125351036895272) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1433647) (lf 1008926170144309338) (lf 1433647) (lf 1433647)) (lf 15101305051) (lf 3391835)) (node (node (lf 46732801187861) (lf 8634031084182186917932) (lf 46732801187861) (lf 46732801187861)) (node (lf 12617998490) (lf 6272559594774731063308) (lf 12617998490) (lf 12617998490)) (lf 66527500738601) (lf 9060532264)) (node (node (lf 103914386186389) (lf 1080962874132447284) (lf 103914386186389) (lf 103914386186389)) (node (lf 15638077637) (lf 747680008897871894) (lf 15638077637) (lf 15638077637)) (lf 15839494332) (lf 1008922873824018516)) (node (node (lf 57727112241189) (lf 1053944575440011322) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695943) (lf 8560118003799113007142) (lf 1695943) (lf 1695943)) (lf 3375405) (lf 8412526031313100505116)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848890963263516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 112158239932492) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 8560199070791429079082) (lf 5839167571) (lf 5839167571)) (lf 3440955)) (node (node (lf 139275) (lf 8053768232) (lf 139275) (lf 139275)) (node (lf 11216124826914795094032) (lf 1080989262411513956) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 6510288929) (lf 3457387)) (node (node (lf 86871553228934) (lf 8855491092258906521644) (lf 86871553228934) (lf 86871553228934)) (node (lf 1507504) (lf 7453223273088327909388) (lf 1507504) (lf 1507504)) (lf 16175177957) (lf 918833285130780683)) (node (node (lf 1297054836638056464) (lf 128649974693942) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 129207314784459) (lf 1044925280483049504) (lf 129207314784459) (lf 129207314784459)) (lf 3244301) (lf 119854821228555))) (node (node (node (lf 4630585349) (lf 1026906485001322524) (lf 4630585349) (lf 4630585349)) (node (lf 1053944579064422562) (lf 8855446078252865290324) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 120960574849172) (lf 3227975)) (node (node (lf 927837191354318982) (lf 131949449314344) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11363446580124630417428) (lf 666607513789169672) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1603336999258325028) (lf 3375481)) (node (node (lf 118759605043336) (lf 8265060178308352278580) (lf 118759605043336) (lf 118759605043336)) (node (lf 11953940565910645915652) (lf 7231952416195958210572) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1974385) (lf 102258474139659)) (node (node (lf 55528357437477) (lf 8053899318) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082885) (lf 8560036937906308562980) (lf 114912724082885) (lf 114912724082885)) (lf 3277079) (lf 125353386246244))) (node (node (node (lf 188423) (lf 94566053412904) (lf 188423) (lf 188423)) (node (lf 103915728511141) (lf 1053965465221333078) (lf 103915728511141) (lf 103915728511141)) (lf 1777877) (lf 3342673)) (node (node (lf 14026940553) (lf 8264979109117012951084) (lf 14026940553) (lf 14026940553)) (node (lf 1515577) (lf 7305703361494888349704) (lf 1515577) (lf 1515577)) (lf 13208364209916567371814) (lf 85770967646236)) (node (node (lf 981886983952629915) (lf 8412697181293080428596) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 113263053914246) (lf 7453232284685629177876) (lf 113263053914246) (lf 113263053914246)) (lf 1085497268139327664) (lf 1080966174210916410)) (node (node (lf 88858040197222780681601030) (lf 8855419042361449857082) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 6789194543922755797030) (lf 1695823) (lf 1695823)) (lf 3227941) (lf 85768752398364))) (node (node (node (lf 221195) (lf 8053506088) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 8855464095949909688410) (lf 3154468903) (lf 3154468903)) (lf 15101305045) (lf 3539291)) (node (node (lf 10537312403) (lf 1026915279752052780) (lf 10537312403) (lf 10537312403)) (node (lf 12685107381) (lf 7231790286609372577804) (lf 12685107381) (lf 12685107381)) (lf 1925227) (lf 9060679720)) (node (node (lf 121506572181645) (lf 1080962874669400116) (lf 121506572181645) (lf 121506572181645)) (node (lf 15637979273) (lf 747682203089240090) (lf 15637979273) (lf 15637979273)) (lf 3162371) (lf 1080980467862077524)) (node (node (lf 31338833174537) (lf 8412670172889455689804) (lf 31338833174537) (lf 31338833174537)) (node (lf 12396716465226540220432) (lf 1044926379994890278) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3506477) (lf 85767678771228)))) (node (node (node (node (lf 1597573) (lf 1080949679992782876) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 1026937269984608340) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1744981) (lf 7453367412465659838520) (lf 1744981) (lf 1744981)) (lf 3244351)) (node (node (lf 385035) (lf 1026943867054456872) (lf 385035) (lf 385035)) (node (lf 16174686381) (lf 1080989262948466788) (lf 16174686381) (lf 16174686381)) (lf 15101272273) (lf 3244399)) (node (node (lf 12416376969) (lf 1008905279020384308) (lf 12416376969) (lf 12416376969)) (node (lf 5033730115) (lf 6494001588452941152268) (lf 5033730115) (lf 5033730115)) (lf 15906676909) (lf 1008905281637974068)) (node (node (lf 1335331) (lf 1026940568519524406) (lf 1335331) (lf 1335331)) (node (lf 1053962173398221003) (lf 936839987327189024) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 3211535) (lf 123152148201483))) (node (node (node (lf 4630683653) (lf 8855491083462813499420) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 1026937271326900308) (lf 24741897609229) (lf 24741897609229)) (lf 47834326425623) (lf 3162443)) (node (node (lf 3288473613) (lf 7822230229749414133804) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 6493992579054663139336) (lf 101716973625493) (lf 101716973625493)) (lf 130307497435301) (lf 3473785)) (node (node (lf 85231410240267290920763402) (lf 918833288083767348) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747289283) (lf 909804097925365772) (lf 117111747289283) (lf 117111747289283)) (lf 7584210993) (lf 9060532278)) (node (node (lf 88255274378863047984037892) (lf 8855355991966666555450) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121509793849541) (lf 7969759141945038684196) (lf 121509793849541) (lf 121509793849541)) (lf 3244315) (lf 9060679782))) (node (node (node (lf 1237127) (lf 1026919677798285352) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 1080989262411497558) (lf 103915460010125) (lf 103915460010125)) (lf 190221619183642) (lf 3473749)) (node (node (lf 1812111379) (lf 8412634126500250615852) (lf 1812111379) (lf 1812111379)) (node (lf 66524279119913) (lf 7969885227341442498568) (lf 66524279119913) (lf 66524279119913)) (lf 62129454243941) (lf 98959536488459)) (node (node (lf 18143888236565) (lf 8412724202890844700724) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277897) (lf 8560262109091584475156) (lf 13356277897) (lf 13356277897)) (lf 203416228479026) (lf 1008918475777507404)) (node (node (lf 95668720124038) (lf 8634085135074296856634) (lf 95668720124038) (lf 95668720124038)) (node (lf 5302214727) (lf 7969786164642314584102) (lf 5302214727) (lf 5302214727)) (lf 3260711) (lf 8412490002516081475612))) (node (node (node (lf 42334217805837) (lf 102262634922024) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 1053962167626055770) (lf 7449468967) (lf 7449468967)) (lf 14832803997) (lf 3391845)) (node (node (lf 12147990677) (lf 8265123224305089069100) (lf 12147990677) (lf 12147990677)) (node (lf 1548461) (lf 7969660049559096819724) (lf 1548461) (lf 1548461)) (lf 1630363545428901930) (lf 918828887084204043)) (node (node (lf 990895282651873420) (lf 102262634922038) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15638143113) (lf 7453223280784909303834) (lf 15638143113) (lf 15638143113)) (lf 3260675) (lf 123154362794070)) (node (node (lf 26940786647049) (lf 1026932871938097228) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101206735) (lf 7969885243834116915238) (lf 15101206735) (lf 15101206735)) (lf 3309873) (lf 1080949679992520732))))))
set_option maxRecDepth 524288 in
private def p25694 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14742604cd182ea05dc2b74cc3832e32ee2e886c98b1601a21e7c04b04c20f3c048425f84c2097a363c60d0c011b162c580668d8732ec1a8408580ea02120e9c05903a51af60668cf88af30f7c2bc406b80b601aa2eec0590bb91ad606383f48d6709cc14b439580f60e52358c07b19e51ab602d8cc28d4f037c66a46a580ea3342351c18719c11a861ed8ce48d3b01d467442bf809e0afa033c05500cd01b602a806c80d30154034413f80ee04fa0ebc05903ad087603c821c828301dc0a0414380ee050a1a8c05b06a1020603a8080872701ec1c9434f80b60d3a1aac05b06a90d4e02d835283bb01640ee41d980b207620edc05903b5045602b81148227015c089439180f60e42041c0750105087e03c821e8d1b1af435646818d7a1a32333c6bd0ccd184635e86108bcf1af42f3467b8d7a1a022f8c6c70be1170e36385c28afb1ad42be46698d6a19a22ebc6b50bad16ae35a85aa8b3b1b0c2ce45778d8615da31fc6c30d39189e361863e8c3b189c30e460b8c4e182a2fcc6270bf117ae31385ea8b97189c2e546758cf619d2330c67b0cc1192633d86488b9319ec2e446978d4e1a5a347c6a70d1d191e35386468d071a9c341457f8d9215fa348c6c90d211a2636486888c4b189435246578c4a195a318c6250c6119e633c86a28cd71a8433545d38d42174a2bdc6c50af518ae362862a8abf1acc2af46af8d62157a354c6af0abd15fe354855e802f15fc00b457d8afa005a2bdc57b002d15de2bb801699a7030c02a8cd2994f038402b8ca69a17061468541e380c2078a0f0c06103c1079603081e4822f017c08b41e780c2079a12fc25f0add334e66980669a1701dc06f815f027d3426289856e9a0f091c648c6070beb1a9c2fa417b8a3a15ba0bcc17b0ada05e2311c52107a104460c6805905a204421abc06306ad187e33c86228bbb09f40c682e519220c342ee86b50c3d190e31286429a0b10141e845bb8d8616ea681c029069534060c98cfa99ff069c0e645a38922066a051c5a3014533f622c84a099f703642c1c3e9016d02162c180848b5b1a842d64cf98a820fda67bc6330b0d15e602a807b0af2339a67ac6ab0d1533ce190839480df01540374cf18c6a1906362864099df0a0c05b4ced80aa33b2658c0a31962044a676c069000e0d3a675c061050a02da2f0c2d10bc133a6018808499cf0f6402a832106a1339602a835099c719341fb45a78b4e028a670c05502250e5627c839499bf162c328459d8b3a028a0e9c1d303b11aae36386ab0abd337602a81ed006a019a65bc58b0bf9327602a803700d1178602a8cb70cf217840eb8011000a327265bc0550b1e16e465b46218d42188266dc5b50b7d18b635a862c8c7b189431e4c81990233122c1c58301453366025825319af06a40e4459f8b3e028a651c2e50146328c09f4cd580660154061815f00d216a40784cd3997e065a668c055017602040348ccf8b16165a088c0e10221077e03081de999b17a435f46038d8e180a30ac6c70c29332e32b86250b3532ae06882591955332630385e98d4e17a20efc28503bd19be363866e8d771af435d45a58b4a028a32dc6c70cb5331e15382b4998b0a9c15945a98b521b142c442bf857e0722661c1a509aa0772660c6b50bb932fe2e8858b8d6a162a65ec057014632c408a46138d92184a301c603056516563628594997312d464ac55f192a19f2655c04b011917b636285ec8bb3016465c45858146020c2c1c59d0d86164a2bcc63d014616142d3406b8bb217842bc85830b0e18ec03545a18b42028a035ccab00d518de35a86369977178433c863a997306940ec458180ae160265bc06700060442656ccad014532d602b811099670f9405b45818b02028a2dac6b50b6932c62da86b50b4116062c085a2995f028c2a08cad8b4a0a542ffc5830bfd32ae00383508b631b0c2d84ca980ce322e0518c8b0b0d16de31985cc8b0316042db81109937326c2ec4ca783160442652c6c30bb116f636285bc8c671b0c3194ca38b7a1b142cf4ca18b9a066264fc5b70d42177a64ec11100ce16c464dc6c30b0d32662e78c978d8a16a264ac6c90d51324e2c185e08d271b1c34941d38bc2028c2c185a48397072c00e81d2992306940eb4c8f81ce056a646c0a30bf6322e361859c9913012404641df834e077a643c01f00560722642c341190711f42194c7d98fa184a640c6b918ff1b1c301460d8d92183263ec6c90c0131ee20c84288d5b1ab42af440d881a154a2e2c5c50cbb1af432e466d8cda1b242e04c79890e31aa63bc6750cf6186a63ac6c90cd931ce09e82ea98e3117c637c55f0ce21af435646658d921992302c6bd0c0931b618a8c6b85420a6c05b4c698836117a633c3010add3196143823098c7144c239839707a1318620b8426989f0c9c6274a0f941e318426f84eb142d318650d84e11429283e5098a1109ca283a179c2f905e5317e0ca848e98bb0bfc2b74c5b8c72316635085b698af0bdc1614c5587da0e8a629c91b05f227c2628c47907a9313e1f5839a989b12742b74c4b864a0edc624c3e50735071e0e381c30059311e24083070add31161808c43890215ba620c38f09fd19fe363867e987f11e42b74c3d871e118a61dc3ff082202da61ccc39146e112452c4c39889611345124c37838a218a0f3c1ab050e079a61ac41b08b9) (q (ReplayFast.packedGroup 6 0x10da73dc419084d39e624f8e7788b6123a73ac46b02a939ce0e484c69ce30594692c0bd1a491a7e34f8534964b01d403d8b248267017c09942bd8032008c15e81c89cdf059405e80829cdb03cc2d585be9cd70eac0414e698cc6182c15d4e679bda12e22ecc2770bb1326e0f68c9a9ccb146c2b74e63830e066a3d2c5710f4939862b3857f0d6d397e31c863718b2168400581129cbb19042ed4e5b84fa178255ccc7f05752ade2908c5c956b0e5c2824aad86420e42555caab156e2aa40b08ab495572aac556816315712aae0b2815f1555396628c850f0739357e6d98068800b00540028d5e9caf18141594e558a2e1302729c03700d20cd431585889ca3128c2594e4f85fe0a7c18c4e4d88e61c22725c3f50aea0fda724c51f18b9391e28f856e9ab70c746ad4e4599f20aca6c6cd8d1b49390e15281bb1971390639c879d03aa1b9a6d3c3071b4d38fe17a83149c7b11d42b74e3b9bae331a71cc29f039938de0f981ed17810b0e0e282c29c6b018471a820904062ea271ac06100ba2b1c0fe8abc99db163431c8cec9c6701ac0ec4e3185f20bba717c81d089620a2716c1a11c5709fc0ec46c58d8a1942714c3c11c4f0c941cd4e2584ea02fc2d04c4385f6310a711c18b01c20452710c46b189d387e13b81dc9c3b01441a5842f0711386e072815a9c331a5c33947238d221802257c6010c1615fc36084af0acd1bae02f805d025d1b7636e86eb03661c8a36ec1bd036e1b7270bc2ad027a31c270ac2f50add33a61c38ce90715384e25284b29c2315ac2b48e0f82fe05f402480909c1b0e5c1e94e0b8c921a126c8c4a51b2213ea704c525094e13ea703c33d068e00b2681c01b1a05381602680949c07129425a8d8d9b1a1a1a700c345070d37fe28b854e975b0b345d64dfd8cca110a6fdc1d519e937e61968df78d5e37d633084269be7145c2b74df188a610ca6f7c4b51bdb1a0c3034deb854a0ad26f4cb4d02c22baa6f3c1b71bcb129425a4de3871e13ea6f0c4ed09692d161c7845c96872d0c57281611689304e170810a96e308641c78c1316e20b445e94ddf894a08646eec38f0a01376e2148dd9856a375e30586629bab106c61e4ccf84320bac27e8b798d2e18625a8c68309652c460db8da496172c2c6ea8b5102c62c42585cb0b16f11a760188069199e1a725a5c30106252c2e5a58165161537560af816115e9374e02680909ba3069c0f04dcf9b1e0c1c0474dcd841a2b6c5f74dcb81a209340484dc9850608c41518dc78a1e14126e2c2830496370e0d4822e95b7370c56d81f717c1370e10581f104122b426e0c4a5096d36fe1d483a715ed36f66ac834e8a1b1434289839a9b7700c41d480829b7313e41c94db799be0fda68bc03f1a2d36d628985068b53109403485a901e50f2e1e580910a3610526d9c57b0b11336e01980689963015c658413f831604fc66d81129b630f8c26683509b5f150414b4dad8322039c08b4d6b80fe0ed46b581689b5709746d4c0d10121369e240808b0301369625184b49b47105c22384289b431a2433e4d9f8cfe12d265cc4a319710b1607f82c49b3b04146cdc2e10589366623b856e9b2f11dc2194d9581ca054a6c9c50f0add3646259867b0d29363e06980909b1b182c1594d8b8ce6191c1d94d8988e210d26c3c65b0cfe12cc2ac84269b0b071416347c189e613023ddc34508711ebe20784a08f3f1a5c280470985fa15ba378c6910bdd1b2e1a484c685e7089c17944658f76119436586f10ce51b2e3e0879f090e122423286730d2e1ebc365849d0e11360e17c856e88cb1f04232879e8f1f040421a47838bea1862232c07700f612143c78783083611926c0c0ef02d11ef62fc82468f771eec3de4d7f80ee01ec2304d7d853e0c526bdc2270a0d35e614f85529aef0a9c1754d75835208c26b9c07b00ea0fca6b8c07b00f21c9a3e0c5730f810fce1f983b08f7715c43e0470998d6154a378c6970f5e1bc46b787088f5f01ec03c85170a1e1ebc3dd8727894a1402378c07900ea17d4123856f05fa1c9c0d986f09adf146c62e4d6d8832118a6b5c6470b8d35a602c863b0c6e324c2d0800d03b1359e03d83e10b39359600d81c89ac711cc2364cf599ea135a692c1971a4a02026b0c04d011d357e1a88cf700cd357623d81809ab700dc1a88d5999ee01a26abc043011d35562438485016e00840aa4d538a420f4a6a8c539099a14c26a7c18919a53536288850a9a9711fc2b74ca380f209e4651426784ba099a6a4c68d19bb19c422e4c1588321172364c6c90b7d048e0918c148d4b00c43524c9b8342337464d81d69a8f32441214d4587de0d5a6a1c30f0add350601883ad1a7f01a469ecccf010534ee00180689a73144c2854d378a1e14222a5c54b0add34d605d803100d134ce13d85a09a6300d40344cd199560f3c6684d2f892a0fd2696c31d069d34ae28c856e9a53038c08b4d278332020c692c5950b9d348e00a83509a430a9c1734d1f875a020a68ec4950331346e0898c9f03b9005e0898c59002d0f260ba856e82ef034c0bb83c9011d34662ce8ca0837f12c40df4d17884a03ca68ac11319b60502689c5ad002d344619183569a1f08e40484d0d88fa15ba67cc57f0c0133ce18e835099d30f9c1ab426787960242131c2670ad6098a672c4050aad338e32683f499c316746714cd58686) (ReplayFast.packedGroup 6 0x10d419280fd0059347e16d82df10e933b61d183e507a9339622b8c8499a731dc1754a37946e328e2ba8571147128de51b8573149131f62538b3e981f007c0e74bf588562f763308684978706a42614bbb8322039c0aa4bb1835a131a5d2c6b918fe196c15a8b9d8aba10a25c9c4a50e552e2e2518a8a96ff1814338466d8cda36023cfc79f0ce52df674b813496af35dc63e8cc4967f1a3434a8500966306a42634b25854a1a3258bc05307a92c2616d8dea95b3182c6f54ad3880a13cc1a18384959f210c0778a4895870d0c2634abb9cd210b23e2c44d088e254a3dec4df1b191ec60328dcc8f47063465140f5807e03d23bac0c719d91dc603a8e248edf03346d7476787c635423b1c1931aa91af61ee86bc8af3031c2bc470b8a2a1dba383c1f71c6d1c162398e0c8797034c1e547018182347a09fc0e1027d1bfe28c8ce48df703046a046b381921aca358c3df0d611ab613d86ac8de311dc6f846db80a63a22348c3d91d090c160c98e74858b0c14162464b807239ba2fbc2fd1b3917be26f8da48a8b034c6e7426781a6099a27fc2f505dd0a5e288850482ef01240bb4097812e143c27f85110f661bec03a807b00f2145438681bd048e17bc63a80770e01074604e8754813f1354719409d80ee01e46bb409789fe1bec348856900f601d403c80970f8a151428b87b1037a091c2fb864907660ca419686ff0ee9025e37d84ff0d22192c3828517012e027c0e5807b00f201d459685170d22192c1d28bbb013a15246d58c1700862b4c1038296813b01e403d8bbb00ea2cb428b86910c960e94607809d019e2b4c0ff8296813b01d403c807b165a000404e8093012205740218ba515a607fc669409f812e1bec27f87050a2e1a44325807b00ea319436d80a9046200740d4809f0a92034459e8b25162e07bc14b409f8a2e01ec03a809f164a1bc458b409f8a2e1a441d2807700f6033c04a81d102da027a36dc6fb0d2213fc3258c65012e1c1428b86db0e16072c383470b80ea01ec6328b250a922cf459f84cf08c91c1e03a807b162e2c9428b86f1966207a414b46db98ca145c34883a50126024400e8043009601241188283013d07465c58b7f03a20a5a04fc15d00f601d403c809f03a21bb436d86f1052f1bb40de86da83a3074456181f3178507460f481ed15b1027e5d88bf516ae2f745ce8acf03fe353a04bc6fb09fe1c1428b86910c960e942b580970002027c03b807500f20fb41ce839f0056007c23581d10e0e2c245be80911b56033c5c98abb03fe019c2c785ff052d1c1e17782348e0b1a44325807700f61c3438286730e03118438087928e0b01d403c85f5048e06cc37a47018f9a15cc24287a68c9715a403d80750a3e146c3d98d710d3219241d98329065a1de421984530f4e15cc3e645458f8a146c38544ff8df61c1c03b807b09fe118433986470ec513fe28885150df613fc03a80790ec6192c2fc85750e0a12142a287610e011d8e2b486fb0d2201d403d84ff1ae61c141d883f119f91c1e27f87068ec306f412347078ae21f22382c6910ad201ec03a80790f46145428887050f3606f412385f70c920ecc194832d0ee21bfe22b84328a8b35fc3cd44ff80f63784348807b00ea1a6432483b107e20ecc2b88d7309fe15a42a287b90f5a0cb43be86e588a612822a2c51f0e2113fe03d807500f21b9427f869b0d3217e4324854504891b9603a80790dca14fc12246e580f601d42fb86490a7a0ec2348c07b0d22144428f85170a3a1d8c3b386ff1bc201d403c869b0bf2091414786e48d231ef403a80790ec2148428c85130e0e1ecc3d88691048a0a3c376469180f617bc3488de19c1211926bfc4850f191ef603a80791afe378474f85190a261f143868d71037a1ef434d4e9f9bc201d403c87670dfe143c0de87630de3091c3788d709bc3146c29087669aff37846bf85150a421d8c6b884a50d2a19ec39586e49bc3378425184649bc301e403a81bd048e17cc33d84b509be11926bfc6ff0a261c2c6b884a50d2a19ec36d872b8376378237dc6fb1d421c8237dc4850df515162a283b08e2f01ec03c853f09fd1bee395871700f601d46bf86730c8e0ec474f86fb0a8a1cba6bfcd7f0e351cae75087210e361cac38c8ea588a63212395c07700f635b433986971d4a01dc03d8d6d0ce61a5c32386fb0e5e3a7c03a807907660ec419685410e4a3104288872a9d4b1c5c28e85130e4a35c43954ea18df615d439746fb8a1e1cac28b87251ae21a64324807b00ea146438b83b30a361bec03c869b0bf23a8425882469d470b5c18c4ea18a361bec28b87250a1e1cac6b886950cf6129425a81b70dbd3a7e03a80791d421cbc28d850f0a2e1bec39587251d3e35c2750c5710e693a7e34d85f904890bde17b82ec9623138c5884e9d850a079207ac42501e93a6e0d381e29d331444261450d8a1a141a6a7c0331a9d3a5e69481369d2b034c0494e33800a38ca687c6510a8209d41fb83a51a1e0a5270fc1a51c3d3a4e027810a9d230cb46e04e8f88ee10d2746ca43065a285a745c49507f1355e0678d569d13092c25e8e87835207326cac1931b293a1618f83a7072131960d58c649d07030c0334e8189620cd2161c3030585399623d83071cc91dbe11382648edb3a043b7844b0ed93a0622684490efd38ae26a8e2a9cff12040c04e7d88fa))) (q (ReplayFast.packedGroup 6 0x2396225844d11c92e2e33d860505760acc075855b1e4e10da257cb8b08b6043c51484ff027231c42ba84af1232234c47e8ee5094a106c79f44af82720bec0de8d1313360a9425782ec9a270bec63486710ce6181434b8d131e1e26ea689c41b094a2c944de8ecd05da261410b8ddc98e311fc17d897512a61294634867305da1a5c08082170a0206041c78eed1d9a24fa5c5ca291cae240c17d8b8b037a0bb44d282a5095d2e2e72b895c9453043c17d81091b350bde17b81a905d9199e2af860b05660b6445344af842e0c4c18a82d70512351c159410f8e3e043c2578a8514620b144af84ff0272053453689a708320a9454184a718e112be2b9810f0e3e28fc54e82c512da13fc09c814d14f210647808671153226cc2538b24866315d4540410f89fe053408783310cce0b142578a5711ea25344c98a4b094a06f415282db08323912257c2c5021e199c2b8833109fe05340a38449082e28a468989ab171612ba689c4ff029a051c08783310cce15c41628a29082e112409c84a5095e233c4ce81bd135213846d28ee70cf912be15282db0afe37dc25786b7056612c42b34a29882e11244b1896512c213846fa8f15065224dc2408519080a3c741e8473189c213bc450466789fe05340878a93121a3bbc4d784a5058a199c4b3433189fe05340878a35147223a450e8a291312129420d82c5128606f4195c2a505b63912087c4ff029a04e40ae85730aea0cac162810f0662294453488fd133610642528667837a0a945a582d71c890cc627f814d02720cc448c8a7f137606f463486710c0a3c3a198c417088e12941988c691da619c4196867b164a261446989bd0a3210140de8eaa8663105c48189a5054a15fc53e867d16222272195c573144e291c5178991094a106c634867116962c941708dae821f254c4ae87350e6225d449487c5082e31a42528ed30cce19c41958331021e19743468d131b453cfe59286709e7b14646214f3b9bae10aa79ccee70c013cde67c82b89e6b0a943574f33871e3ca2798cbdd1d213cbe20d86669e5b37b46e046678cce117a794c41b1e513cae09c817c9e5331bc61a4f27865212da792c59f0c821a42791c1bd1c053c86253852509af075426b4f1f86823b2a333c66708853c761f6848e9e37386427d4ed39da63c0278cc13918d13c5e0de8eae9e2b0cb46fa471f858a1c7a6edc2a50832376a788c4171bed0bde17b82311e0f02d424742c585c20b1277bc3ed073d3bd61f2839e9dcf31d422f4ed38ce2197473d4eb7854a06cc75b471f8e3e395e0a684fe97870fb41ce471f9cae1c7c4b38575178625da38fce570ae615c438f8f1512c9344e1578d1301e1395e72b8ed314ea1e542ba84ff1e322a02769c5730ae21e2c78a8a729caf3b9c7698ef51cae15d477b8bc3146e26f450d891b08320a941c7845d0ce218145a582d71dae22da5e1c2fb0a2e13cc3e08347067a2f0c1764ef78f8e3c545534e579dce24347778e569deb3b4c2b985711e22106478b8f1f0ac2159478d838f08ba19c43028ef5135a242c1528f1c9deb0bec28b84f307423c4c77a8ef7180639047834f1f8ae615c478b8ed31e22106478d838f08ba19c4302865d1cf60ca43e089ad12160a9416d8f1d856606cc45247c18a2e1f0278dc75f1e2a282a78cc51709e63c4c7834f178f422a4478ac51709e63c4c27f8f0785f63c1a789c4010a9d3c462b98ee7146a27d44c48a33054a129c781841b14393c3e15282fb05663c3616b83129e1706a47704f098a2e1322783c14718d93c1616b8b4a9caf29d45068a93071e26bc1528b4b05ae117445386710366395a781c38f1a913c0620c845e9dff106461e4efd93220b644474efb854a0b4a77cc2db10d93bde17d82ee9ddf29d420c8a3897872f0c7774ef598ca0bb2777ceef02953bce2b889649de3129c29284fc9ddf02bc1184eed85da0c54775c28301a20a8a774c4f109d225ba773c47f1d960d2408082fb03020c540688dd282970bec016814b05dd3b964818c6911f93b8e05a80ab054533b667683d29dc30a0c1184edf8836264a76ec0f31932066276dc32507393b2e23f8eca9db304040c04ed783660aca76ac13918793b4e28e8c428ccf199c3384ed19bda369274fc1bd1d3d3b3e142855090df0b6c16f886e9d9b146423e8e149d97040421b4ec78c0a19ec15c8ec7096d3b260758dea9d8f0ca407584369d8b37bc15d4ec388ae10d2340c2cb0d2a1a0426b4e378a2e38da6bcc6051d412cc659882308743145c1cf83a107ca35e471b4ec18836239275fc51b1af137d67098df50d093ad61968eb49d7b106475dc41714a13ae633c863a9d6f0b641594d87865a361a6eccdd908592b6656c86629d6b03bc6f08dc09d670a942bf4eb18d2a19ec588885c9d5f0a941594ead9bda0aea755c4a51b9a12d2754c3b31c1612da753c04b01293a8615282db05653a7e0dd884c9d1311242268a529c6f00ac00f8e369d0b01fc1d94e73881e153a737c1bd00fe091a734c60b057138de1928e729c4b13cc2614e0d8096023a6f8cded0571378634286870c16198415c8dcf8aba10aa6e6c4dd0a9d36be4a58573128536760dd8da49aff0f941ce4d7d81de2b626b9ca89088e29826aac32d18c1206e224881a9aa3112452b4d4f85fe35f2336c66d1ad917162e28da29a8302ac1d140fd8866) (q (ReplayFast.packedGroup 6 0x7ac0fe8be097932f245db81f117992ff623e8438969f2d3c6018c2b09aa30ca5a7cb4f17fa13346024b4f89a2133c61646a395da2d240b08b4e83432bdc5768af907c6068418e86a2915322a47c288ad116e137c4584f8b915a21940de88569f1306cc0db896c9f0f15c445548a99f0e3e2445584e511513e2627084eb115d3e1e27484ef09e22a5a7c2cf85153e139c54c4f8589c613b45524f8383e62ca27b7c0351edd3e06106806e9eff00c40404f7d806200ec5624f7b81c2044a7bbc5111eed3de607081409eef3d3467d4f75860205fa7b9c3ed08d6389a7b8c3ed1c4d1e760c3879c996f32dc1484f6f83fe019a7b6c43d089d3dae19083df06a13b6e1f28eda8dcb11dc37242e9855a0ba2646c275191a1dba5b0cb6305962d825c6cb89087a2e327b4c6310b3534760658d1c9ecf2a0c51d844d15313d961f5832706ad074e007801503a53d8e23684c51ec30c945e14eb99d7214c27afc5110a0d3d760778dea9eb70f641fb4f5987da0e6a7abc47d07a931de63b845e9ddb08b411081089d87015465446c98066037c0af80c30d92050272fc3db087a34b2720c3df06420d3a6dec0df030a050269fc3ab1a7d36ce28282329b43039c18245a9806616a26a9c31d084a0cca687c0d307ca0ef4047801f0735330e3d58cc6931b37ac3d5cdd71b451e960dd87bc8f1f11fc3c747a188fe0404761479d8186330a3ccc45717d91e2e23f8c668eff0d143e0475f88ae263239cc2a70afd1c0e6d084d88dcf36cc03346bf8dce1eac39c86bf1a9e1e92367c2ff06291afe3ce87a50d9e13cc3cc84a31dda018402f801900461c0c0e68b11036e19f434186890d7e159c7208b610ebe1362367ceed00c6018402f86cf0d72159c7208c0116da1d7e21e877e8d9f1e944dc87a50cfe3bb43ce80b1014a018c030805d004a00643818b110f32145c569875f01223904594807f0d9e0c042b784750f160e6c601838f052e1e824dcc51b053e15424d0c6b90cb6318239cc2dd0e711e963d287aa932f119c282498d868a21ca3b6c76d0ef6111c3d5476f84ea1dba492c50f0a0d022e0458d52858f11f416346cb8a3a1b2a385c2f90e151c16289870490e711c421947758bfa343a361c0571cbd1a8e26a86c31c55000e3ba8c590d46004c0018dbc8e872f1c0844741853a0a6405b4665883604f422f426d84da26ec20789b88b6703bc6634443860615ba136c26d19f91106635810f0ad6154a136c2ab05ae0b841368924855715b4189426d88f61ff423b898d01de09b44cb846f1342106c21486630c160ad415482ab057619643328c750e861d0422f845d0882110c1908ca70b6615ec0dc887284db1114250847704da26ea747c4551d1d26e62b889b89eab0bd4189426d931a11244cb423784da09ac14c82369ea7033c0484f5182f236b40964e2586023572121c2190485304610c8f410e471c8c27e4bc785f63b4a5dfc60b0d82159a599c5171c492cbe5978c11166608fc5e34b2f977e08ec1208b2e977f2c6c11e8bbe9e9f0a0c1194e379c6e0e727a6c2830a0d3d2e141822e9e93014c2604701807a1c0211ac1a904693d1e10c8b569acb009c6b24f45910e07545194edf9dbe267210ec4f904393aee22a8438826f05b409b4ad58432091a205c40b1d7628ba383cad515821c1c5d54f43836608427a0c1b3198903ee07d802c91ff39ec47f417382e615ba796c19502692b567968ad49e7f1ae432d8f3d884e39ec20b8a4a9e5b07fc0f48ac89e4f2b7460c81f317dd3c5607b8178828b05140bc4ad597ae1c1c56a4adb95b6083c10581f9158d3c3e28a856e9e0725c427389769dcb3b945eb81fb15a9354e2408d529ddf0a9c152897a9ddb1b9c274879c9dcf229c0ea8a8e9dcb07d41068ac89af714546bd4ed388f615ba760c57118713ac628a847b18b93aae00c802500ba018c1a583829ccf0064012805d00c60d2c1c34e4587de0e221ddc3bb0add386673382b29beb1384275896e9be324540de89709b5f06f40dd88569b371ae42b34d478832105c5274d13854a3c8a682c4590f5d2e2e0848a2788f61e7a1fec1bb109104a648d81bd12ed021e513810905f611ec189831505da0a0c1188023010e15bc63c8522810f11ec1fe84a1090e02dc04381291cfd289e17d814705dd237620d8cf88f3f100c67e471f88323b02205c4190836289a1fec40b07fa02da084c1090e3e23745428a8905f615c454384ff1e7a04e40a68a07150629b41c782ed14a6129c10b841b0f3d29c670c8c3c91bb1c7c08488dd0ae62a7246ec57311b928a62258a1e91bb042438f8a2912da15d427f8a9f029a3cf453c8a1315320e3c53089b3094e0a9479444af9e5a0aca18cc57312e90bde0de8df11b81043e635831882130424257810f121206f472b8a711526295c20d89ab1516128c195410f85ee15c425284af021e395c0848b8b11ea23fc467890b08360a947668f0311b91e7e3cf8c3c97173c1408481bd021e11fc17d82ed042e2e2c2f98c718486199e144831485ef0424257890d037a395c53a84a514b6106c4d782a50ccd0b1e28c83411a09042625782fb021e0b1c0848962858f043c1638571095e0bec17b88c512ca13fc79e82ed029a24dc10b896112aa0e3c758872685ef0bec08442c7895e28a44b3410982120b1c177814d028e0bda257c573095d) (ReplayFast.packedGroup 6 0x13548038af30596348c0ee50079fb22bb426a805901ce2b9c03b861f031a16842c58637023e0794554430b87c60f841858af88c3f187c1378fd9804e07825aec3dd07e22bec5ae900709f20c7c7ec500f9fea01a2806c3dd05021682805c05915de01e42c3859d20132bd40c48ae89f7f2bdc57c831d07b6016c7fa811107da2c0c574900900ba03546758cef15da2bbc57a84d503123efc76d500996062be457b8aa920121354801500987b63fd46ad50079fea0fc457d8b5d07b20fd2802cfa315d1178e2f18ca50c7a161c1a8800700d939fe14282a31cfe0a1411c83ed15f6339c31a85ed03ce0784577819f043b09ec10e4e7f9cfe400e74e8aec8d871b0c1a75001822209bc13a8feb15e13fee6498e1e9feb032c574461f95da09f457a430b9eca2bea0f2c069000e0d42088caf51ff60794576830b02223fd2185c1e515da0b4413e81830b72187c1854fff85a22bd27fec0c915d13fee0ca8ae49ff30f8c1ee8af906c22bf20f2c0b303c93fde76d858b1a613fd60c98ae69fe7079c03c8aee9fe3092c1514fef86b22bda7f6c36b160115f657480cb069a0dfc1bb8aff15ee06842be8e8b0a823a7457845b78b6e398a2bec041063a016c32886371cbe2b940f3819515de01e40d1857d01b6045a711c5431eb5346e2678b02997b063c02b82d11a36168465e8cc10022077268dc00b001a346a64fc26f050a2bb457a81a505a2077464f8e22986708ec6194feb80ba035405b4fc39b4211ac6ae82fb191d3e961408b0284e70624139859c9db701e413c85a08a4f149c297c18915e9149e1bb8dbf15ee032c190805b07b201ec29783510c6a18dc32086510b420e4c7ad8527160514be1bb8dbf0a5e19361bf8afe8a5f032c190805b07b201ec697864f0c9a19042ce83930a5e2c0a73fc4d51605213e57881ff019a09d42a081e7052608ec57744c587ba2c0a0d5c1ab15de06b406a8af104c608ec1b5835f160213147e18201109d1dbe13a8b028d3f0f8c5814067818e019a33cc321063e2be41af8af68a670df4580853b04fe0f8c26a869f0a6307d40f98b01155214c41be8afc8a6309fc26a83e3019a150473f8aa91db607c4579812b15fe2ba474586510caa18dc33c83510a620c6c190853309ee2bec1f6876f07393b6e2a0827f09aa0f8c34fc69f002b13541f1863719820d4400a8e2a9cff033413f8fa4876f0edc76d4c6580de2aa22f0c5e115c91dbe0c18187030a2b9457380e708d636840ad876785f639fa312cae7030a2ba2299c00f04ea150406683db00b6169c67086250a660e941908afb06361dba14ac2750a8203341ed805b15d22bd40c482951b620c6c00783210b4e338457d8625074a1d9c3b7c4f717850a567f5876f15d207d45768af5031215040668275052a08e41ed805b0c7618dc33c85a10ece01e427b8c6515dd3fae26682750a820f6c2fd863f0a693fa60618ae8833b067458081f91fd106761b58af900f209fc26a83e315d20ddc57b831d00b20df41bf8afd15fe0d4424a80cb0c7218dc2e986510b420674697818502ba2d746d08ae69fd3047c5794fe78a3238427f2c41b1e352d767f28b5d07562bf27f2c3ad074e2bea362c0c70d8a3d6a7f1c31d1b613a2e1ed8e8a9fc315cc44f4fdf80a60d2a34ec0bb0d393f76024810a9fb70e9c7ad84f91fb3193c32083929faf01440854f5b874e3d6a7c1c0c707f2337c0344ccb8a36153a59acccb07ed2b760f381df04d52b0665886c300260d3a559cab3179a2fbc0f68adc95672acc0fd81ef15812ace5d58207159108161028bb7041e2af2102c203040a2b42558cab3166a2ac40fa8aae966b07ec1068b1e95672cd47c18ab29e4f2b6c7728f269fab064c23481569e9b143c7a685509fa716642e98196877f0efc2338f709bc7129c6f14fd186b213027e7c13d199d3f3623d8d0482d701fc077816a9f97105c22484289f93114c3d746f1868a1bc27e3c4050a32153a78dc38f1e3611726f4c4450941311e2908c4696eb129c5a6c41b1d652d1e6f48b46961b2c345ba8163169932467a08c9104853f160b18b0e999333246624fc395d612c457b4fc182c206627dfc63706a13ef620d838f164a1a5427d4fbb88fe3ee61808df29f430c1c7d0470b844e0be43858fb784d603440474fb58ae615c44d647cf85ba1f3a7d9c57512cd3ebe7d7894a9f6315cc48f4df59bea25a4272896a9f5f0cb449f4efd9dfa252a7d6c2df05ba247a7d5c96d10ca06dc4664fa990ba257c0db88c49d3f3a7c48281b3113d382e1da8e0b09713e9e2ad82b2997f01a465f819c9f4b07cc04f46038c06183a7d1c0c300d13e863a083149d733ae41a94cf799ee390264ac4a3192a12ca7cfc3c71ac13e760638c9c9f3720c40778a388aaf104c2ab4d53807e354a646c0cd19193e661538f9784320baa7cace9d0aa13e4e6648f429f2303941824d4b860e352a7c7c1bb05b23e361528e029f0b147c2614f6f88fa0d242194f5383260bba76ec1d5055a0b4a65bc2fb05d930ce7b781ff196d20ce2758832985b11c42b74c2b81ba061c76e4c1980863d4a602c04b1b1d2d1620d8b4497c314742644bc982ca057c583409f87c6027a5e0c0bb00cd082e0c480cb0b4d07a61058bc1179230640f48bee97832f0410081ef17ad2f065e081f51755082e5f0820b040a07e45d44be19792)))) (q (q (ReplayFast.packedGroup 6 0xbe00a8aa904fe2ba457a81890af20762002c047016a2c0400a8aa9000a00bc15185491a862bcc10181f700d900be00a8aa918ba096c57581ed200500160ec83d715f204cc00a8aa9033a2bf47fa800500d62c0c7158aed008e2c0467386370c7a39fc32885910a6e152403383f70ade00bc01a8dbf15d612f412b8cfe833b02d4058811119f5050e00a8aa91d062ba2099ce9d15da2c0c26a8af91d3a2bb40238b01160609fc1b1835d15ee0fbc088806319de0054554803715fa3fd474e8aed07ba402c0344047a006346c00a8aa9008e018457681fb0ddd011e00a8aa9008e07ec103806d95da077c5754047a0062c0c00a8111008e33bc05b8aef00da17646528587002a3192023c27f002a2aa41eb80471c660fbc57c40479fd2005658180151602017404c8133099e13345768af903ce2bbc1b28afd1fea0f7429c814315d6011c0d3802d06360c8c1938af71fb62bea0a1c015160204cc2668af9099e2bb40a180a9035607820a1c015160204cc2668af906ca2bf429c83dd1fea133c57681e715de09ec574811106be0da457b8aff092a0fe45ae865507d617fc6758af1040208ec1494133802a2c04099814315fa0dc40ee8aed033a2bac0f781a0833b050c57e813315f20f8c1b88af7063a0d4431d8c9303ba2bb413f81db01ae0174088853315e2087c57785d9033a3ffc57241db81ae0054580805d0222076c70f81f503de2bbc5788aeb043f33bc141824b08020a8a0eec1e715de00545808e9d1d362bc41318aeb040208ec42841d384ea16820a1c1d315fe04cc57c801516020a5457885391fea0dd457b81150c6e19447df814283a711940998af9002a2c0429c8ff507c6016c5748e8b0ca2195c31b835106a60c8421e8afb15ca074c1f690010b4d07661f68afa82873d6c57d413387de0054580813302862bc40fa820115da069674d8aea828704cc8008ae900ba044406a8cef19d62bbc5768079034a067457a805915ca06241b282d115fa07747fa8cc1201904ce088813315da050c57880d519d5050e5748af503120d9457e83dd002a2c0429d828915fa155437a86f3191904ce574852f002a2c048008ae902662bc47fe853b02861acc57a414380b2017404c85fd0bf633046b381d91c5a2bec0cf8aeb064e011c0164133a002017408880d519de2bbc57a813305960b44579811f15c904ce2ec85df0c42176c3208099022217741868ae705c6056c22d846b15f60f8433c8394802b050c10f8af10ede0054572837d15fa2ba47fa864d001f0f6c0c3843d0266003c560421f86ee0df457e8ae906d62be42938fbf15f500561be8afd06d62be4574852715f6074c00a8af106ee3efa0e9cae90222061457383ed1f8611ac2474015802a050e1b58af8802b04845748ff515fe125408f8af30286066c57685d103e2005458141439d362bac0fe857d160504ce0c3843d0d8504561ed8cf281cf3a741f78af106ae3fd418d8323064e2bdc57d83d903ce2bbc58185411fb5036e572818f0bc1026e02e813280db2aa47fe8af101360a141418b0315da2bbc26781fb0bb201b42f18af880db2aa47fe8af1050a2bb40fd8b03099e0a0c57785d9194a161c7fa8afd00da00dc7f7409986162be434f8b03013218941aa814315ce0c2c57c80e715ca187c06d8021022204545788d0115fa2ba40c3800315523fac1f68afb00f632c208ac30b15f213e457684d5013218941aa80e715ca187c298821f03a502661aa84f915da0c2c57c80e715ca187c04c849f1605026605a835509f22bb41858af901ce2b9406d80991fea3ff457e8af107460a0c08a8b0315de16e426a8ffa893f135465e8af486ab13e4576830b15f2039c5728111087a2bfc2d18ff51ffa189457e8af1016a127c1d18283091e2c0c57784d51c3e39741aa45a381ce2b9410f8af501ce2b9427c8aed05a22c0c0738ae50c3e036c2c0830b15f213e457684d508c913e65748fd9050e2bbc58180790c3e0a145788ffd01ce2b9402b8af5031e169c32183550b3a173405a8111031e168c247435582862b9c1858af908b611ac3588afa83a735a40e9835482872c0c2d28aed01ce2b940a18af11ffa348a0a1cfed016a0c2c57c85a515da13540738ae50316036c088828315de2bd464f82e505a210f435684f915fe176c7fa85bd15fa39e40a14fed8c4a039c57285a515da348e7ff84f9861613e457c46258042044469145a5804e078a27cc3e301ce2b9403b818b01b6187c2c043a381ce2b9408880d915ea33ac1688aec86170fbc1d1421f830e2ba2073cb03043e176c2d28fed15e20a14576805901ce2b9c1418aef034a189403b861f0616167c27c8af91c5606747f444f98b4a02d41d1c02906ad087e0738ae70b4a3fb45788af505062bbc172828515da069431280b50c3e036c01485ed0b7a087c0a184f709f2116c1d18afa9fdb169405a80291fda0d5c57c4fed81ce2b9c2d28fed15da2bd41438aef05ca18947fe80770c3e401c554805507c6028c3108308a00f0a2408f83169fdb401c0f9853103ea2aa47f68af8a00f0c2c7fe862500b2039c57380770c3e16842d280b500520d5c00a8af88c4b039c31245a58b4a2bd27f4cfe91551169601081110b4a348e05c8ff5016e0fa457e45a596063f64576805901ce2b9c03b861f031a0c2c2d086370b4a324c0148d4515f2) (q (ReplayFast.packedGroup 6 0x584692453587ba09d42a085348d630f743584b0180f201d403d8b2c866f109401f833695ff00a41824afd889211344484afb87ba15041fc4af9894e149478d4af79d263f5c26342e7837639a417343cd879a358257acc39152a29ac2238a48844b1454112850695e703347114af1977a2c6411e8bc495df32042b34aed85ea0bb2167c2cf1759016602b805916d92bae21e8e4095d3316c321486990da21dc226886895cf238449e8a1b142228540de829295cb1ca46788e4095bb36547ea84349583106c09e84b2956706ec2768252826311140984aad827a3c02554cdd718f529660c9815692eb2efc6634085818202124b9c4a709ad258e1a183a292b300a400f810a90b70d8c7e8484f909e1742174cc7705d1213e2da8642810b0ea41ec808483a70a9c0e9480593922014077892e8f77131c1ae84c284f309f413c8bce8f63079c7af479f9bae0ae23bac5730ae229620a9c15308d903e62ba8a1a805b03e4081802c8c9b061432645fb87d617ea364c1850d91003e065800e8edf032c745473f818a3e02043c4ad010d1cae0598f068d3f07cc34f472987be2ab2382c479156d1bd61ed8d2c8de7093477546ef80622f0236dc15f1b791b1628884c08d87064464746b381a63e7a358c0c90ee91ab623b8eba846f0bfc11b40fd88fe03f234fc2890f6119e623c879e8cab0b6c77d41a188d60682326c0bd1f81190e0c58f7a802b096400a463b88f212820b8c23d1efd019e0c980e502e2019a312c46b18a9187e23c851d08060d0c1e845a38946138422485a28bfb115c3dd45fb8212160e2908c428aaf0a8428b84f30aad0c662c1831912c5168e2d18c608bdf17d412445e3871634441c445e1827211b22efcd290869177619d84328bb711543c745d9883231ec22f85b981d63caa2d4c5211b05169e25184d68b07160c4b9857112e9169619685a31aa9160e20785830aa61ca42448c788b472d4432f4583890e12242b5872918d9160625a8ded0a6115f60d981b712d515e61a187c08aab3594749453389ce3c82298c2a7057114be23d84a08a4f3ab42f744f983763ab439544d58376138c76882ba898b2f3c1728be289670e3c53884fa893f128c0ec442d983204b21f5c51318850e8e28884c686230bd41884395855a1aaa1abc3db07ed0d5601e83331ed2020a1a9c1bd0cfe31fc7d384b48403111c6aa41f983f20802186cbab17960b445b1430b865a094a001c3db00050c0e0c3819885cf128c2af4253854e3862036c0990a3a131c38281a90096094c036429586862f82149c4e11b19054e0c98152800b0f84002428781de2aea142c4f31d3108fe5ca8b0f047e2e6213dcb07170608fc5bd42779a3a326468b427181be16a2131c17f009205f212bc2191de108ee27e8b7905cd089e17f851b185907160e28116843f03940aa42078092023a102c1bb09de3b120fccab303f20812100cab3040a07dc0f58ac483ff144c55a41ef8a363f9a0f2c515044e0be413541df8a3230fa0eec95710b6230c588895883b7367c2f241d9865a12ca0ebc30702f9074e0dd8e0283570c0c6c241a587ca0ef41cf41a183263c720cec30105ea054a0a1c2a7037a3e6410c876102c60ae2099c0ef1c7610b208bc51f098d044674c8f6281cf038468a40db8892355204fc515044e142a04cc3971a7101b604680a901a6318c118402f81a6023200ac0d1009602446228caa801b03240e9400b86020c52002c31f1b71000657a8fa5000201b400a8b031ff204ba000c06d15ca001405c80151552015457a818f00022bc40068aed05a2396c0fd8c9b1602002c575400d80022bc457a80151552077c5758035000a01b457280d915fa063c05c805503ce2bbc76d858b201d000600a8aa9000207fc0f9809915d6069c5764001800a02e400a8aa900da2b9457a818f0002396c5764001802a2aa40008035034900060368ae515ea063c00a8aa900aa001405c8ca915ea01b45728005015201e4000800d15de00bc57581a90132050c2c38ca5013e3744576409f85a2075a04cc0050152005455481f303c22bb2017c06d15ca2bd400a8aa903fe3fcc57682d10dc1002e005859d0b02161c69d400b800a01b457280b9002a2aa403c800b15de32d436d8c5915ee163464e4005800a00bc5768271002a2aa40f98ffd00da036c57a406d8132044408b406788d20552017c015155200147fe802f04de0a1c5778c33034900be0178afd00c204442c1402f800a0a2400a8aa91ba22bac01a81ff00ce163c2ff884f160500165788005005e2bf403680e715d901b60178afd098a2bc4099806d15de09dc0178afd1fea00545548055201201e42d08cc11c3e02640888af505a2045c572406d95e20014031811107de33ba023c0370d8900be578804716020d8c002c133008e2c0457c800516060dbc57b831d002a2aa41b78af7006e0f8c1a8863d0b224012002cafd005e00140888ceb15da2be458183db002a2aa47fa813300aa09fc03681ed15d62ba457a818900d62bbc8058edb0c6e0792035c2831fe100be002811119d62bb40998c6b00be2bd457282d10e7d001657c8005026601ac576819d15fa00bc581406d802a2aa47fa809e80d701ac2b6856915b901ae0238133016a2c041518b03002a2aa42a68afd1fea0f5c02a802f15da077c5758ae915ea06240f38ff715dd) (ReplayFast.packedGroup 6 0x1efe22c84890c7612823dec33b00311ede29784890c751ebe2b88b068f3f105c077879f08511e5620c8f3b198d0fae23c83ea8f2308643b647878a1e02b4177440d854210322f0c38d0bc11e160de82db05251dee10c8b3e8ed304f420d87688eef0a94149476d871e106c09e8cd308c51da65388dde8ecb04f479c475b8eb61d941d483a7166d1d9660f83ad16711d6e59d8c25075630823abc48902b51d260ad8f748e8b121c32447418a5e122435f473381a2024a016c2d71eb9006600c802c8e5b0064659470f80323e8237bc0191eed1bae00c874088830064220414b8032052a087c019021d03f600c80fc8dbb006470346d7803233ba369c0191a011afe00c8cfa8c93006463541c78032071a05bc019016d18ee00c8c3a85cf0cb46aa8bdd05cd110e349868a810f11ec17d8e651b26021a1f5c52108850ebe2d483eb17150cfe3308fca86233a5404980d10aa50c3618084751b250bf66c38d9a859f37b458842bd881218ea11fc29f0a32154c62e83b90a09083e10b8506825b379458c8686820f0ab43464105871e364207dc13d00fe05a204ac0951c0a012c1d140b1837a1ef2057c4731a1102b60d08504814b143c2a8409b806e030c6af4063867e320a030c019020e03ea02fc0d919d5017618682cf16c22d92012c2e105fa0c4a011c5191a19008628a8506803302b400c82bd0ded006601082d700320c44030805d15b6137427982bd0f6e1efc3a4875b09460b640ea82ad0e6638d404d81ad0ef6369433e857f082e1e1a00cc025020a02b414f802105ae02bc05280610032008c37b870f0f7e0b640ea873300be2f2c04686bf00c613cc2a681cd0c92315c24c822f047d018e00c80a5015a0a7c01082d7004a041437b82d90e66017c04686d70f7e0754387806300c201740588ad30ed201fc594820f155d041605682bd0e9102b601082d7015a017408285750d7e11645be41058f96009601082d70ae61afc22c802480bf017c02e812c81630b5c030805d0032008c56d8e3903f1027e03f8248804b017c02e8134804300842b883af0f0a1b742b986bf08a615c405880af014a017c02e8025004619e409781050e8a1d9407581010e5a12143b186d316121e441cd8601083631d422f8b45027a1f0c3ab82f505e2027c6e483148dbb00842b883af0f0a15cc35f80ad00be01743bb8459025e2df43a280eb05c23f2c56c872c875f008415ec57317961afa010c02108ae0af419483af0d7e15d43e586dd0f821eda36ec787075e1afc2ba87cb057a1dec19687690dee14643df80b1015a105c3a485470e663934247454789c6390a1d7c45900410af601087bf08b2018c02e86bf0aea1f2c375865f0d060af43b48ad30dee1edc173c4e31ca10af635f86eb0cbe1a0c2ba87cb0ef60b9c3db851705790b9e25181d909c61bda15ec6bf0aea1f2c279854f06da3952010c06300ba008435f85750f960af4173854709e62b4c1c383890ed20ca41f8876d0c121e5432f8647076a0ebc3a486bf0aea1b743e5479580c6017435f85750f9613cc1c383290dd71bac3bd476d8ef61984375c7870eda318236ec38d13720a5c37b870f0f8e3adc03f838f0e661b5c3ca84750e11151e15e80210d7e15d43e5806300ba1edc2a38389080a399a2a3c7bf00421afc2ba87cb057a0b9c3bd806300ba137437b854707060ca472886870bd61d240ea85531d7e0a2438781b70421192637b87b700c200640118ebf0e921c3c0e681d5036e2eca2a3c5750f961bdc26e84a300c6018402e83f1080a0dbc2a6876903b20cb43a4868503aa19243308bfb15962f641da83af04020f7c190834f018a00c46ac42e78a32145c55f85471ccd0af601086bf0aea1f2c3df80b100c6018402e8025057a0fc420287690dba0b9c2b4851b0a1e39642a3870f0f8e2d3c1c3838f06521e546c4846d01d604e46b5878f0dad1b76031805d09e63802173c0210f7e1edc25186dd0dee138c17346dd816202b4238848e85cf1edc02f805d18ba1c2470a870f0e661b743ad812f01d6160215ec0210d7e15d43e587bf00c601741c4838309ba13cc19483410f6e1bdc72886870c160af41738c5d0e12385438787331e821d6a173c05f00ba10c409742bd8dee1edc2ba87cb015e029400c80230a36143c2a4870f0122073411881b7165e124c57840218f0e1efc242879508360af4010830108f61ebc25087cb08061da457c87c70dd603ac07f86f70e921ccc15282e70f6e14442b742bd890a1e5420d87bf015a017423b8e8f0bee32145be80eb17961ccc37b87490ed21f2c1528af905ce1f1c3db83450a220e8c62e82bd0add0086056805d004200643758c1316f910de238843698ab116c0a04c458a3e352a5e5cbad1795310e6e782b49867149418c4be1865221ca082c05f00ba115c082812e979719e422c840f157f018c02e838909e63aaa04dc457020a026a096c0ff025907c60f88abe978b146c2214bc1881e154a2d1c32d0b452ef62248c60975b11dc7e441438cfa1a1c30985f90c16050a5ccc57311312e0e2b888a58ae622925bdc57510852de61c68c3496c715d44f8442d9b5a10b25aec2ad054e247a47ac51d06921302363c6c705a9069e0d384c291cb239447a844911d12d46542821913b52d1e74f8fa8961b2d1c586816502be2c1258cc5f904852c1e2b98a869607))) (q (q (ReplayFast.packedGroup 6 0x31ce1568c72992b3d64282402f805e0f42583cb0707a1287e22e8c350832287a4e6c32d1929206e40d8449089a2732673c50f014a153c7a5802b18910e56251839499ab144c61f4cd38a3210141a08f5697eb02cc11882ec83b30cb45fa81d8999f3d3c5384cc19e5a2df2628c9e904322442132cfb704c9308e201851318a12c3625c8da5065a2852585c57514e92aae0158f4a90a715cc4c048518ae62422168c6a305a22c2a425c1ed1555212665288b483db2c340f686a2908f15d44de43d388fa0f4a422c47718b9133e42284cf09a2308a422cbe7099a2fc23ebc7d710a6129c42847d790ae212c42388450fae212265ec29b0d7d32d62b9884c996715c42b98a90996317d404f49838ae2260a654c8b70aea229a5d4c24b1e15082648d8575121907de104820303ee2ea20cdc0c303353296441838f1139327e5538575152527fe1a48e7c93ef27fc22489f6993b06b41234979998a25e264dc4a70e7130862ac842a9797112417e4bc9883233e25bbcd7d0d0d2dc625389a9883226a256dc51f1c7927d616e82fc93e727d422589f292832b6c4a0844b12852cde28b840f09e6153a583cf6507052bee63f8eae8bfb11ec08085fc952f1b7408b4a7b89e60a52210c4211c25297e0dd8eae944711fc6f94a0f819630aa4e2c57312bd270e03f8217048d222e05d888a881b146420643af89020eba066c0cd15f505c605d81709067032c41940038186000a4c3c4f318411b9e02a86e6840b0b7c10248a5831a3f4a445c03d1a7d09ce06482728e171454385483387b634ba407c80f089a112c405415382a62c1c1ce47d7882e0ab4730475788f638940728f74824715c40914149814e0522229c2ad1f2d048e4528123115200943ab84528ed30c0422c847b0cf238940be8dad025e391c60c47578602116423d84a107fe104433c84890ade12147238e1100161b5c5768757003603dc3b447d38ae626b23b4cd8f1c49158e12c8da888a7114c0918bd889e3288c27284f10fad158652f84e51065114e4e1856108a611dc2b184a08ac315c44e185630246222c5118d1f0fa603bc7ae86090cc23f2c09184590ac231ec250846f149d08863b4822113111da6226844b130d138654384e11519158e0918bd90ae2158c4e186f1024627142b189c3090a11dc2018b37141e148c1528e1514be1da454d84e11541297e41d84e110691da63b484e114be243c53b879113cd1da64898a6314f62a5c3b489ea905f15c449147c38ae21f0a2b1c571024620bc2b18bd8905f048c4454563824620bc2b0856316e2288c7ae80ef0c1219847e58c7b090a293a5b8c1230fa520be09185730ac628dc4d68965105e3d7407786090cc23f2c3ba4b37936213844da4af181de3f2a56dc44d14df11244a64a3d8892207a4e2c2ff1386271428f8c4c94471f64274883a8fa71f4c43a49c5824622a24e1c8a509ca13c45e548a582461f1c27488a4924715cc4b2489989d21f1a442ca3d0892297a3e9c4e913691776152897c87ab0d041ea401988ae10d422b85dd00311d0e226844b1445088622489928247353c091414f85f20bb41778221029e02da0f7c0a7032607ba091c123175a048c57885171389048e491851715b6048a351c6a317923f145bb41239246145c3e987431f7211d426e8f1319aa0e7c1808b4b110a3e5418a8f4f024613a42b989c3109a2244451886d110221e444c8417094e26a61c7877a824715cc4ee8a8b1352241c5048a6f04320e3c0918b708fa7248c28b85790fa613fc70a8469090521861568cce8fa700942b1886109d215cc4e187d31122217419f887890c315cc59b89dc8387070c16d82dd10c1070e0e1887094533a245144b3790562584584ca33067e2952491c92315e12b6e26e8e729247137468285691ce51f0636e87c08e63106c1954145966e2c240a241c389d20b7c49141458e622b6a030c1c3038e01840a24c998ae61fe2649c45710e50e2e74a838a8ef70ab43bd4ad58bea2b52647c5731055323614f800a990731d422e4c8182a6362263cc5211a1910b623f830102020604216817c98db0e3c596c21900fe2cb2635c51d187d319e73d895a98cb0a943cf4c5b854e1e7a19fc5b301de0cfc3044c57860e391a445c88b09d2290261dc6eb0d9d3096025804f030130861a28f0897b33ba45ec4c1f88f6319a609c93d06320e3c4ad488b911613944464bfb911a112444a4bd990c213944314bcb8ae62282151c0b3014e0a8a05ac0a9016a105257ecc3909e22afe57e8abe9767006474749fd889a11244fe4b8b868a3b2a5b0c4e9141128862b987d283c33b3c0f049c5868a2d82442c9c5110a112c4e149c5889a112452a84e91121270e51984e9110d221651084e91109206e4e1844b1389203e40d880e96cb192418a4b6189ba13021c5ce0518320e2a3dec4571b121ef44394b3b88de15ba59cc4450a5d2c262268b091ecd2cde27084ef0e62113444541cd8056007c0e64b2f80360242584c4e911112b6e56d889e95e32bc458484e91fc12c661808ed8961315cc5414b0787da054a578c5730e612b6e2748a8282930c0423a81491c1d2b666d9850882a711c40a980e508d92b4e2b98b468827100420980b695970ca46304a29945228c255fc8850896221a538c56b0aa11f2e07281588f8f15cc54647c38ae620ba3b2c765198d) (ReplayFast.packedGroup 6 0x2ccc3e945b9920206d447f88e1166624cc7098c1f0b722efc222852f091224d22dcc47b0602384c2dc857111e2112447d45b98ace1ae432d866f0ae216e2480cb331266384c24289011d822efa480c485166615c46e848e1836a23fc3df81088b73245c47088f10b72240247fc1b5166626641d183291266384c4d08ec111fd268618085111c7923fe2b38bbf0d72196c47f857511e239ec48048ff91fe23a24ccc511183d24ce0128b33126620bc2fe81b492672ccc0da8933147a26640128ef3089a26824ccc1b513320c044998adb004a2ccc51e8e130ace1ae43378ef30aea25246098c1512b5298e6338948947b147c60f4933804a2ccc4178b33004a266418c81b5183e24cc22284850a5e12243df89358ed2104407b815b1c2124ce0da847b0602009470985670d72196c3378485147a24cc2ec89348f7f11ec00587bf05062bb251eca3d134216e677f85b918f528f62b8895a939315c449e49ad8a2e3b4a4ccc511036a00944cc82850f1626862b88948933314440da8c1f004a0a144cc844d1de5266601281b5050a144460f830107460ca470985670d72196c73d8e3d12b615d44aa41b5836a009459987949247075458a481589e62ca23f1c0ef174a159a15ac573125506d6599843b004a384c2b881b5131e249c3ff80ef04ca159c35c8c7f0cb60ad2132c265131d06d621d8571036a00943f1888d129227e451b881505fe147c59d8a2d1a0229041528a45094e3ca45124815902a29144788eb700fe06cc30385f5048e085c10c8aed13911f8e01285710fc606d44918e13107e159c35c84851c5920fe22489508fc706d42b889230fc63d7407786090cc23f2c53381b50ae2248c3f1883f1eba03bc30486611f96121444a88fb1a8e298c0d984a7065520fe08b82ff0a3e2cec1948d47164d1f8e0128e13107e1fc43ec87e3004a1fc470982ff0a3e2cec41284191076129c75986b7147a159a491c571087600943e189231eba03bc30486611b0906d601281b50f2b15c40f2ce351a3e0b7449341b587460ca4288843b004a06d42b889270ffe263c0778573135a266417f81e5167625f43ca89a2933315c40da83a308760094493898f0ffe03bc43a832911a206cc55d8265889226620dac43b004a384c2b98571036a259461c8e32836b15c41d183470652144421d80251c2606d455782ff03ca099459d82171646351c593881f089226842b34b2781de3cec7ae4b23902a2724516813d144a387c20d8c76955f06d42b883a306521ec421d8e13012a2abc59187d90fc71f8c51e8bbe964703bc7ae86090cc210ac2428d46955f290444689f911e220544c3c1d5036601fc58a41b58ae215cc1d1834706521ec4288843b004a25bc43187f1129207540da82ff03ca099459d892f042e256c09e8e1f12a2185c32e8bbc836b24f43f883a31d320d741bb836f012a232c03f8b15164e2c8c55781b507b63e0a21dc0250de2261c71589870de23ed471c83451cba0e8c4c386f1004a15cc2b88cb312ca2a34253843b022e242a21dc1d5054a06cc301832b05aa10ec3ba4e5d868a045c72e4e39930e38e272ec9870de200947098fb5170615cc2b8890b177e259272dc5731cb33eb477c885c8bdf17bc3034e518ae6233a5dfcbbf1d6d393672682df05b636fa726c0251c760b747d84e458ae62312721c2f50f0d38ee2b9885c9c731bc45c14e359a3e218a5cec4890e890ad66f582b5173a263a719cfb505b6159c35c87c318fe0b6c7ae8a369c5b19bc4ad8951182630d2715c5730ae23ed416d89648e17144461641e58e1601340f24e23832602da70fcd7705d60ab4493422984522bb270ccee105d9384e26e8e990245381e2798f0897bf07ec5ef4e0593820e3c4ec4ac38a3a2b0a700c40507052f062b58bc09bf73a542504df98fb6220c03f88569be7122c3244a0b8ae2282a6ebc0d9070927ae239817a93cf284c53c838f1539274e209855293a311641c149bf8ae61f72476c9e31396111c4e948e7937a139c4db471f951e139c54a45638096158a2d1c9e713a226fc4e485a313d50e5647588e711da1c7c1ca450d890e002c3798dab003e14326e8c5731215373e28785528e0707542718703162137261568dfa96e30e3c22147d38fa615cc6598a3712162a344f08a7316e2282a543c2eb1ada27d610b8819871a3532406c57317063ed451b8a8713ea282a405c8191016106c40644439c12110c2994dc3951e15d45524d259a4a28326e0c573131136fe2b9886c9b7b15cc5044db98ae6221a6accd59132136ce21d82d49ae735cc51f4da99512367e2ba8a9e9ab335644cd4d9b8aea29aa5b1cb6313c5206620c8417103136462b889e69b1f353c3d74d8d91fa01fc5014d519aa228d26c3ca691526111c5234d839b062e0a6c2c7751f9628da6c1c2dd1f6935ae0b0879c9ad30d141d14d5f8aea2a3a6acc447135d34fe223899083cf079c4924d3b957e229c44b8447111d34e601580290f8134be1b8854e9a4b111c5014d239062205c22388209a37210c2ba883081f303e45064d1589ba1b140914d01948a0e3c4fc4cff8e56370a624c403189114ee29d824299f72f746d14cf99c8a178a628cc51153933ce5328a43088e2a3a63ec219071e31f2678c4b71b82128c5514cef8946105c6fc4ce79b8e339c4924ceb883207621ccc3990a09)) (q (ReplayFast.packedGroup 6 0x3b4c2474285836a1f7c0a8812d056a0a1221ccd0307010a16180800b05463b8c24787bf050a143476942b5836a1f7c0a8812d090a1e84129c57118722032096c1b50fbe054464687fb036a1f7c0a88787025905260dd85731dde168c70189ab13be2efc129844517c21f52096c1090fbe00940058289029215f40968e3b196a21540de8573087104b609681bb0ae63bbc21c85a2825b0c64252812d117622e445e88c111860ab4799412d836e04b415a4149829237ca3c3c7fb036a1f7c0a8850f061a0c040058787192a2aac49247fb836a1f7c7e681508fbf137409188a90a97371c052850f053e0a6c150854f0e5a1b4c24684ff19cd054643688891706222443687df02a2152c0dd85710ae63bbc3fd454b90da22242a5415182a221b444487df004a35ec7da882f1f1e32ca444c15110f70bfc24384890dd60c52436cd4f02a1219e2078ebe88733c8c1498a8a83bb0864495415183ba10e40a8854b170606ec2b8857310773ed415287fb85262a322a5c025105d054621c81dd02a2152c3fd8855196a06f42b9829311411fee0dd85731dde380c14982b30c0e17d44838777141220ac492807f042e1d822a5c025087238ec21c802503ba054472285731256247c5ae896109462c440ea87030cfa18342bf82d5087e25320a8c2f50f0e152c0a88cb5037a15cc3bb8f8d10d9054617a878709fe04e40dd857302a21ddc6f28f8f0cfa3b7c4ce8c75187a26023bbc9ab0eee2a2a3eacd511f1e08822d1c8cf1f1e24222a5c0251c760bd43c38025063213fc09c81511c8a379c33e857318ea24dc4a68dd512a90bf64a4883f05f910e641a81dd0faa1fec3ea8835036a13d42a5802503ba06ec5e68571172e219c1a986b90ace11142d184770dca12246fd85df15ba10e458e8b6717022b147be8d6a8b4711140da838b0b462c741538ae7052601fc41d486791a2244c46c82ad05251f5641a80250faa20d40da84f5004a152c0ee886710f606dc3728455172e2b7474a8b81163a15c40b087f090f715c44654867804a15c4497892712de252415684a31126254242ac2a5054e219a220c487088120d6682856d090e12245b2481d917222ec46488c1117e200e15684a311251fee2b8885510ea22bc3f7c1bd0eed1f562b888628a9706d444487d509ea152c40e47df836a1eba0eec1b503ba1fbc7f087af036a00943fd8573120a2d1c503882911fe2d443ef47fb836a009428783110ae624145a38a07105201fc4d381e712462a0a3f7c7af05ea00943c384ff02a215f64e28573150a269c5418a6d14a623fc237c2a5094e23720a8c2f502a237cc18a41dd836a11bc40181dd004a1f547c38d910ae2243c54d8a11106a26c42be8eb704321f7e03f8d068fab0bd424284ff1c7e0a8c0aa876d804e3862237c1b511121db4237887b175a1f52237cbad08de1fec3ef87ef03663d045df860713ee17d403f840f1a0a09242b482890aa51fbe47b833f11d51db60da81dd1112009446389390fde0c64490892d04320ab44a7876d090a255a449c449082e3982444c4ff1c7e0a6c150876283bb06d40ee8f87036a0774401888908ee06d427a8571036a243c50889b1106a06cc03f8bbf163a11146fd48898ae226c44878885177d207624282f509122bb427f822d02aa1d8c0148d03062a03546a28dd6900700942b8896a83bb143c188893503ba200c408cd99173a2f02401c1b508de200c3eac7d511260cfc4444803836a1fec0f388028ff71fec4c5833f1329200e0da87df1006237c4fb8bbe8fbf1f7c408881d08922efa401c803067e23ac4c38a3a900723dc4c38a5c88df200c4e389cf08921f8a0eec1b50a1e0c4401288c712721fbc03f81dd1b320094490885f03ce25a45e081d5061e2c820eec025036a253c28789450892105c2b386b90cfe19bc282846f071a11740ee49358a1e24942438489045a19244e949338a2a211248bc93b065a251a47fcb4712be3abc4d3443986e2049421c454b8dca0fa423b82f5062a03642a582a30dae0bb2470c02702a911be2378d049167105c39c48a381de310a426c4c706ee130a0a9cc811b1221cc19281528e9311fc58c45fd965e0a122dcc47b0602383a142c47b0eae1d22132c3011c7906d60da802504ca0a147d882df1b7d0a160128265036a0b6c16e8e3a84cb00940da88e10f2906d60da82650602288c2dc85fd1f6909962dc826516663ed2132c1b508f639242dc81b5050a23840128e130f7e15c4136892712fa23441328aef12ea159c0d980eb122e1ae20a5c347067a052a142c5b911fe0a147da45b9836a16e4459884d191a2e0a426c8b30b7206d4426830114462e0a119c72b0465213649982a5134222cc0da8935021216e42b98b99110e228c440884d10f2228420c8c7c935b2314229892a934316e445981b508ea3ee45c14935916616e41428b82916722cc47081b50b7217f42b88bfa916706d451e8571036a23fc70985670d7231fc47085b9004a218c4598ec9122f0c0430a847b02fa04e442a8f990f7e21f2480c2ad05d523fe2888c1f036923860da8301135916e60da8b8b0ae22ccc47085b90a3e06d460f8c3891c315c40da85b90a3e23847098567183e1ae432d8b3311fe15cc51b8e7b14e523fe194811691f70e8c478cf710a0923862dc81b50fa70c1c56d45b98ae224042dc88ff11c2) (ReplayFast.packedGroup 6 0xcf43eb8c050fba3bb4209806103911f7627987ce8faf13cc6ff47d1821208d23e7cdc5014a08d23e2c0ef027a14c45bf8d6c8f7f06dc43b43d588060f522a2c4e309461362130c04b0a8a30141308c4c8eef0f641d386b4877700dc0348f9d01862e7a1dcc3b907751d0e5fa815505dd1c86183817a8e3b147c0e084c68cff15c433f470394921e7c42146858a3a2ad233fc8ab05be25aa2fec8f311fa1f9462d88da82f712040bd45e19e3225722eeca4301de20f22dcc4470f3d080e077888e83fb23cc07787e483ef3ecc4bb415399ca054a0f8c50f102107ae0f581f703e22af20f5c1fd03d6080c56345a7827a25722b0cf310855050e0de814289df25dc26f897087a7259c3e2894a805f11f401783d289c327f44f944418cf2168a204c1cb0b45096e290825b0b450d4e1118cb6861711ec67e40898902022458b4259818a0b140a441dd8e8635420a4c149095a1f7c33c814909de13747e38b828293052416b8b4b0189052606281491e3e07720a4c0c503ba120418081490a4215ba0a4c259018a07742408301062a0c2c084856f0a320a8c771848f06a62afc0a4894086a7159c35c840906a620ba204c0c502121f5c0a4881c861712041808d0884b319e40eec0c5095a04b40ed81dd0f16096c00541dd818a04b425681db04b210240d681dd105e15c42b980db146e0c2c4f044098016092c5764259818a176c06284ad03b60e5c222825902590e5e00582990e8109660d685670d7219fc1cb8ab901d6389412c800a872f12e46d28916872b00ac60742938b7217f40ad41dd818a12b464681db839604b2062c025052603140ed8e5b05ae0772149c79503b508fe1cb8c8083bb10242448440815f0bfc05741db818a076c26e84ad0cf23f1c27041db804a03140ed847d156e0e540ed823f018a07741498ecd0ae215cc7da8d1312150a4e11f81dd072a169a0eec39503b603140ee8ecd105d077611f839503b612940628fb103ba15cc495829312aa158430b810708362532149c1dd0ae611f414986b90ace111464242938c2a1a4c4d682058bc21c9a0eec57303ba23120edc23f072a0a4c0ed82050843353c51b4205840a10842ee41db818a0a4c1ca81db105d0a4e1ca823f0d0a0a4c6e082a50ae63c8c4744293840a10841494205894a081464c4685872a08fc2b987bf095a159c35c867f168e37920efc2f503bd108615284a51eba1f8c30386010d0610842bf45dd9f1e2882102c0ef0fc6081443445a78b4e39447c78cb48b4f3c8c2b98eee852732641528f23137d08fe06282930a4208fc23e8c5c847f0a4c2d3823f0bba15cc51a882d1aa21f8a2eec705018908fe062823f072a15c43e18a3718721f8a2d3c2930632169c1ca882e8b4f08fc0624293818a339414945618fda247c4958c7312a90a4e14983950ac215cc3e18a370e061f8a2b0c395052620ba26bc2f519a90e5633c80c485270a4c26b85611c860e522b0ce430631135e06284d70b4e15843f088ef0fc6112447c4561881211e41a986b90ac1169e20680c48ac337a42b344d7818a103418c429389ae15842d38293072b21440de85730eed0a4e25685dd0d0a0a4c47287e30ace23541ca86b885270a941a981bd0ae61ae414985671612206a342c1ff0189177611087e31b81169e26b8fb10ae6250c495894d100625822b0c7eb19320a942b985a689af031423c8d04881b10246e78489090e103414d80b68803189c67141db880a3afa062c4ad004a031206dc5731415031606d81db018a168c0d68401054a0b6c1498dbc8803036c062885281b7036c0ed80c508020b6c4c144018b4606b44c182a5052615c450a4143828637920edc0c503b615cc49b41db818a272406dc5a310ce072a062c7df018a396c2d181cb10ce1e52062c0db0b4606b406285730ae2076c3f4883a83b7168c0d6857103b611dc0e589330fde317412d8e3f05fa0a4c7018aa085fb0a9c2ee41db8b4606b42b881cb10ce076c52089b516ee2c320edc5710526369415286850d0e263c330860b065a228a062c5a3035a15cc2b882fd123e20bc390871d039621742b0822712c208e42518da503aa076c33e821104261a2406284d709b209d41f18ebf195a10040c1848e8ac3250c5e5894c85fb168c0e582ff05fa366412d831485fb15c443382fc81b7036c3c2856081b71f3c06d82db05be1f4206dc5a3035a1f3c06d87dd0fcd1fa66a781ca8fbb168c0d687dd0fd20a941498e0310711f760d687dd0ffa3794343860b05761f560758e8e81b7168c0d687d505b6036a3eac5a3035a1f523f3cc99054a0a4c64747d581b60a941498eaf0c0e1a0c25c832d1025036e3fa832d09721a1433080db0fed1f3e3e784eb0f0a1fc23e7c7e70f9e168c2b985710fda1fc43ea87ef88ee35bc0e547eb8ae61fb23f4c5a30fbb24cc0e547d58fd22f2c3f5450b871a085c28547bf94de250a215c32d08551e1e0db82468b47168c726812c8f0b13742a581228e0715942b88fb512161fbc54644e18ae613ac27045a78ff220ac3c287dc8afb21bc2be45a3804a04b441a87948afb217c16e89208a1b128c38142b58a1e265a142c4e30b4d094e6598c9e82a30b6452f409b80aa026a096c1b50fbe0544142800b10f604b41298d4b04ba1d22129c7df04a50a1609681b50fbe054415a82850a460c0400582a31dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x41c552808b015e1dfc52140af936e02bc036808b116200944b882d90a3e0bfc41e80ef02ce29f459d8a8f198629920b3c0af107a26dc45882d91eba180463a8aac820f00944b88537015e01b4045851f1b86211452185dd00da022c28f82ff167629f420c80af107a00944b8831305ae1d92057c06d015e353c55240af80da022c28f82ff1da6357a045c1c9015e01b40458515183e370a057c83d020e00944b880af14fa290c036808b0a2a26dc54c813d11620b640dd87c50a162d5a083c06d011624cc6a78dc2815f01b4045851505fe02bc6168a42815f0bc454c806d011607d40578a17083e26dc156830d10a20b12045ca9915460814521808b004a25c41198aa5094a1ce433e8b931161022e1788a9915460814083838d10a201b414f84a5136e0ab40b383291d1a022c37f85dd09ba16020b3c06d053e0bfc75184ae820f081454c8aa300da0bfc0838aa5053e146c0b386450d2a1c9c10b82691d7e01f42028a171d1a0eca0b3c2f10c0a059c4db4107840a290c54c85371b86041c1d04233882e2992083caa3083233742528107136d081654c8aa3094a26dc156806d05fe31e450b8855039207d62428dc28393353c036416782a222c2036c1f50bde059c50b806d00fa334a036c02512e207d42f78167142e3b344f681c9122a26dc1028a990d9629940d688b105b23adc036860715aa2a8a102c02512e207d42f78167142e3b344f68519122a072441e89b7040a29f409e8233154629942838c69042e19cc2fa87608467086422987830ec1081623e820503fe2a8a0b3c2f102ce2a642f7877f03e9059e1588915039220f403f85ef04662a3c6f883b507e21ab430386090bea1724737824909320a240b38dcf02722a8c27f821913d90ed61588df1122a072441e807f076a0ca435686070bea191c73783b1071a085c2f781f51a6e2a8c1c78c9314f91ab642c8914876b24540e4883d00fe0e942f783b51c16191426e867b0a9633c22f7c2331b85117e1478eb7036617ba0fac1f505e300944b841f59486072441e8233122a26dc1528a6519e607d2119c1c9136e00944b882a504662a646f882f1058a19e450b42f19d4a08cc54c82f1154612940128df1136e25c41528915039220f450b807f090a29f41c78ea906522994356841b01d63cda178c2f10743121453e42f18392245441e802512e226dc1528233153237c433c8a17058a01fc17889ed027a1b9422a8e9515ba072c58242f185e2135c50b42f1804a08cc54c8df1136e25c415281c9058a1f540e48915107a00944b889b7054a08cc54c8df100fe0bd415c86070c1217d42e4876102d2085c09c82f0858b0e9452185dd1d1a0ae46f0860904bb12dc3308c20846700944b881c9107a245412e82c5154608cc17a8e1518d611dc50b80950bba01fc0008af701ca13fa119c48514fa299420d81c9107a26dc0128971122a27b409e845f046619c2162c48514fa26dc0128971039220f448a82c513da04f422982330c2d0b1648a8a65090a29f40128971136e0bd46358a1711623adc3008c75168909762428a7d14ca26dc0128971054a24540e4883d0ad6144428e8aa3142e12243c889ed09fe05543b6831483eb20ec3cf41c983920b144b841c98392289c48a83a104ba2a6448a8a17039226dc3228a6510a6290c746841703ea14bc5a583f105ae0ed478b807d0c12389433080eb085507d612e8a6510a6290c54c8a17136e24542228d550cc6182c0fa485983ea26da429c5db039109760e4825d0bb6290a12eca17122a0e8420f81c913322a8c48a86170ce209744f6848509fe102c76a8a7c874326dc119c60503eb3adc45841c983922a640fa8dc2839326dc42c81c9154600944b882a510a60c046f88e8d1e1a12ba0fac9b7122a0724551810913da0864012897110a6285c18085171c7a29f411983a1071e13cc4588f95182e0b643f081f517a5072642c8915004a25c442989b71b86152c26e883b11623adc30386830392217e2798a9890b30c0423f88591b26370a42cc853142e00944b8847f154604244f689b7054a370c7dc8a99094a081442aca651e6629f2429c481060234ac6e14205922a08644b882a5094a37c476386170d2a08142294851837622c2036c343107a0e8c03681ad14fa331409e841b0c022d5c63a8819842e2064231483b836622c212ecf990272002c5a5847b060205f4075817f01a201f413182d70512097448a809118d62a640de85ef05750976005847b060205fc12e8c1e9073030c68c481d818632fa40dc58b1a69204e40080ef1321204616f891c901b0b6416e89529007225c16d88588ffb11ac7ac44ef89de25b23fdc0791a650fde29c83f683fb07f446647f99f161fd47c48daf11991fde15183148feb22b47c489108fd703146d78faa82f70c040bd46c7854a07543638eb68fd3139c14781d51f263ada391c2190e46331a3f3c28f0fc306cc64847df901e348a3eecd2513f51f5e6e285508fa31f443eb8ae103ea2b323ebc20d03e630023e8cc1b15ae07ec5ed47cf818601ba383c5170e0e0fb427986c50a9e1544713848d0ded1c1e69c8bc28973016c03d83df0b4102260f5870680a7014c28c8405011215e4743405380a60cf601281ca8393369474684b880c329f44d281d51139014e28b84f300a62f1c3e7405389e606a43e886c500a6) (q (ReplayFast.packedGroup 6 0x3e742c8865701fa1ddc5f48c4f074a2fc41ee86b4827f115c1118be501b22fb40408beb083e08bc5f3836b15923e7409f858c845f088c5f2845717da02045f5841f0dea04fc31c422381b2115c5f6808117d6003c1a0833b06ee0d745648be704462c843d08206844734d42c685910ba6195c5cd84950c9a20cc5c283a90ffa2fa209fc66b089e03f624a8b9a81b304045f7845717da02045f5841f001e03645f3838107120f6c1a083451ac204645908b9b16d2030424a843d1eda294c448866909da19441fc40d982022fbc040800f01b223d43af83450efe1b141038c4f02461d6c07c40d997de115c5f6808117d603645f28b9b092a3d944548be9058e0e9c4408b61141903660808bef01022fac00783411ac20d7c5908ac9018234d42c886571eca2fa45f883a90409020606c8be501022fa418f8ce5083e003c22b8bed0202081c590803d07560ccc31486310c66164469a8ac906ca04645f38aeb16d102063cc8ce5001e0f9420a80d9088a21cc1cd8ef5189e00ac014801f08662f9c07e8081087a317c5b4408182ee2c845f38be501020df45648bf11a6a0f8c2c386331a5902065f28177164200f41f28bef1e9a08cc5cd80bd060a06545c28be316d2058409f88a501020b8c11c822f12490366672800f085e0d645f68be706e20dbc5f780d9076e0f9420a82231e5a08ce29b84f717ce003c05b826f17e2133c1f18eb8844710f40b3cb690297065469440d999ca003c06c83e91b8e105206cc35906de2fbc267812300d9035e67b8d3481a7030459a808281430eb432880a081a30eb41aa40cd88b61a4205cc36917cd028635e8bf0808f0ea41928be8801f011c5f680a101722c845cd80d317d603445eb80a7019a2f9c5f88275001e3a5c5b440cd81ae2f940238bed01422b2405c8b211736034c5f5849501a22f5c1ae8bef019a1cfa06bc04717da028456480b916422e6c0698beb092a03445eb83bb019b164432b80cc819f0f645f440b9973602845648031008e2fb40698beb092a3e8c2c4858d0b2216542e986570c9a2e140678be501720e941d482688173034c5f580b9014e192c04183f516aa0f640a540cf81422b240238bed00623e8c2c886570b1216540698beb092a029c1d687010eee192c0b340a1808e2fb40698beb0172029c0678b211736125406c8be5075a02840ae816502c22d545c280d7043e2fa422d83d908021a42050c0cf1642034c5f580d917ca0eb40238bed1736125405c87010b32166c2e9865707ea028468e40d981b20d7c5f340d9819e2c845cd804717da034c5f580b901b22f9411183a507522fa41928f710ffa116c5c28161030a0a7c36d814116aa0384119429f892a16ec650422381a62fac1ed8b9b019e2c840238bed1066194432786370c8216543258b550446001c1a78291887a08ce08c8b688447033c5908b9b0c962d5405c80a70106088c0ae817182c2116c10f8b8481b32e6c0678b2101a62fac1d688330ca218dc3168e5f1aa62da408c8b54808f05c4590804704662f940698beb075a2e6c06a8bd717e2036435e423386ea011a06cc64f0b2a0362023c04717ce05c45cd8b211592034c5f583db0172206c2e8865103922f9411983f50c9a0e941d48273970a09a67b98be88467034c24c8bea844702e4053864b01061ca40b341c987b60eb47254171808e033c0688ac917ae05c45f282230e7e0722111c0d317d6011c0b88be501a22f5c2c3863f06e62fbc5f884cf0a6907261b98bee82e303445eb80cf1592034c5f58be7017200dc03485910b16195c0b8854117e105c60698beb173603445eb83db00b602e47ad83f917d212440d08b8500ee0614006c00d17e1011e0698beb06b62f941b38bef02e22c8406780d115923c9c5eb8543008e3d945f4417186ce2fbc1ad8be501a62fac05c83ad02e22f5c06a8ac903922fc4102c3dd07ed05c61ad8be501a62fac1d6836706d22b240b881f587ba2fc20b8c0d317d602e45f781710a8636da0e4c81b0ca105c634f86ee819b03345f8416796aa052e06b8be8824304845b440d98c96049c5aa40d381a62fc206bc15d02c22e140728e7481a7035c56480d3164200c405c806902962f9c1f180d917ae09d406b8ac900aa034c5908075173602e42c381670b3a06145c2414b82960d845f6414b8172036406b80d316422e6c0e48be5159200c47d1814b0b1216542c5805517ae02a40b38b8502c206144458171010209c43b88be9179e08e45aa83e31aea013c5f3850310b63a1a0b3c58701b22f5c06b8ac900aa034c59080751736059c1f183e117ce2fa42038e208297163c2ff8bd704ea052a0e4c0d917ae035c564805501a62c84018807517360d645f383e31f46161c0b3c27317c5052e5d5824101120a420a4cded1989051e0a4857c815f2b3c4bb408b8b66180463a86131ada27d46bb406d80da00b405784dd004a25c4458808b13da26dc6bd8aa31f1e217a057c06d137200b6036802d1b8612241f48c3a805b370c016870500d900b604589ed00da285c6bd8aa31b8600b43008c75090a29f45a28a64805b02bc41e802512e201b417f89b70dca0c4c0168a42820f0a6436740af936e00944b882a5011627b403680af0e1e02ac6bd8aa31cae2bb42c18a7d14ca085c1118a1708360e3c59f84a51532052c08b806b001502be0a38e308117) (ReplayFast.packedGroup 6 0x116c71383d717e214e41fc4005800a000c093852e800b0014015c37117c900160408003000a2fb40158b69024e05742488ac917360c0c40d85d08057013c002c00516d200ac06c8035970a000c2488d350b1a174c3268b9a805700145b481911a51005e2e9819903122f8a002c445000a10f45f38003007a0574248802b0106005c2cc402b821a0eb407e8bea800b00f40ae802b0c721664002808317ce0e941d58be9189e116c7108b850316039a015c15d0006124400bc5d306062e6a002c31d069e0f8c5f84003800600d45f280050056057400b83a5077a2c8401e80651592049c1b2811917da2f9c5b4843d0112020c2cb85b50c862e140b783b88113000c00b8005077a2c84040c0bd1735019669a80bb1a79005e015815d000600141f2800f082a0194590801706fa15345648bd70d4a08e4040401797362fbc001800500ca2c8401a8be5023a2f9c18e801717da049c5648d350112161a040c241047a2eac0298bce802f00d4001800507ca003c20a8065023a11141c3808102322da40c38be7087a011401a8be5063a016c0328b21007a01d401580051a7603fc07b8113028a005c07081a1170905160cf81af0f82073c5d5411d96420d841b28bed159234d42c685d31c422e1424b864c822725041e940658056000c00283e502cd00ae0028003001e00ac1de82068057000c002803517ca0194564812706fa0d945f68bef17ce2e6c0158bab0962044c2028e070b46125c5444113975612c418e8b21007a0f940078415074a0cd431480898c6636c45f8402b80ca2b24040800306ca2f9c0938bed02322da421e837d17de00ac69d8afd14d6139c679402b80ca2b240938bed010234ec0328ac91736000c093837d06ca2f9c5f6808102322da421e8bef164200141f2803500561b14119814500da064c2718b8502c220da015c4051dea35fc233802b005225645e287c1039901965908075000600141f2803517ca003c03280551a6a02ec2c5811306f20d8c5f3831d0296022408e84150a9a2f5c5f8827507c616840c18b7c811302ec032800f175602242a68415074a1a740db8e528297044c001837917da020469d411d800a000c04083a50d3a08e42aa82c10771044e5908d350b0e2fbc3198005006a2f945f88fe3019b3d945f34005819a0014027c11d17d9001601a8be5019a046456480370226162431580051642052c5f7800f0102033408c803517ca2b2401b8be9063e05dc103804f074a3a045d541778296000c0668119006a11141c383e7000a2c840b3c049079605dc1e4404f823232ac7938d3a800b052c5f780cd023200d45648be517d20c7c69a80bb0756161c34e8e530c4e08e425684b11756013c7438bcf000a2fc20a5c0cd02322b2401a8be517d20c7c001836317ce0f7c0a58b211a6a0eac2c3862707220fa40ca8e7682972fa4001836317ce0f7c01a8be5001e033408c8ac9006e015403d814b02da2e6c5c280c31f4606142c3859d07d2065413780b6829701240018363088a00d40078081019a0464071810b1912081c1618e0109e903365f4803517ca000c5b480cd06f20d8c1be8bed17ce2b2421e80371c8218f42c881139f462e6a066cbe9022603345f6411380060d845f383df024e2b245f7803517ca2e6c5f381118186133c6ad40cd96d2000c22280cd087a2f9c07ec365026903365b48be9006a2f9400180cd06ca2f9c72086350c72165462c8643170a03f40ae816d17362c8401e80bd1cd503f6001836517ce390431c8c590c862e1401a8be501fa0e941d58d57164103f6572845b0326087a066c445026900d6001837106da3302001cbeb00062fb407e803481430ea45904035806a2f940018bed17d62e6c06580a106be04645f38b69087a0f6c0c380cd0b9a398a066c6330b620d3c00981128143000c0a5813480cf032c0188d350b1216342ca85d3010636ec32683a504e500d65cd8167006a2fac0018bed092a032c731403597d62d2c09f800317da125406585d50cae07d41fa400780ca04d2001cbeb001e049c08e8b9b15922da40018be706b62f947ce85870b16189c0068b85000e2f5c0508b2100921ac45f8400d87de06840c98be9019a123a003cf9d0b0e061c02a80cb00ee001c0fa859c800f00dc5f1800f04f21e740ae8161164209346444003973604745b48187024e2b2402a8beb01960f6c033805106e607245c28077000e17440068bd700062c8424c864c8007049c5648b9b023a2da40c38beb0196000c033805106e607245c2807701c22fbc194843f069a1114040800f03f21f3c2c386330b62329c6688bab006a08145f483c1064a0efc7b881111c3908161908f6b0dce132c1578df71b72223a0fcc1f9079e0052003cbef069a2b2431b858b00d2001c26786a083932fbc564805503422fa40e4858b1a6a01bc5908f2703f205b465541c987b6194425c8bf1040a1fec13a83a507522f3c5eb8dcb1641019e08e8b6917362fac0938ac907b60d34065800f17ca0e1401b8f9d063a356c26e85870b1216442c585b10cae0724590822f170a05b403381a11912188c103422f800610fc0c38055019601dc0708ca70af60abc25586ab19ea183c80682d284472ba437a413f801e0e941d682071641036608c8ac88103115c5f6808117d603641118be510e608bc5f38383052204fa117c36b1592))) (q (q (ReplayFast.packedGroup 6 0x1141e1825e808b000c5aa802b1642013c1e08be5077a2fac5fe83a500ca2e1406f800f00960114046404b80062d545f68425007e010c0258ac917563e742c4862b192e0ce407a81bd07f9013e0018b5507da01945c2802b1642013c00f804307362b2422d86c91735013e05a8be500562c84007808f008b05745cd800316aa2fb40328b8501be345c2d5818504ee2fac0278195008902d60158b21001e374c1df8f611ac202861838f0e810301940158b2117da000c5aa800f016a020421280a0816b01940158b2100062d54007803f01432f941e08dd305e63d82040c2e300062d540328b85173601be06f815f1cda342a032c02b1642003c235819300ca05741828157003600a40468d7b0c4901960328beb17da00ac59083ed08d638a45f2800316aa109401f806f16d22e6c24a8a0e80df00ac5908da1026e00ac5908b9b08d61b0c1f68e2917ca064c00780b700ca2fac5f6806f074a0f140408625045a141a040c00316aa109401f831b064e0ccc5f3862d0ca220ca037c02b164211ac36183ed183235ec1cf4065801e00ac59083bd08d6064c3fe81a500a300a400f815b1af60242015cbed00062d54007807d00722e6c05e8165002600ac5c2846b0326312c3968be5084a01445b48c2b09220682028c46b07ca368402886c3073e0bec1168d5d124a02d2015cb9b00062d540b2801317da037c0c28045032a013c2d58d1700562f942e78c4b0b7a3152027c5d1009d011e0b28b9a802701940098beb06ee2fbc0038beb0026000c5aa835f17ce0f6c1ba8bed173600e4037804701a5019e267835080cb2b245cd8beb00261264033401397d62f9438085970b561bec564800316aa00e40408bed0026108c05080f101721c042cb862d0c6e164c1d6807500b6019418e8115066a15dc0d884df055232e2050c00316aa037409040138e02165c2d580c10072034400980f281031c042cb85ab0182109468b801301a101be1ed800316aa00e406983a917d20e9424a876f0ca6174c32687fd170901961ed83ad01a501465dd87670d850126024837b159101265f380490b0e18cc1b68be506f22fbc7f18bf08093030c0018cdb16a900ae0018b5502be037c5f680491a2e00ac564404f801e0f940018b550b7e342c0278bd70dae1312027c00316aa037c0c285bf0282116c064819909220f94247404980062d540c28d1d17d6030c1388be51896116c3644045800604c2020c0c9032d00f60018b55032a064c5b48b9b170a057c18140359f3a337c3bb40078a722fc2001c04900062da408c8cc08007000c01480351a8a2f9a002c36517cd000e086803517ce00140018041170a062c0038ac9008a00f408583650dc900f65cd803517ce013c5f28049000a000c248800f06ca0dac5f58bef027e032c0288b21007a058469340519912081c0e282bd1151001e02480068083043402b803517ce013c5f28049000a003c1f78193060a087c05b8be908b609bc03d8b9b026a061c1b28beb07b2032c7924037806e3e8a01ac04f0092000c6cb80050006003c01a8041164232240288b6901c60fac7ee4051806a003c002804116423224290800308f201245f6804f17ca10f42018beb07a2088c0284041806a000c020840317d500d60278be5000a003c1038b21006a2fa41d5806516d20464564888b1a6a161c3138729173606540b84065806a2fa41ef800f000a081c590804f17ca0eac01e831d00922fb40018491087a34b431a86390c5619ac19a80c508a100d60078005040e2c840248bed0006124401a8b69087a2e6c028884f0c9900d600281191592368401a40519f222e12020c04917da013c5f28005000612441ed813f018201041fa8ac90ca2046431b8e5f16d1013e032804f17ce01bc1df8be8809f000c0328479086215a402880050646013c1a5835d0102130a037c005001e01941e68b21000601245f6849107be0c840378ac902322da421e8b9b069e02f42db406f87be00140078065079a2c840018d350b22195c037849d17d501960248cc100ca02261b88bea8103071c085406580920fc4032406f80061244063806f01420fd2032c4a10005013e00280030922003c0278b21040e1acc0328bea80df00143598beb001e081c0018491018e005a032c00f06be0d745648bef018e005c328858b00de07e4772404f81c62da40728b85000612441af835d06b22b245f78beb009e05845cd404988b2000a020c0050006124409f8f9d19be1ad2002c003092205740028b2102da2e6c5c2818500ca2f940208beb019606642e8858b1f3a2b24024812717d901260018b39008301945f2800516422e6c0b68b85030a000c0ae849100822b2401b80c319760662020c003080601945f2800516422e6c0b68b85030a05d4024815d0006003c048804104ce3132020c23909222f5c06481990ba2175c1308c4d17560954020837d179e2fbc0f481a3037d01960028b21173605b45c2818502ba000c032808101070dc456440818922030c0cc85d10b1602046988baa81030f1c1304065800611ec0328ac9024e1282032c00516422e6c0b68b85030a000c248815d17d6032c0cc85d10b1605d40078d3117560f3c7694017874a0f0406783f4800b2e6c0028ac9000602ec0ae84911a6a005c2c6404f831600c405d80651a6a0e941d485870b222fa42dd86571ef2) (ReplayFast.packedGroup 6 0x3264ae80c912a5034e298897e81a330cc4bb40c9819224fa040c08111a5033e17f8f0e819b00940fb40cb88f216a2064cb45063102f645a80bd0631031e7a484c28183210441087f3104e20247de8800817b0b644dd40b9902624a205ac56d05d902862538c10811f38144f7408b827a022a046c50f0fae3d7a033c1a900cd02263f98841106e20047c787da81071fe45e640818f7e26ca033cee10aa1019628c84731c29015623b870880a3086415684a70a4a095c340823a809715cc4234049835a1e7a023caff0ff9010e3388617150d00f60bd81b4801b249c431800d009600f44b78bd90f6207540268051009224bc023895b0fe204f40f2803d0096144402189490a0a35942aa838d02b235b45a48b8f0ce212f435d8b87084a159a006c03d05fe391c417800d03ca30dc0d689270086252418a896f17b2254414481d508920844666856680970c64024892f008e256c01e8043129220bc493804b0fe204f402a86170ce2114c77f88cb127a016e17f8c6a80ab01244978927055a0c640218949008e256c20c868d094e25ba025c82f02460c64024892f008e00f460f817b0a3e06d460988cb046a12ec10c8ef7182d012602580491af60c62025c03d00920c64288804b05f63b4c4174051933220ba025c04b009f0b5c7aa404d92c606d2025c043129220fc41787f11196012418c8047007a010c0258e131a2a06b41948a630cbe17d426b893d13863d7a025c049063200f402380430ace1ae432d8a6306520e8c0d685f1105e1fc446582f518d624f4333809e809320bc27b8123008e00f417a8c6b18260bd40218949008e256c20c845d12a219c422486bb1e1a159a023c485105d01161948d14808720bc378803c80830d1468a403d84b225aa01bc4551edd00be676808d1a8200ba01ac4e3197100ce33c8a28805737d4277401783ba361a008c00f084223a2007ca37001e0044009c2970af21c1a008ca3104b228e2007ca39024628d451984a7131228e45198887004a250c16f81b31d6e3d14363832b0c0e2874347843f09b1003623c85a28013259c45382d9135d001e1538fce8007000c5cd40058b1612e2001c02b17d2000c1f08bf080072fc45f1818900562fa403d800316aa0a040028be5000e2c8401c80bd001a020c02a8008800f2f8c140818900562fa403d800316aa001c56480550066030c004cc8b1f45001e0028be517c60a040038bed06be2f9c02d8089031200ac5f4807b001e032c24a820b1a32195c0ae80171ac100165f182810312001c5f6802b17d201ec0018b55084a004c564800500ae002402d8b6917ce00441d3836517d500460158be9063e000c5aa803f066618a431786270b5a0e44079845b02ba057c5dd8b84800b00ac5f4807b000e2fb45f181890502004c5648011019602f40648beb16422f5c1be8bef006a18a43198fe3000900d60158be9063e000c5aa8425007e0cdc19984b1074a158c5d5401180562fa403d81890502004c564831f00062d54212803f0b42167c6b385ab0c5a17b42e68333074a0eac59080431aae30640ae82390082345c5eb80111b9608745e7401380aa030c6458036801b000c5aa81650025001e003802b17d200345f3832107be000c5aa836d06ea0dcc5f58ac917de032c01980690b0e18cc033400780562fa40068be707be2f94003837b06f22b240888bee800f2f940158be9001a2f9c19083df17d6032c1d3800706fe2b247ce8d5b0b0e1644313865707260d5c2928bf0800f2f940158be917d60e9c0658be717de001c1ab86510c6e133c08a400d80562fa403d800316aa0d6c5f2803f063e0d845f580cb07b20e9c1b4836715922fbc01a8f9d1ca612442c38591096216ec313865717560e4c0068f5b15e613dc5c284ed17ae2ea406f81851a163b0c373821b179d00ae0018b5500562e6c01e8b2102ca004c1b0803d16422e6c0018b5502ca004c024802a807b03340018b55173601145c2815f030a01dc01e83bd17d60e94025804717c5012e1ed805b019633842ba8d18808b00f41e283c302e60fb4007846b060a296400d814f011900f61f68b9b0056000c5aa803d17ce313c710845b06d22e143648ac8807b00ac001803d1592355c60c8307008a126c0eb8f0f08d63bda022c03d1592306411c8d5702ba010c0258beb07b6016c5cd80cb00062d540d08b8500ee037c0c28be30f462f3c6e58bf117ae0a04657403d80962fac1ed804517ca0c7402d8b9b0196000c5aa803f071a3e746ad85870c6616ec37a803d092206845c2807701be06140af86a70282342c2bb8c3508360a9c2558c6e807b012c5f5804517ca3e742c685d307b6016c5cd80cb00062d54007803d016e09bc0268b8508d61ff4028839e809b01dc0c2815f1071012e5cd802b06c20122023c28117e101160018b55008a2c8402580470025012e1b6802a808b013400783c1011e0fb47148475001e0f046e9804d011e0c94050839c805700ac590804f077a0f041e183c5160e013c0158b2107822f941de8beb074a2fb40018b55008a2f9c6a9862d0ca220cc5cd4045809e00ac590800316aa2fb41e08be5084a00fc1de83c5074a02040328b8501be01145d5804b1a2e16bc1b5863117de12c419c404b86d6000c5aa8bab17da2f942128bfd17de13242588a3f138e048c09e8c6314550116027802b1642)) (q (ReplayFast.packedGroup 6 0x240438a41b18c2a027463f85c300aa01dc03a87370d9a3a846c081ad08761d320d7c7191ada1c6a0d2c25900a9068e2b88054833f10fc2a3419780ee01ec03a866c80ab065c0d186d9035e1f240d887b9166e1f340db871100aa1df40d2807700ea01e46c085c70bea1a5c38b824480ab068c36c81b70e2206bc3e4819703621ee40df807700ea01e423b80551c2a1cd43ae8f990c3217d4323819f1762091a0dbc1bf032e01dc03d82ff16761e5c0db867508c106de0cb81b10f722cdc3e681af0f9201e434c8ef108c906c60df81af0f92065c6b88699036e1c4417f81b1108a1df20dbcd710d3617e40db86f8837f009404b41b780ea01e43c341af834a068c36c81af0e2201dc03a80790562025c0db82f50eba027430c861b0bea191c2e487611b021ee43be819f193a0e8a0dbc1a30db2065c03b807b00ea15bc59d84770f2e19b43be41af832e0bfc49985150efa06c430d81af1af61d720d8c19700ee01ec33a8d6d16761e5a0d1c1a5032e0ac423d8301012e15ba0cbc07700f601d40cb87ad0f2e068c3be8d6d0ce219dc302865d0b96009439a874b1b021b6437c8eb70e2206c40758da30f1106c60cb87ad00f601dc3cb81a30efa35b4339864700ea369c6a7876b07e61f320d7c09d034b009439a41a3832e1e5c03b807b08c21eb42fb80970e6a01ec03a86710ce619dc30286470c3a02743ae82f51a1a1d2c3b586f907e63adc3e68d4f0e21066623a8e14832f01dc03a80250f5a1cd40cc875d013a186430d85f50c8e17240cb86d91b0205a404b877d01d610dc0cf847118ba1c420cfc32900f601d403c87610f723a141a4876a832f0c0401281968333009417a87890332395c36c41998e6a01dc03a8097185a1df407785c51b01065e04b8e3c8323072c5a9418d88e62ada0c5c5a71261062612c87ae830b0acc0984177856603fa0bac353021102a605380a90542104c6e74173985e2ffc0fd8ade82e306ec19682b70c0e1824341825c82df0e547ef8ce882db105c1568cb882cf075416c800282c70a3c04f416185ae17dc0b08119839604620b0ce8f01d605140d68b370bee0314091815f8ace1ae463f82bb0ae204c2062c445001e00bc2fb80c505ae04640af81cb068a365a0afc2ff108a096c18a41198cf204b2062c02f001e1b942228cc106e2365a017c025001e00bc12c80330afa0312081c2ab1a09031609685710396219c442402f805e003c59b85710aca19e42d181ad004a121409880c5144a207c5338a01149e351c077838f0576320c30040c5804a04c42428679089227e45168a45168a263c6bc8670805f003c782847b088a128462b8489090a19e43b48b4b0f6e104409682bf04520a4a007c025005e044c12c8a29018a003c180817b036a06b42b9857100222bd4224851714aa38f408c40c585b60882007c02f1d8200bc012811304b228a440784f30af226e427085a31d4e239403f85550ae60004077800e80c713cc760402f888a1e3c12c8161089600bc54280c5004a03fc2228e2f0f5e018c0a980e514da106c54184a71c2d018e15282db08963b342d181ad1506227c30184a703aa36cc195402f971611140b1815f08fa018c4ff83490a3a040c439802e82c7058422580c5088a05140d6802501fe15c46a781c115221ef45468a73094e1cc20afc02502c2112c07f80c5088a05140d68ea10c0231d42b882590efe1d7c0af8a91168a29ca0b0c2590ae61dd43bf8a5282bf036c3bf8a0682bb13ac03640c58f4226bc0628fb50efe269a0acc57501fd053e408899a8297128c0a881bb09c637ba0a2cf6f036905067218108827f105c63084a70cc23cd2090c121170622da09bc121170503e616c87e881b7036c07c4131801a25da093c30f1c3104860938b4b05c2049c5a582d710c604842ed888c824f22dc012886303ca048444684770fb219e42d181ad003206a4576887d198a18042428c751136199444a4121916e225409087d915e2198c3058f5d10e9048620f8bfb08f6048409185670d72196c337847b060212142ec889a824322dc12c88ab0a22266470a87d910fa0cfc44a411d8e0e371a08cc99314ae292c1528eaf094e2f22046c08d1d31045677389ae81ff014c07f8d4f12c904467ca8ad081ff15c44b3405392ce014c07f8111002620ba088c1110ae215e44b24111918a258402987ed024624dc0da857112ca3a9c03f891f1d3621740ea881480a715c44b2811502223d7c029803c822b09644af4111918a0424072825912be247c18c89610ae2129c4b2851702f63eec1328937002226a44aa40ff818a257a05fc38f027a331c3008c7508c100fe0de84a5054e08646628b57095e181c300803f0bea1a5c3098761048613f42808d21017e058c1d5828107c206342c2402d841215d44d780cd05b21fa401640fd82a23adc54f8e49123503d675b88b681e70b643f040f185b226f2073c51f04d5039643c80251256277407380e513c1039e4f184e912f6075416c8eef0ea21d4c12c89db01e2195416a818f1a9e235c75b86070bd21a3c7a1828d05160c2431080e70146277c296897281e3180c0d68b3281cf278c274897b03aa25ec16c8d4f11ae3adc30385e91e860a2427980a481cb15c44f140e38bfa2332070c8d3119a23cc59387e481bf363441040dd9232149448d40d9862a0c4c14482d70421) (ReplayFast.packedGroup 6 0x3760a4848501ba05b46544185826226f4535891b153e1b1c0cf850c82db01b4242802502da04c44de8a6b12360a940d98eb70c0e1a0c5888a9f0a221d7c71e8af50e0505b6242802c81bb01b40a48485004a00d406e8ca9005a04c44de8a6b12362a9c0ea8eb70d8e129c30386010d1e3acc21f84da81bb01b406880dd02a6055c4de8a6b154e3adc25386070c021a0c7598b11082e2a7c3af8a4882af14940a741538242149445a414f93760c6407c89188293050c18a40d39d5e02e4069414389161234324411d84062192081c2fd0309038e2b887c6815301b44d98877125225fc0dd814900ed017e3d582ba80a715cc029405d9c92147c26383451586120a01ac025006a017409b805f0349024e0a9889c80bf009401a805d05ae2d2c05483131eaa0c5c155814f0ad60bfc0db82a31dc6017c44e887710ca1f6c42b813d18d219dc30e84531aee083c05e405f851206dc0a9805f05b2234c40081b3027a31a433886730c0a17d4069809f049202e40d8807d07a9017e20d8157036e24a446687f303160ab463482e90cee0b2c166861d1e5e114c1758445017a085c250805f0dee142468781cb04f5017601a80250f2900d616b80250206396c16b831705563a7401282d700da053c5a580a91eaa06dc01a889d10ee1f6c20d8e170946129c45680bd09e6023201ac02505ae3d540db80a90626024c0818b4b00da053c7278153083600d42798579071604746678707036205b405e40358012053c3fc81cb01c6017449489b3054e00d202ec2d700ba06542ef40e381c60b6408981968127009416b8103001201b40a78e4f169602a40a1809302a61fe420d8445004a065c22b80e2832f0b64466896d1622138c65c867d059237f2071c9b31322234c05c8cfb1621024e0a1802505ae038c7278b4b0152145c59b845709e615e408e848301261c1c1898e15199e396c036840b02a606c405e81b702db0154253838f054e35220a9c9a505b225720a1c143004a02a416b8b4b1c9e038c0a781530a2e2cdc22b8579023a1c1c24180930ade38546678e4d0fb6215c0d88849017a2cb443f4153888a051c3fc887710ca1f6c152879f08ae223a0a1c445004a0b5c0a78e4f1696115c27981470ff221dc43287db18ca223a071c2a1062d02a616b8025035202a40a98146815306a401282d71c9e013c5a584850286054c3fc81cb01c6143c2a581e701520ad4188848b091a249432480b71b9e08ac1bc837d003207ac69d8df91635054e279816c81c7009416b8b4b009e053c2428009035e06a4727814303621fe40e58197011205b4245848d062619242b5855306220de458d815300fe038a0cbc2d7035213740b6c48b091a065a0a1c06d004a06dc2428009029e101467281ff0a3215e405e81af0ff2038c6e6808902da0a9c0a1879f147d05b6494894b02da25b20dbc97f12620b6443f41b1927e220c16c8984826f04dc09841af888a111c0a98efc8353009424281a9035e0b7416c80cc835f04842b881a483533ed442380088347068c0d488e709d2070a0d4c12110ee139443841a3834604840d282db17b106962ba800883470b7416c8f02829f053c4068802829f053c43541998aea04820cbc3130c9229c20a2c3e91c4504de078812081cf1214544409d85fe039a04bc2ed02ad01ee1968d8b1dfd01e629d872280ef138c6ce4075927e1fcc03f88cc80ab0c6449f87f312ba24c463688cc80470154011807500ee048c0d2809d026d01de02a825900aa01d404e807b0a1e025c011807700f200943928b570eaa0bd47218d99081a1dcc3c087850892159a04bc09700ea015412c809d0046048c09bc0c50acd025e03a805504b202740d6807b0ae61e6c206812c80f7068c02a813700eb01ec02a8097025a29ec011807b00aa025c709812d004a068c03a87930e5e05ec2b386d5088a065c0a28778812f01ec0d1807500ee01e40d681990f26009404b872f05ea2d5c3ac4199835a01ec02a807700f22cdc012857301fe2d5c0d480e4812f1cbc02a8573012e1e9c6cc8ed30ef2065c36a407b804a01ea04ec0550e7a0b74376407580ea015424281a30ae61e9a03dc05500f60b7416d86de80f70274370407580aa01d42bc8259033101d603a848500f601520ccc0550ae612143cd407b8ae61ba203ac05503320b7412c812d00f61e1403a407b80aa04b401280230396089c3c284850ee6159c226879a80eb01ec03a855709e6145c1328e0d0e0e2cf20ccc055090a15cc39d409d80aa0b7c38940238d72068c04e81af0046009430a819908e206940d880971c29066630a85c3034a01dc03a872503621dcc6c086d1012e0662011c6b9004a008c0d68c7f00aa096439e8ea10e49008e337861500aa008c12c81b183a21c92011c05504b20bd402a807700f61e346b687730046168a0d7c055026f09643d9409d804a027435c8c7f0b8604dc0d4cd4f035e145c70a8b3705ea390c27f857900aa06d475387071aca2c040d484690e8506be59b8140826f01543978747035e1c3475b8136835f015403b80751d4206b40da87210d961b546c08778813b1ae430a8c7f00ee01e401281af0362027448087128363009437e87150e6e3adc37141af804a06c428f80250cde185403b807b0f161f4c0d7809d0e9a35b43a741af80ee01ec0d741b18c2a01dc03c81b10e26)))) (q (q (ReplayFast.packedGroup 6 0x18426e895d14fe29e444e8f8f134901860788041011a018428d8519004a257453f8a79120606f403b8bad140a28bc75a8fcd104d01de012895d0a36240c0de8519140a29fc53a8165145e01dc52841658ad229fc28d890308ae00944ae8433086a269419480eb054a0bda03bcf31040101860788041011a29e42a8828900da00944ae889d012606ec27180770d0e17ac030821081e7151c44e408d9a9e13cc0b2808d004a05b4005828912ba240c53f89d9113a03cc4d2416d966e0094599877f12ba29d441389a514a206b451782a50b71059628b8b371c2a05042bc877f09050106020816d09e615e42a580c50a2e353c2d18067035a05940a78025006a2bb4024c5670ae61ae463f804882db05942b9825914d9053e0a7878482cb3f342208259035a059459b802513aa255c4118a4d054e05b451584490f3d05b659b80250fdd059659b802503be1e1412c899f12ae208c52682db1d42182430586610d822bc42b38a2b03e20312020c02512b6063c0b282f504b2268c53b8197036a06b40b68a4f023a209475086090c1619843608af1145a01046cc85670a2203120cbcc6b02d905960b6802512b6063c33c8164831f0b6c4d1416582ca05b62b98a7282cb096453b81b5149e275c012895b035a331430586c10c1219840b28567008234545658a2c82cb009406284490a2228b442286e50a0a321c624414f89ba3f1a096ceaf12f103c62b880f082173d4c24740f1821603c45858025134a0a940ab88270126053c517812d1eb9055e22c8396825b181c347812d14fe22744d2853300d9053e01280930de229e403687a5113904b65858d7b13b204b453c8025012619e44998a2f140a0cb4559889c825b0bfc0128093029e0e8c6b48329145e04b44138ebd164e26920a7c025012635ec4ec81ad198a181c2f4889d05fe269403680d989ce06b40ea80d8825b14547698b0a821703c42b8810a823b26640058ba9196d042e29b817700d903c6012857112b9030606081f3041a3022060cbdf183902b608e87da813b051c43b405582aa067405b403b89ce14dc0ea80351d3a000c187809d05de015411c80ad019e145401085051b8a1bcc1df83ed098e1bac27a818317422edc5c78b2900762c0a056c2ef016e14dc01280ad01820c642b88058818314dc0ea80250ae2129c29280590182062c5c840ad816e139c29b802518f202b42b884a70a4a01642058dc9126102b6382853704a501560ea80351d3a000c187809d05de02dc01284e70a6e3b8c151848f015a03c402a8c6b039613d45fb8bb7181a2f545c787eb0a4a0b944f240559dee1ccc2b8853700aa055c0a780f902ee06142538fbd11c503c66da8f5f039613d409687f9176d02b605b82a31dc6123c1778e9d006a00946e28f4b05061bcc7a7801d004e1afc7f58cd50dca04b4085800110961fca04ec1d5006a3a74001830f016e14dc6d68a5903262bb410f8283013a3b8c2478feb08b204ba04ec1d5006a3a74001830f016e2964042c57100df01b429b81d505fe038405b80251c6235ec5768f530d9e016410f824d0fe603445d18b2b02ca2d6a02cc2ff01c202dc03681d50116139c11c81070d9e0a74078809d049a01bc7188f531b5a1d8c0d081450dd601741f784f517ee2db45db8b4f181a01646038b29031e06e4295808480df0bfc045806d03aa1b3c05b802501c20a7427380f1013a093c2b7824d05120b641528a590f4a02b403785e50d160854299816c815b0bfc2b780ad0a0a0efc1f684c70dd61224544416d846e210454e80270e3a07b42188af6813b0b64152806d15da008452c87a500de1a2c2998a9d1c92045c1e6809c80df075416c82a518fe19bc3498eaf1bd606e40b684a70a4a3bc43558bf917462e4475e82e500dd05b653f884113de199453440f185120b640d6821115f61792070ce9d062902be56184f481170bfc03689bd0242075453580f1004a02dc540841b0a8e2a7c724851f01162a5402e816d035a2a9c2378eae8117210c0788477015e29246f58b270c0e0ca42f484c1098e13740454001815a01b405b8177030a106c0ca800102422a544de891b0366335475b83151436181c1448cb0800301b401280350002215c469890d09ce07542a389110a2236640fe80e11bd602c61948607098e17a4045c1ad01b100060368195004a00d40008877135e0a3c0d98cd5130a027c2f98605057603ac74780b8800301b40ca8177004a00d415280f90162229c4568cd50a22025418a8df91b320a8c08e888f0002022c10f82ef10fd02b603680b702da02b40cac8010fb61f9407c8842815b01b405b816d030a05dc01a8025015a04f433286710cee181430e8cc51aee1fe410b8f5e830b266c44b88fd01f229aa0bbca81134a227407c8902815b02dc0b68025092201b401a8575024227c40c282ef0a2202b20b6c491006a35ec5bd8b63092205b40d6805d1b3e06ec0cc416d998a180463a83310cca366a0a4c8970fb6223c06ec0ef1986368c4bf8d7d0cc502de06e848b062a0a6414e848d016d003e06e8149006a003a024c0ff1dde05da007c259090a00942b88fb50f5e20bc3ba82a51c9227ac00787d308e204b43e18049146d03760a48485006a037412c816d02421ebc4f5812d035a003c44c8025026212142b386b918fe3a847da400f98721c2c007416d8ae2) (q (ReplayFast.packedGroup 6 0x2bb44768cc50c0e17a43338210802700740628259002628a200ec025022601b400e80311a76052c0248d72803b00740248a88803b004452d8417135e01b401281130a8e229a00dc4e10fb900560e58082801b003c43d800c801f009c0068d4f0036007c14e806b001e0084062400f804e00346a7800f1a2a006c0d6801d004a396c060400f804e00346a7801b003e147c00a829d00d6070400e8e490472003c01284bd06860d1436e8f5f0906048c062803906ea03dc7a882d7006500e65a08ba71e2a03dc3618b5f16e600e40c38e70803f1b3c006401d804e00346a78aed0036092c71f401b836a02bc7c2400d804e00f459b804d036a029400682f509fe018c3fb801b00a900360528027009a06d40d6803d166e003c0128045003a007c04b8bb31ebe0032022c027009a06d401280450a22335c2834045814a0094013804d036a06b401e8b37001e122400684770dca11546cb85df02c20dc409a400d818a15c400682fd018e01140c782db00ee263a063c00d018a048c0af8aef10090296013804d036a00f4007830108f63b4c08e8c25091201c404ccdab0015025e013804d036a003c11a85111929018e0128cd715d9013633c803c808b003416d87fe807b009c01e800f009a018c0228027007a004c01282f509fe01346b287f700a9011604b8f5505ae011204bc02702f606d401e800f00c733fc7af40458ae6009c0bd81b5035a00f4288878b0026003c008802501fe15c47da8af51d42182430586610d823cf40228566807b009c007802502460314031877f0ae603fc04b80e5014a2bbc04c81ad007902960128e588133004406281230ace1f8c35b880b1056326c4164097804e018c3bf85730022003c3958517018a048c7aa8aed05ae2cc42b383291e7d018e0128e2b004a003c06281230067159c35b85730ae220bc1298fb501c61dd45ba8a72804f009c1808033012e09640198d8f00c5025e2408d2b031101c60bf8e1b0301018e01284088067009c0ab8025028e0462017c00b173a0a8a013c02500e210240138071001e0964031802f008200942898147012e053c3958ad9071a339401985670d7219bc50f409780c60622038c06304b2363a031c02f004a19e422c85a3067a24cc11280c7039e018c03884f502dd018e0178025081e3afc20681da805f00bc0c4802f004e009412c80970b4610140318ebf15a5025e0178025004e09640d680638246031409f402f804a00bc2078679028e3afc0ed402f804e096433c8123005d009e03182f5001e009404c84ff1eaa0b5c0ed80a5012e055401382310cf21caa052c19309fd026617a831305ae018c012825903b6135c72187ae80c735ec04c85a300c62bb204cc2f5001e026420183fb0215026604c8ebf09e9026666587050311018e5d48e3e805f0094062867f0b4606b401285670d7215c463f8062801f040c088814301ae003c0178445018a21cc11f854b06de373a017c1030222050c052802f04b2089c0078485004a15cc5a38098814b13740528122827f15cc04cc09901fd044624280d7001e00bc01282590ae603fc4d380e5002220a452982db067d040e01784850311035e017848504b2002c0a187ae818f00940a34099934e05c4072402f801e00bc024cd4f000713cc001402f809206d40d68485005e111401280d7009206d4017844509ba345425f813e80931d7c242817b068615e468a86850091018e081800c801f0bd40074049818a009401a85670d7201243e1402f890a0444132802f09e600d43e1802f09e60094242875f00c613742b386b90093196c3ba8a3715e220ba017c4850ebe012401786c50686152c760404982220124091816508e62adc063809882cb0124088813f8246152c70981ad1a2a0ca4132875f090a00945ec84f103460a1c51b40c7818e3a640128cd68093012417f800e809304440248e1508d213fa024c48500920a540da40498092309c0018d82809306b401282d7009104462b5800e81af38ac060c025009102ee49481d510c9024620d809280cf03bc6ed4053806a33241094005854a1e92001ce550a2e000c1b6854e8007155c28b8f13006a39541a380250af202440098e371a220ca40b68165166e1dfc2f180031a76001409181b5035a019c5768052800b01b444b8877111e22d409f8864800700d4002812300da000c0b984cd09a2302a001c12300da00d403480031b5a030405d800b0fa22ac421e80de81770a6c3694003800600940898017024613fc05d88ed0182035c3e88bf317123d3c1728bd081af133421e80a111f903065b584cd16dd001600280c500d204446018b290006300406b843d16da36b405dc11b0d4605e43ef406980da04540ea80319a7e266a002c17315c630246148c311682030413e8031017619240348183000905c616d8aee8147174c051416d8a2e130428b8d2e82cb145c0d381e080a7014c577857301c900fe07c888e8047008c01f409b8046026a051c0230145058e011859e825b03942b98b6281e73f542b740f1865a06ec01a81710ab6157425b8bdd0855024e3098c75027a20646bb408d83663d1a03bc0ef15520ae2030c1b302c501060788041150203c4020808d00c229e403b806d004a25744d2840b01e501de0468a7903e200944ae889d0376024c0368d4f1c86240c167812c80c303c4020808d004a) (ReplayFast.packedGroup 6 0x1e0028003000e103400280070a1e14140018017064a004a00bc007000a000c207850f0a0a3d944e8840f1b9e03542078dcf0a1e2494009839909121b5a009c50f090a3252003c003090a0104205806d000a002c22c86791152001c15280130a8e27344414013915213d40368485153e22b40ea80f9122208946bd8eb103c627a441b813d01de2e3c3e58b58800f000c242840b00da0014005802513662614251803503b202a44098aed1c7e08b43a04005801a001c00b88a9001a001c00b84f50006005c244800d000e004c0368005090a102c0058679003610441ff801f15da1b5c71f401b8036000c33c84590912003400380130016009467e830b19f200742b4856d1a8a355c05a80f30626038401a8959023e02a404482d101de2d0a00dc0030cf2116400b8489001a001c009806d000a1214205800b004a006c00f838106160ca40448035164e02a200fc06d090a0094208863b006a02a475986011eba041c1498194803b116467e8cf90ada121c03986d70629006e001867908b212240068007090a13fc5768e3f05061d0431d843902a9005e009800d00da001c0028003090a102c33c8041002e26cc4f38b2519b9005e0018867001a121400386790026102c0058025002e020413689850ac23f3405c401790ce19e4006806d000a009475985470cfa1fe445a8e911105004e006806d000e001400184850816002c012892912da257418c80130262103c33c8fcd1d7e009449f838f119a01d43bd801700f5004e00680250632001c4b6806d000612144ae84df0a4a19e47d78105127d001e0018b3700da001c55384a700062cdc24280250262102c4de8eb30c02004c07a891a8027009459b8131147a022a003c003004a001c009801b003a1c14466401d80061214205806d003a1c14469401d894e0a9435486971c120e3430f401b8e0a2462009c01300061214005826d004a0c640038919147a210428f840b00da0bfc45a80bd09ce075459380b11eb9004e0018485081601b401280131252257449f8b7110c9004e253848500260a9435586a90d161a5c2998ca51c11004e24289a515f22612003c003090a102c0368b37004a001c494895d01a20c642538013127e0e3c259877b002f04e427f89308027129c242802518d605ec17a87f303162184498400780061214205806d002609b44d2852515f22614635806d094e05ec17a8801000e25fa009c003090a102c03680f9054a003c45a84a70d521a5c7788e0904ae085c576808e801f19e4001400b800600940058b37001e0034036894b1322292401f88f2801f0034001800b147a147c59b8485004a01b42058a2f12962644524881700b627ec447803500de2dc44e58a47044a024c3008eaf035a2a5c0148c948017000c2428025001a01b4205894b132228fc2a3888e8007003c00140058946129c54e4003800a0094005894b002e04c46a7802512a6105c432806d002624fc00182e712d9004e01288cd00da2194009867b162215e44b64013804a2334494806d0c2e19c40098319094e006c49882ad0ef6114c2bf838d027219f46b18b11031625b40bd87f2803700944a980650bc213fa009c519004a004c4a94017804a002c0ac401383fe14145bc895c801701b400280130036007400f8a5b135e229c07c890d002e283400580e51af601bc5498e570a4a129c7de8a74802f009400489af0e42063400b400b94b60094004806d114e26bc07c890d054a14dc38f811505fe038400581331e2231846ec8d1b094e1964331865d01d61f4c549860d0c1629d411282d50566010c08681ad027203a454b400b941a24344d782a5114e0ca41978117035a1e7c0298d1b0d4a207458785630015007e2ba801a803b328c00dc01300360124524401b802601b4002801b024226f453582a5082e0074171801f154e129c34686af0abe1a54330860b08523adc567891b18a60bb472b8721042e2a046ee8a1a803f29ac4de812100da13fc17a8d7b016e04e40bb891b18d22dfc75b401d937a01b40908025026e29ac54a89f101ba210c00e851102f60994540801f035a33143008c75186a0e34282401f8a2223ea00ec2a5154e129c4598f110c020ca407e8cc50ad22ec200dc0490025005e418806714e9004e0028013147e2a246cf801b006a298420b89b3054a01b400e8d7b153a129c2af860b1eba005a00ec9b3054a298401287f90f3e050441b401b80da26cc45681d5006a298420b8a89004a03744f48837198603b42ba8a9f002e1fe40e58eaf0c02182439c86610602038425584a9084e2e540b38bb5013604ac55e4017991a20da009c013006a0a9403684a3000a005c4538897111e105c00d814910fe22cc6fb8601065a0acc4418c471b5d006e4478897114e0a9400280250036220c1d780ad1319006e677806c802f052c036401380da128c002802510ee26444d7899b006a06ec27185a5130a004c2fd80a88027264405c805e800b0094089801315ea003c0368d59002e35cc69d80350009005e0128113001e01b400980171ab22bd469d818501f2243422388f2802f0bfc00e8017016e017200bc00f0a3e007469d81171586006c6ac806d00262bd4132804116e2005c28f826511e1007600e824b001634ec0078d590026009402c8112803b004c57a800f00da34ec2738069006a06b417f80250226))) (q (q (ReplayFast.packedGroup 6 0x7400a80e5023614a45b3812500ae061c562819b0186028a072c079003604c2071c4f51152002c0c8403782ae00da00dc1bd1bde006a06fc7d5000902fe06a8434806f000c01b8017017d00de06f804701c200dc01480830142000c09880cf1c920c6401084a501562b04292806c81c3000c05f40df80061c1405f40dd88b6056a020c46d008103660a6804081af11d402040d588e20102045c003011500b629b802c818b00d427c40bb806a074a017c157005d02ce01a87e6814f00d476e4067806a0842024c0351e8100ce01a87a48053000c17c8033005202fa019c003017e02846bd8031000604c4242804100da14946f186990cea0312001c003106a353c0a08032800700cc6a78003106a390c27f80491c7e15246a184690326238409340499eaa00ca001c033009220d422b80028093012467c8067106a000c2b48435024a3d52033c54f0093012405380b3028a13fa024ccbd1c7d00ce0198ce5000900ce03680250066028402d80a91a9e029475b86070d062c4402480208067012401280331a9e002a019c02100da128c03386070d061a5c6d284b709ba138c194832d00ba00f422b88731a9e152c020804d1bbe00ca033c02100da128c0128067017601140408083006a138c15684b5197219f4306868901560b5421f854480cf008406a803502a2019a06ac05d006a3312033ccc500cd021e59b80870041034e5a6803e801b00347cd4021801a008205dc00d01750056006801481a3003468d4075801a01d2000c00d0001022e006808a819b00340db40cb801a0652064c00d02a5031e0068136805b003401640c5801a0322060c00d022902fe00680cc817b003406f4009801a0022036c00d00d902e60068df8816f003410440b5801a04a2058c00d0f5102be0068a6a815b003452d40ab801a254a054c00d1309029600688e28143003449f409b801a280a04cc00d1435025e0068a0c811f0034404408d801a20c2044c00d1085020e006893081030034494407b801a229a03cc00d123501de006890c80e7003454a4071801a26ba037c00d138101ae00688da80d300344f84067801a25fa032c00d11a5018e00689bc80bf0034403405d801a21fa02dc00d1105016600688fc80ab003444b4053801a2332026c00d10ad011e00687f2808b0034432403f801a21da01ec00d111d00c60188253009200ca018c0330062392401bc477000900c6002800d116a24640198b37154e00c44208025063200dc50c807f08be26ea019c00d116a00840068025063201b40a589ba80631e84002402b98ea31a2014c521187d009e1328040804300fc5448679142600ac4888021106e01fc0198a9f004a00c44b64021805600844888033153e00944b68029060200f44d988ad1512117c23d802f00fa01c2010c02b122200cc54f802512da008450989b3115a117c03f8026805700ac012896d13d200fc54480e70e0a055c0208a13106e00d40028933153a3a3c07580be807f00cc6cf40319366117c4564027906e009c0184033806626cc6a78911004a25b445687f50396298415280351dae1804287806d03ce07543638bb90a0a3d945d7843f09a63aca019cd4f004a2a74530803313d231440228837006a00fc03640459a9e0c0401884811a5500fe253896d054e24443da88ad0fea3b5c3f080a1011a181c300828b051a14b409d813d0bea1a5c39c8163048e140420e864100fe0e42019cd4f122200940108a13006226cc0368e3f106e1ccc74e807f115a1fd40e58922805300fc0148033151100fe24880e6805300a401e8a88805300a40ab8da8807b00c46cf83011b2600ee23f800480630c040188ed30a4607bc01e803b13d100f63a28e3e80770c040188ed30a4607bc2428a9d12220b8c10c82930156043c16b803c80632a7401889e9007215a401d8004807b15a4180803d02723dd41318098807b00944b687f916ad00ee012896d06022444080842d115a05f416b8139011900e63c58004806712042ba83011a562a7a018c027021100ae0188a890aea2a7c646802a806312140658041136601b45098d4f153e35ec54e8b71115900ae6a789b3115a01bc54f402180423b340024021804a25b454f89b300422442014c2ff0a3638f2013cd7b122208e40138a9f0282143c5e34027936600944b6802180da03e4456401f801a292200ec03504ea09fc108401b837a0aea00bc4850081004e2528cc70c0e17d415381bd00f23c8a007c4df02b9002e00687f8800f14445e34005801a003c00380050016000c242802500da102c49f8013002e006c26e854b0055006e012893f12da24a424f89cd0d0e0ab42f589311eaa38fc16b8289017621943fc8210802f0094036896d1252219c6bd802b12620ab44e64013804a001c001848512ba254c494806d000a002c59b8511133204c43f980131af60bfc3d88931031602ec43282ad006a010c2f3861105aa03640868459109a1eec5c687cb025d004e00380250006003c002899900ea025401288cd166e04c44cc892900da1ec405d8865051e00ec58f4007801a001400380130a22000c24288fb000612140208013000a001c00b8005000e06b414b838d0006001400385111da6004c0058025008e305401a82ef0ce2181406940178a2212140128f5f04a2321c64a4013800e0014001802506862b0c6118cd91b69) (ReplayFast.packedGroup 5 0xc07f800b01be005c01280011332011c03a813d02d202ac01585c08003006402e800100b6009405080a50006026405480f900d900060128003000204c403c81210366010c0318eb70c0e17d4124809f00fa02243a480048003000c0128575000203fc05582f5002e106c036800b15f200c428880148003000c003804900b200f400b82f5083601b457c80010061001e2ba8043009e001c0d9807b00aa005c17a80df007e37ac3008c7518d204e417740078aea013c003807b00aa005c06f82bb0c0e18042fa8c7504922d1405c804b0061001e036802d002e001c29280310096000c17a8000800f013c003860701be0aea003c0030d0617d434b8b1100c2378c0108031000e032a02ec01900de01ac012808300ba06cc0018069051e0334096801701be0aec30385f500c2092402f807d08f600bc014cf750eae037200cc00300360194012802900320254045857500e2025400c800300e6021403d40958006006a032c003025901065e18040807304c401080b5003e00e201fc065036600fa03fc00301a1012600180b6807312bc018401f8242007c01080a300c5007e03c81b30132144400f80690072018c0448eb70c0e17d404f8043851238fa00fc079036601cc04c80490c0e18242fa86470b9201b40218089012a01fc12382171a9a0e341d88499092605ac5898457003d010e02486010c1a181c2fa8605054e14440d983010f1615bc00f80d70086018c05382e518e102760d5808b0261021e00180ca80af01b429280311ebe085c14b838d002e266406583a5027a14f46bb86190c36191c33a83b108c6106c05e404b8096144401c404b80ae008404380030096027409080a3829601b204ec575010f000c026801900e60206016807a80af0384026c003001500f6036803d00ae002c4cc80310032307c28e80a500ca01e423d804d08862dc41c680d90081015e043803d80720064084850f016d006601e84f702ae05d4002847f003100f66bd8030803b15d4057401b80161bc400240159b320012005c0150e0a002a00ac06d0042128c06f88a90016005400d8099004a031401b401b804222a4005801500da006c2fb803501be135401b401b804222a4005801500da128c06f801b004a00da00dc0f1018a007a00ac06d0946037c02d8017002a33ac01e4015802e24cc01880c91fca0152005c025115213d403680df01c6005406f802100da128c454800b1b4a1a1c305801b006a19f434482850102128c29380e48037002c010804d008a006c15c82a501390056010800b1b4a19f40e584a301be124400b8b97002a01140698054802b00840058da50d0e17ac0e584a3006a)) (q (ReplayFast.packedGroup 4 0x124400180250aea115c2198329068a031c01c4009800e124407040078006001c00d8072800f000c00d800b001a00040038031012e01b40568e490a4a129c00780110a3e009400c82a7082e22cc34686010d2a378c00480270b660232007cc4501aa02b4560808c801b0004012800b0032001c0188021001a013403d400d89da02ea005c0350016001c0188001004a003407f8077016601ea006c001004a00c400b80df001a086400980a1001e011c03a80fb0b8e17d434b82450a7e3102007c0310026000410c801705c6009423d802f008a0a3c007869b0bf2091403e8028801f00c400780008027000406f8cc70c0e1a5c007c25700d9003606f80170002000c0128053014a015c663838f0c0e180434b8c7509f6156422e400b80020094003803100060084006800b01fe02c403b802300250036010800700620004001806d0016003c038805100ed001e04a80250012000c00d8025000e006400a800100da01ec273807b004a006406782ff01820c54144800d0c0e17a403381ad1ad20012006ccc7198a06b46b4803b0019006601b80fe802b000c005800100420a9c036803300f5001e00380810002000c06f8cc70c0218242e4806d0016266400b80010032021c00a80930836016200cc08f0122026a00ac0df002e03ec0434007804a) (ReplayFast.packedGroup 2 0x28ce5000a001c001801d0f42001c248800100060024153800b001a036c2ba807f00921e4400f8030801b002400580070002009424880030aea01fc332867100c6181409080c702a2331c01080eb0139002e00082e301aa002c17f8f0f01aa115c05f843306763654020400b81aa000400482a7000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25694 : (runProg 6 (evenMask 217) (s25694,get4 s25694 0) p25694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h64 h69 h76 h80 h84 h95 h96 h100 h119 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u123 := (R (R u127 (R (R (R Z3259 u95 95) u119 119) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3261 u95 95) u119 119) u125 125) 127) u128 128)
  have u47 := (R u111 Z2401 111)
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have good : Claims4 f s25694 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4964 u91 91) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z983,(R Z5722 u107 107),Z983,Z983⟩,⟨(R u100 Z2062 100),Z7616,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3563⟩,⟨⟨Z268,(R Z5141 u84 84),Z268,Z268⟩,⟨(R u7 Z1149 7),(R Z5835 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2394 126),Z3778⟩,⟨⟨(R u76 Z479 76),Z5289,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6899,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,(R (R Z2744 u54 54) u61 61),Z4223⟩,⟨⟨(R Z704 u80 80),(R Z5457 u91 91),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u100 Z1865 100),Z7318,(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z3324,(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5027 u107 107) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1051,(R (R Z5756 u107 107) u115 115),Z1051,Z1051⟩,⟨Z2138,Z7743,Z2138,Z2138⟩,Z3610⟩,⟨⟨(R u7 Z315 7),(R (R Z5173 u84 84) u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u96 Z1228 96),(R Z5863 u115 115),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R (R Z2506 u80 80) u128 128),Z3823⟩,⟨⟨(R u76 Z581 76),(R Z5321 u91 91),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1672 1),Z6961,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2818 126),Z4287⟩,⟨⟨(R u1 Z814 1),(R Z5484 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1922 u69 69),(R Z7421 u80 80),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3385,Z4658⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5052 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,(R Z5780 u115 115),Z1088,Z1088⟩,(R (R Z2210 u47 47) u59 59),Z3663⟩,⟨⟨(R u7 Z338 7),(R Z5199 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1331,Z6796,Z1331,Z1331⟩,(R (R Z2607 u113 113) u122 122),Z3864⟩,⟨⟨Z621,(R Z5373 u107 107),Z621,Z621⟩,⟨(R u100 Z1749 100),Z7032,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2888,(R Z4353 u91 91)⟩,⟨⟨Z897,(R Z5540 u124 124),Z897,Z897⟩,⟨Z1957,Z7512,Z1957,Z1957⟩,Z3451,(R (R Z4703 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5083 u84 84) u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,(R (R Z5805 u107 107) u124 124),Z1121,Z1121⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3713⟩,⟨⟨(R u1 Z398 1),Z5265,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z6867,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,Z2668,(R (R Z4131 u84 84) u91 91)⟩,⟨⟨Z654,(R Z5398 u115 115),Z654,Z654⟩,⟨(R u100 Z1849 100),Z7202,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u64 Z3088 64),Z4531⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z5569,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u7 Z1993 7),Z7586,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3505,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5010 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z987,(R Z5733 u115 115),Z987,Z987⟩,⟨Z2070,Z7628,Z2070,Z2070⟩,Z3569⟩,⟨⟨Z291,(R Z5151 u84 84),Z291,Z291⟩,⟨Z1182,(R Z5841 u124 124),Z1182,Z1182⟩,(R u127 (R u111 Z2437 111) 127),Z3784⟩,⟨⟨Z485,Z5294,Z485,Z485⟩,⟨(R (R Z1577 u32 32) u63 63),Z6920,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,(R (R Z2769 u119 119) u125 125),(R Z4235 u115 115)⟩,⟨⟨(R u7 Z713 7),(R Z5466 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1869 100),Z7325,(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z3352,(R (R Z4615 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5036,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1060,Z5761,Z1060,Z1060⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7792 u95 95),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3632⟩,⟨⟨(R u71 Z321 71),(R (R Z5178 u84 84) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1244 57),Z6713,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u57 Z2521 57),Z3833⟩,⟨⟨(R u76 Z588 76),(R (R Z5325 u91 91) u124 124),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1712,Z6969,Z1712,Z1712⟩,Z2831,Z4298⟩,⟨⟨(R u65 Z843 65),(R (R Z5489 u91 91) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,Z7490,Z1928,Z1928⟩,Z3413,(R Z4665 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5063 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5786 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2245,Z3677⟩,⟨⟨(R u7 Z342 7),(R Z5203 u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1344,Z6808,Z1344,Z1344⟩,(R Z2612 u122 122),Z3881⟩,⟨⟨Z629,Z5379,Z629,Z629⟩,⟨Z1755,Z7055,Z1755,Z1755⟩,Z2917,(R (R Z4362 u91 91) u124 124)⟩,⟨⟨(R Z911 u84 84),Z5548,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1965,Z7520,Z1965,Z1965⟩,Z3456,(R Z4715 u124 124)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5092 u84 84) u91 91),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1126,(R (R Z5812 u107 107) u124 124),Z1126,Z1126⟩,(R u111 Z2325 111),Z3727⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z5270,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6886 u80 80),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2675,(R Z4163 u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5403 u115 115),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1853 100),Z7217,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u126 Z3207 126),(R Z4546 u124 124)⟩,⟨⟨Z971,(R Z5575 u124 124),Z971,Z971⟩,⟨(R u111 (R u71 Z2012 71) 111),Z7591,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,Z3512,Z4942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5015,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z992,Z5740,Z992,Z992⟩,⟨(R u100 Z2074 100),Z7639,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3575⟩,⟨⟨(R Z296 u69 69),(R (R Z5158 u84 84) u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1203 u32 32),Z5847,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2454,Z3801⟩,⟨⟨(R Z514 u12 12),(R Z5301 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z6937 u80 80) u95 95),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,(R u126 Z2803 126),(R Z4247 u124 124)⟩,⟨⟨(R u71 Z742 71),(R (R Z5471 u91 91) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1893,(R Z7331 u119 119),Z1893,Z1893⟩,Z3359,Z4638⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5040 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1072 u69 69),Z5768,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2180,Z7838,Z2180,Z2180⟩,Z3641⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5185 u84 84) u115 115) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1288,Z6720,Z1288,Z1288⟩,Z2576,Z3840⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5338 u124 124),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1732,Z6986,Z1732,Z1732⟩,Z2848,(R Z4305 u124 124)⟩,⟨⟨Z873,(R Z5496 u91 91),Z873,Z873⟩,⟨(R (R Z1948 u46 46) u54 54),Z7495,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3422,Z4679⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5068 u84 84) u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,(R (R Z5794 u107 107) u124 124),Z1107,Z1107⟩,(R (R Z2267 u12 12) u36 36),Z3691⟩,⟨⟨(R u71 Z363 71),(R Z5219 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,Z6816,Z1358,Z1358⟩,Z2623,Z4099⟩,⟨⟨Z641,(R Z5387 u107 107),Z641,Z641⟩,⟨(R Z1788 u36 36),(R (R Z7073 u80 80) u95 95),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2926 u119 119) u128 128),Z4393⟩,⟨⟨Z915,(R Z5556 u107 107),Z915,Z915⟩,⟨Z1971,Z7571,Z1971,Z1971⟩,Z3471,(R (R Z4906 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R (R (R Z5097 u84 84) u91 91) u115 115),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u7 Z1135 7),Z5819,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2380 126),Z3737⟩,⟨⟨(R Z461 u12 12),Z5274,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1497 u95 95) u125 125),Z6890,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2684,(R (R Z4171 u84 84) u115 115)⟩,⟨⟨Z685,(R (R Z5410 u115 115) u124 124),Z685,Z685⟩,⟨(R u100 Z1857 100),Z7232,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u64 (R u62 Z3275 62) 64),Z4563⟩,⟨⟨Z975,(R Z5584 u124 124),Z975,Z975⟩,⟨Z2030,(R Z7596 u119 119),Z2030,Z2030⟩,Z3528,Z4949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5021 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R Z5748 u124 124),Z1032,Z1032⟩,⟨(R u57 Z2089 57),Z7695,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3594⟩,⟨⟨(R u7 Z304 7),(R Z5165 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 Z1210 96),(R (R Z5855 u115 115) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u64 Z2474 64),Z3808⟩,⟨⟨(R u76 Z574 76),(R Z5308 u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6954,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u126 Z2812 126),Z4275⟩,⟨⟨(R Z780 u12 12),(R (R Z5478 u91 91) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1909,(R Z7411 u80 80),Z1909,Z1909⟩,Z3376,Z4650⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5047 u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z5772 u124 124),Z1076,Z1076⟩,(R Z2188 u122 122),Z3647⟩,⟨⟨Z334,(R Z5193 u91 91),Z334,Z334⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6764 u80 80),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2586 u54 54) u58 58),Z3859⟩,⟨⟨Z599,Z5367,Z599,Z599⟩,⟨(R Z1738 u36 36),Z6995,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2884,(R Z4342 u91 91)⟩,⟨⟨Z878,(R Z5503 u91 91),Z878,Z878⟩,⟨Z1952,(R Z7500 u119 119),Z1952,Z1952⟩,Z3428,(R Z4687 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5079 u84 84) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z5799 u107 107),Z1114,Z1114⟩,(R u100 (R u76 Z2286 76) 100),Z3707⟩,⟨⟨(R u71 Z370 71),Z5232,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1396,Z6833,Z1396,Z1396⟩,(R Z2637 u59 59),(R Z4115 u124 124)⟩,⟨⟨(R Z650 u69 69),(R Z5392 u115 115),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u100 Z1845 100),Z7105,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u57 Z2945 57),Z4411⟩,⟨⟨Z940,(R Z5564 u124 124),Z940,Z940⟩,⟨(R u7 Z1981 7),Z7580,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3498,(R Z4918 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5108 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5826 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2388 126),Z3756⟩,⟨⟨(R u76 Z470 76),(R Z5281 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1535 126),Z6894,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2735,(R (R Z4183 u84 84) u124 124)⟩,⟨⟨(R Z699 u80 80),(R Z5423 u91 91),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u100 Z1861 100),(R (R Z7298 u80 80) u95 95),(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z3318,Z4579⟩,⟨⟨Z979,Z5714,Z979,Z979⟩,⟨(R Z2055 u36 36),(R (R Z7604 u95 95) u119 119),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3534,(R Z4959 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4973,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z984,(R (R Z5723 u107 107) u124 124),Z984,Z984⟩,⟨(R u100 Z2067 100),Z7621,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3564⟩,⟨⟨Z269,(R (R Z5146 u84 84) u124 124),Z269,Z269⟩,⟨(R u71 Z1158 71),(R Z5838 u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2396,Z3780⟩,⟨⟨(R u76 Z481 76),(R Z5290 u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1544 126),(R Z6900 u119 119),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2755,Z4226⟩,⟨⟨Z705,(R Z5461 u91 91),Z705,Z705⟩,⟨(R u100 Z1866 100),Z7320,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z3326,(R (R Z4603 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5030,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1054,(R Z5757 u107 107),Z1054,Z1054⟩,⟨Z2145,(R Z7753 u119 119),Z2145,Z2145⟩,Z3611⟩,⟨⟨(R u7 Z317 7),(R Z5174 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1231 u84 84),(R (R Z5864 u115 115) u124 124),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u57 Z2509 57),Z3824⟩,⟨⟨(R u76 Z582 76),(R (R Z5322 u91 91) u115 115),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1689 65),Z6964,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2821,Z4290⟩,⟨⟨(R u1 Z817 1),(R Z5485 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1923 u69 69),(R (R Z7422 u80 80) u119 119),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z3386,Z4659⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5054 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5781 u115 115) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2212 u47 47) u59 59),Z3670⟩,⟨⟨(R u7 Z339 7),Z5200,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1336 u89 89) u122 122),Z6800,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,(R (R Z2608 u113 113) u122 122),Z3866⟩,⟨⟨Z625,Z5375,Z625,Z625⟩,⟨(R u100 Z1750 100),Z7037,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2897,(R Z4355 u91 91)⟩,⟨⟨Z899,(R Z5542 u107 107),Z899,Z899⟩,⟨Z1959,Z7516,Z1959,Z1959⟩,Z3452,Z4710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5085 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1123,(R (R Z5808 u107 107) u115 115),Z1123,Z1123⟩,(R (R Z2320 u46 46) u61 61),Z3715⟩,⟨⟨(R u65 Z415 65),(R Z5266 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,Z6879,Z1447,Z1447⟩,Z2670,(R Z4135 u84 84)⟩,⟨⟨Z657,Z5399,Z657,Z657⟩,⟨(R u100 Z1850 100),Z7205,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u64 Z3089 64),Z4539⟩,⟨⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R Z5570 u124 124),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨(R u7 Z1996 7),(R Z7588 u95 95),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3506,Z4934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5012 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z988,Z5735,Z988,Z988⟩,⟨Z2071,(R Z7629 u119 119),Z2071,Z2071⟩,Z3570⟩,⟨⟨Z293,(R (R Z5152 u84 84) u115 115),Z293,Z293⟩,⟨Z1183,(R Z5843 u115 115),Z1183,Z1183⟩,(R u127 (R u111 Z2441 111) 127),Z3786⟩,⟨⟨Z491,Z5295,Z491,Z491⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z6923 u95 95),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,(R (R Z2770 u113 113) u125 125),Z4239⟩,⟨⟨(R u7 Z716 7),(R Z5467 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1870 100),Z7326,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z3353,Z4622⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5037 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1062,Z5762,Z1062,Z1062⟩,⟨(R (R Z2161 u46 46) u58 58),Z7821,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3633⟩,⟨⟨(R u71 Z322 71),(R Z5180 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1245 57),Z6715,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 Z2522 57),Z3835⟩,⟨⟨(R u76 Z592 76),Z5333,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1720,(R Z6970 u119 119),Z1720,Z1720⟩,Z2832,Z4299⟩,⟨⟨(R u65 Z849 65),(R Z5490 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,Z7491,Z1931,Z1931⟩,Z3415,(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5064 u84 84) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R Z5789 u107 107),Z1103,Z1103⟩,Z2248,Z3679⟩,⟨⟨(R u7 Z343 7),Z5205,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1346,Z6810,Z1346,Z1346⟩,Z2616,(R Z3955 u115 115)⟩,⟨⟨Z631,(R Z5380 u124 124),Z631,Z631⟩,⟨Z1763,(R Z7059 u95 95),Z1763,Z1763⟩,Z2920,(R (R Z4363 u91 91) u124 124)⟩,⟨⟨(R Z912 u84 84),(R Z5549 u124 124),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1966,(R Z7522 u95 95),Z1966,Z1966⟩,Z3458,(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z5093 u84 84) u91 91) u107 107),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1127,(R (R Z5814 u107 107) u124 124),Z1127,Z1127⟩,(R u111 Z2336 111),Z3729⟩,⟨⟨Z440,Z5271,Z440,Z440⟩,⟨(R (R Z1472 u30 30) u61 61),Z6887,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2677,(R Z4166 u84 84)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5405,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u100 Z1854 100),Z7220,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u126 Z3208 126),(R Z4547 u124 124)⟩,⟨⟨Z972,(R Z5578 u115 115),Z972,Z972⟩,⟨(R u71 Z2016 71),Z7592,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3515,(R Z4943 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5016 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z994,(R Z5741 u124 124),Z994,Z994⟩,⟨(R u100 Z2075 100),(R Z7654 u95 95),(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3589⟩,⟨⟨(R Z297 u69 69),(R (R Z5159 u84 84) u107 107),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1205,(R Z5848 u124 124),Z1205,Z1205⟩,(R u64 Z2471 64),Z3803⟩,⟨⟨(R Z515 u12 12),(R Z5304 u115 115),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R Z6942 u80 80),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,(R u126 Z2806 126),(R Z4255 u91 91)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5474 u91 91) u107 107),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1894,Z7332,Z1894,Z1894⟩,Z3372,Z4639⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5042 u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1073 u69 69),(R Z5769 u115 115),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z7842 u119 119),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3642⟩,⟨⟨(R u71 Z330 71),(R Z5187 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6729,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R (R Z2581 u54 54) u58 58),Z3841⟩,⟨⟨(R u76 Z596 76),Z5363,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1734 u36 36),Z6988,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2849 u63 63),(R Z4306 u124 124)⟩,⟨⟨Z875,(R (R Z5497 u91 91) u124 124),Z875,Z875⟩,⟨(R (R Z1949 u46 46) u54 54),Z7496,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3424,Z4683⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5069 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z5796 u107 107),Z1108,Z1108⟩,(R u100 Z2279 100),Z3692⟩,⟨⟨(R u71 Z364 71),(R (R Z5220 u91 91) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1363 u59 59),Z6823,(R Z1363 u59 59),(R Z1363 u59 59)⟩,Z2625,Z4110⟩,⟨⟨(R Z646 u69 69),(R (R Z5388 u107 107) u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1790 u36 36),Z7093,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R Z2928 u119 119) u128 128),Z4395⟩,⟨⟨(R Z916 u84 84),(R (R Z5557 u107 107) u124 124),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1975,Z7572,Z1975,Z1975⟩,Z3472,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z5098 u84 84) u91 91),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u7 Z1137 7),Z5820,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 Z2382 126),Z3738⟩,⟨⟨(R Z462 u12 12),(R Z5275 u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1498 u89 89) u125 125),Z6891,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u100 Z2704 100),(R Z4177 u84 84)⟩,⟨⟨Z686,Z5412,Z686,Z686⟩,⟨(R u100 Z1858 100),Z7288,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u64 (R u62 Z3276 62) 64),Z4567⟩,⟨⟨Z976,(R Z5708 u107 107),Z976,Z976⟩,⟨Z2044,(R Z7598 u95 95),Z2044,Z2044⟩,Z3530,(R Z4950 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5022 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1034,(R Z5750 u124 124),Z1034,Z1034⟩,⟨(R u57 Z2095 57),Z7716,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3595⟩,⟨⟨(R u7 Z306 7),(R Z5169 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u96 Z1217 96),Z5857,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u111 Z2481 111),Z3809⟩,⟨⟨(R u76 Z575 76),(R Z5310 u124 124),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1659,Z6955,Z1659,Z1659⟩,(R u126 Z2813 126),Z4283⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R (R Z5479 u91 91) u107 107) u124 124),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1919 u69 69),(R Z7413 u80 80),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3380,Z4651⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5048 u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z5774 u115 115),Z1077,Z1077⟩,Z2193,Z3649⟩,⟨⟨(R u7 Z335 7),Z5194,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6767,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2599,Z3860⟩,⟨⟨Z602,(R Z5368 u115 115),Z602,Z602⟩,⟨(R u100 Z1740 100),Z6996,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2885,(R Z4343 u91 91)⟩,⟨⟨Z879,(R (R Z5504 u91 91) u124 124),Z879,Z879⟩,⟨Z1953,Z7506,Z1953,Z1953⟩,Z3441,(R Z4695 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5080 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,(R (R Z5800 u107 107) u124 124),Z1115,Z1115⟩,Z2295,Z3708⟩,⟨⟨Z387,(R Z5233 u124 124),Z387,Z387⟩,⟨Z1398,Z6837,Z1398,Z1398⟩,(R Z2639 u59 59),(R Z4123 u84 84)⟩,⟨⟨(R Z651 u69 69),Z5394,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u100 Z1846 100),(R Z7106 u119 119),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u57 Z2946 57),(R Z4414 u124 124)⟩,⟨⟨Z942,Z5566,Z942,Z942⟩,⟨(R u7 Z1984 7),Z7581,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3500,(R (R Z4919 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5109 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5829 u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2390 126),Z3763⟩,⟨⟨Z472,(R Z5282 u107 107),Z472,Z472⟩,⟨(R u126 Z1536 126),Z6895,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R (R Z2740 u54 54) u61 61),Z4191⟩,⟨⟨(R Z700 u80 80),(R Z5424 u91 91),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u100 Z1862 100),Z7307,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z3319,(R Z4582 u124 124)⟩,⟨⟨Z980,(R Z5715 u124 124),Z980,Z980⟩,⟨(R u100 Z2057 100),Z7605,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3545,(R Z4960 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4976,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z985,(R Z5730 u124 124),Z985,Z985⟩,⟨(R u100 Z2068 100),(R Z7622 u119 119),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3566⟩,⟨⟨Z270,(R (R Z5148 u84 84) u107 107),Z270,Z270⟩,⟨(R u71 Z1161 71),Z5839,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u127 (R u111 Z2430 111) 127),Z3782⟩,⟨⟨(R u76 Z482 76),Z5292,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u126 Z1545 126),Z6918,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R (R Z2766 u113 113) u119 119) u125 125),Z4227⟩,⟨⟨(R u7 Z707 7),(R (R Z5462 u91 91) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1867 100),Z7322,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z3328,(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5033,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1056,(R Z5758 u107 107),Z1056,Z1056⟩,⟨Z2151,Z7754,Z2151,Z2151⟩,Z3613⟩,⟨⟨(R u71 Z319 71),(R Z5175 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),(R (R Z5866 u115 115) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u57 Z2512 57),Z3825⟩,⟨⟨(R u76 Z586 76),(R Z5323 u91 91),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1692 65),Z6965,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2826,Z4291⟩,⟨⟨(R u1 Z823 1),(R (R Z5486 u91 91) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,(R Z7428 u80 80),Z1924,Z1924⟩,Z3388,Z4662⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5058 u84 84) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5783,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2242,Z3674⟩,⟨⟨(R u7 Z340 7),Z5201,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1337 u89 89) u122 122),Z6804,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,(R (R Z2610 u113 113) u122 122),Z3868⟩,⟨⟨Z626,Z5376,Z626,Z626⟩,⟨(R u100 Z1752 100),(R Z7038 u80 80),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u64 Z2898 64),(R Z4358 u91 91)⟩,⟨⟨Z908,Z5544,Z908,Z908⟩,⟨Z1960,Z7517,Z1960,Z1960⟩,Z3454,Z4711⟩⟩,⟨⟨⟨Z141,(R (R Z5086 u84 84) u124 124),Z141,Z141⟩,⟨Z1124,(R (R (R Z5809 u107 107) u115 115) u124 124),Z1124,Z1124⟩,(R (R Z2321 u47 47) u61 61),Z3716⟩,⟨⟨(R u65 Z418 65),(R Z5268 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,Z6884,Z1461,Z1461⟩,Z2671,(R Z4147 u84 84)⟩,⟨⟨Z663,Z5400,Z663,Z663⟩,⟨(R u100 Z1851 100),(R Z7206 u95 95),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u64 Z3090 64),Z4542⟩,⟨⟨(R (R (R Z968 u84 84) u91 91) u115 115),Z5573,(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨(R u71 Z2007 71),Z7589,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3509,(R Z4935 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5013,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z989,(R Z5736 u124 124),Z989,Z989⟩,⟨Z2072,(R Z7632 u119 119),Z2072,Z2072⟩,Z3572⟩,⟨⟨(R Z294 u69 69),(R Z5154 u84 84),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1194,(R Z5844 u115 115),Z1194,Z1194⟩,(R u127 (R u111 Z2443 111) 127),Z3787⟩,⟨⟨Z493,(R Z5296 u124 124),Z493,Z493⟩,⟨(R Z1579 u63 63),(R Z6932 u80 80),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R (R Z2771 u113 113) u119 119) u125 125),Z4243⟩,⟨⟨(R u7 Z719 7),(R Z5469 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1871,Z7328,Z1871,Z1871⟩,Z3355,Z4627⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5038,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1064,Z5765,Z1064,Z1064⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7822 u119 119),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3635⟩,⟨⟨(R u71 Z327 71),(R (R Z5181 u84 84) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),(R Z6716 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2560,Z3837⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5334,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1729,Z6976,Z1729,Z1729⟩,Z2837,Z4302⟩,⟨⟨Z864,(R Z5491 u91 91),Z864,Z864⟩,⟨Z1937,(R Z7492 u95 95),Z1937,Z1937⟩,Z3417,(R Z4667 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5066 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z5790 u107 107),Z1105,Z1105⟩,Z2254,Z3689⟩,⟨⟨(R u7 Z344 7),(R Z5206 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1347,Z6811,Z1347,Z1347⟩,Z2619,Z4067⟩,⟨⟨Z635,(R Z5383 u107 107),Z635,Z635⟩,⟨Z1765,(R Z7068 u80 80),Z1765,Z1765⟩,Z2923,Z4383⟩,⟨⟨(R Z913 u84 84),(R Z5552 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1968,Z7529,Z1968,Z1968⟩,Z3469,(R Z4723 u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z5095 u84 84) u91 91),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1128,Z5817,Z1128,Z1128⟩,(R (R Z2346 u105 105) u125 125),Z3733⟩,⟨⟨Z450,(R Z5272 u115 115),Z450,Z450⟩,⟨(R (R (R Z1495 u89 89) u95 95) u125 125),Z6888,(R (R (R Z1495 u89 89) u95 95) u125 125),(R (R (R Z1495 u89 89) u95 95) u125 125)⟩,Z2679,(R Z4167 u84 84)⟩,⟨⟨Z683,(R Z5406 u124 124),Z683,Z683⟩,⟨(R u100 Z1855 100),Z7225,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u126 Z3209 126),(R Z4554 u107 107)⟩,⟨⟨Z973,(R (R Z5579 u115 115) u124 124),Z973,Z973⟩,⟨(R u111 (R u71 Z2018 71) 111),Z7593,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z3519,Z4945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5018,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z995,(R Z5744 u115 115),Z995,Z995⟩,⟨Z2080,Z7674,Z2080,Z2080⟩,Z3591⟩,⟨⟨(R Z298 u69 69),(R (R Z5162 u84 84) u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1206 u32 32),(R Z5850 u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2472,Z3805⟩,⟨⟨Z519,(R (R Z5305 u115 115) u124 124),Z519,Z519⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z6946,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,(R u126 Z2807 126),Z4259⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5475 u91 91) u107 107),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1897,(R Z7398 u80 80),Z1897,Z1897⟩,Z3373,(R Z4642 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5044,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1074 u69 69),Z5770,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R (R Z2185 u105 105) u122 122),Z3644⟩,⟨⟨(R u71 Z332 71),(R (R Z5188 u84 84) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6732,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R (R Z2582 u54 54) u58 58),Z3854⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5365,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1735 u36 36),Z6990,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2850 u63 63),(R Z4307 u124 124)⟩,⟨⟨Z876,(R (R Z5500 u91 91) u115 115),Z876,Z876⟩,⟨(R (R Z1950 u46 46) u54 54),Z7497,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3425,(R Z4685 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5070 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R (R Z5797 u107 107) u115 115),Z1112,Z1112⟩,(R u76 Z2281 76),Z3694⟩,⟨⟨(R u71 Z366 71),Z5225,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1365 u59 59),Z6829,(R Z1365 u59 59),(R Z1365 u59 59)⟩,Z2632,Z4111⟩,⟨⟨(R Z647 u69 69),Z5390,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1791,Z7097,Z1791,Z1791⟩,(R (R Z2929 u119 119) u128 128),Z4399⟩,⟨⟨Z926,Z5560,Z926,Z926⟩,⟨Z1976,Z7576,Z1976,Z1976⟩,Z3475,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5099 u84 84) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5821 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2384 126),Z3739⟩,⟨⟨(R Z464 u12 12),(R Z5278 u107 107),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z6892 u95 95),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,(R (R (R Z2714 u84 84) u115 115) u124 124),(R Z4179 u84 84)⟩,⟨⟨Z695,(R Z5413 u124 124),Z695,Z695⟩,⟨(R u100 Z1859 100),(R Z7293 u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u64 (R u62 Z3278 62) 64),Z4575⟩,⟨⟨Z977,Z5710,Z977,Z977⟩,⟨(R Z2052 u36 36),(R Z7599 u95 95),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3531,(R Z4956 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5023 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R Z5754 u107 107),Z1046,Z1046⟩,⟨(R u57 Z2097 57),Z7728,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3596⟩,⟨⟨(R u7 Z308 7),(R (R Z5170 u84 84) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u96 Z1222 96),(R Z5858 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u111 Z2482 111),Z3818⟩,⟨⟨(R u76 Z576 76),(R (R Z5318 u91 91) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u1 Z1663 1),Z6957,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2815 126),Z4285⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z5481 u91 91),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R Z1920 u69 69),(R Z7417 u80 80),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3382,(R Z4654 u115 115)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5049 u115 115) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,Z5776,Z1079,Z1079⟩,Z2198,Z3651⟩,⟨⟨(R u7 Z336 7),Z5197,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1325,Z6793,Z1325,Z1325⟩,Z2602,Z3861⟩,⟨⟨Z609,Z5370,Z609,Z609⟩,⟨(R u100 Z1741 100),Z7025,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u64 Z2886 64),(R Z4347 u91 91)⟩,⟨⟨Z882,(R (R Z5506 u91 91) u124 124),Z882,Z882⟩,⟨Z1954,Z7507,Z1954,Z1954⟩,Z3443,(R Z4699 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5081 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1118,(R (R Z5802 u107 107) u115 115),Z1118,Z1118⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3710⟩,⟨⟨(R u1 Z389 1),Z5261,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1403,Z6846,Z1403,Z1403⟩,Z2666,(R Z4126 u84 84)⟩,⟨⟨Z652,(R Z5395 u124 124),Z652,Z652⟩,⟨(R u100 Z1847 100),Z7158,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u57 Z2947 57),(R Z4415 u124 124)⟩,⟨⟨Z943,(R Z5567 u115 115),Z943,Z943⟩,⟨(R u7 Z1987 7),Z7582,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3501,Z4930⟩⟩,⟨⟨⟨Z247,(R Z5112 u84 84),Z247,Z247⟩,⟨(R u7 Z1146 7),(R (R Z5830 u115 115) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2391 126),Z3775⟩,⟨⟨Z473,(R (R Z5283 u107 107) u124 124),Z473,Z473⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6896,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,(R (R Z2741 u54 54) u61 61),Z4199⟩,⟨⟨(R Z701 u80 80),(R Z5428 u91 91),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u100 Z1863 100),Z7308,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z3321,(R Z4583 u124 124)⟩,⟨⟨Z981,(R Z5718 u107 107),Z981,Z981⟩,⟨Z2058,Z7612,Z2058,Z2058⟩,Z3547,(R Z4962 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4977 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z986,Z5732,Z986,Z986⟩,⟨(R u100 Z2069 100),Z7625,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3568⟩,⟨⟨Z288,(R Z5150 u84 84),Z288,Z288⟩,⟨(R u71 Z1167 71),Z5840,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u127 (R u111 Z2435 111) 127),Z3783⟩,⟨⟨Z483,(R Z5293 u115 115),Z483,Z483⟩,⟨(R u126 Z1546 126),Z6919,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R Z2767 u113 113) u119 119) u125 125),Z4231⟩,⟨⟨(R u7 Z710 7),(R (R Z5464 u91 91) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1868 100),Z7324,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z3351,(R (R Z4614 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5034 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1058,(R (R Z5759 u107 107) u124 124),Z1058,Z1058⟩,⟨(R (R Z2157 u46 46) u58 58),Z7764,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3620⟩,⟨⟨(R u71 Z320 71),(R (R Z5176 u84 84) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R Z5869 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2518 57),Z3830⟩,⟨⟨(R u76 Z587 76),(R Z5324 u91 91),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1698 65),Z6966,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2829,(R Z4295 u115 115)⟩,⟨⟨(R u65 Z840 65),(R Z5488 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,(R Z7484 u80 80),Z1925,Z1925⟩,Z3390,Z4663⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5059 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5784 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2243,Z3675⟩,⟨⟨(R u7 Z341 7),Z5202,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1339 u89 89) u122 122),Z6807,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R (R Z2611 u113 113) u122 122),Z3875⟩,⟨⟨Z628,(R Z5377 u115 115),Z628,Z628⟩,⟨(R u100 Z1754 100),Z7054,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2916,(R Z4359 u91 91)⟩,⟨⟨Z910,Z5545,Z910,Z910⟩,⟨Z1963,Z7518,Z1963,Z1963⟩,Z3455,(R Z4714 u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5088 u84 84) u91 91),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1125,(R Z5811 u107 107),Z1125,Z1125⟩,(R u111 Z2323 111),Z3719⟩,⟨⟨(R u65 Z424 65),Z5269,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6885,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2673,(R Z4162 u84 84)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5401 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u100 Z1852 100),Z7213,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R (R Z3095 u58 58) u59 59),Z4543⟩,⟨⟨(R (R Z969 u91 91) u115 115),Z5574,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨(R u71 Z2010 71),Z7590,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3510,(R Z4937 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5014,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z990,(R Z5738 u115 115),Z990,Z990⟩,⟨(R u100 Z2073 100),Z7637,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z3574⟩,⟨⟨(R Z295 u69 69),(R (R Z5155 u84 84) u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1195,(R (R Z5845 u115 115) u124 124),Z1195,Z1195⟩,(R u111 (R Z2449 u107 107) 111),Z3789⟩,⟨⟨Z509,Z5300,Z509,Z509⟩,⟨(R u96 Z1643 96),(R Z6933 u80 80),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u126 Z2800 126),(R Z4246 u124 124)⟩,⟨⟨(R u7 Z722 7),(R Z5470 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1879,Z7330,Z1879,Z1879⟩,Z3357,(R Z4631 u115 115)⟩⟩,⟨⟨⟨Z35,Z5039,Z35,Z35⟩,⟨(R Z1070 u69 69),(R Z5766 u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2177,Z7828,Z2177,Z2177⟩,Z3637⟩,⟨⟨(R u71 Z328 71),(R (R Z5184 u84 84) u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1250 57),Z6718,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2563,Z3839⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5337,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1730,Z6978,Z1730,Z1730⟩,Z2838,Z4303⟩,⟨⟨Z866,(R (R Z5492 u91 91) u124 124),Z866,Z866⟩,⟨(R (R Z1945 u46 46) u54 54),Z7494,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3420,(R Z4675 u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5067 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1106,(R Z5793 u107 107),Z1106,Z1106⟩,(R (R Z2264 u12 12) u36 36),Z3690⟩,⟨⟨(R u71 Z361 71),(R Z5215 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1349,Z6812,Z1349,Z1349⟩,Z2620,Z4094⟩,⟨⟨Z637,(R Z5384 u107 107),Z637,Z637⟩,⟨(R Z1787 u36 36),(R Z7069 u80 80),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2925 u119 119) u128 128),Z4391⟩,⟨⟨(R Z914 u84 84),(R Z5553 u107 107),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1969,Z7568,Z1969,Z1969⟩,Z3470,(R Z4905 u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z5096 u84 84) u91 91),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1129,(R Z5818 u115 115),Z1129,Z1129⟩,(R u126 Z2377 126),Z3735⟩,⟨⟨Z459,Z5273,Z459,Z459⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),Z6889,(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R (R Z1496 u89 89) u95 95) u125 125)⟩,Z2681,(R (R Z4170 u84 84) u115 115)⟩,⟨⟨Z684,(R Z5409 u115 115),Z684,Z684⟩,⟨(R u100 Z1856 100),(R Z7226 u119 119),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),Z4562⟩,⟨⟨Z974,(R Z5582 u124 124),Z974,Z974⟩,⟨(R u111 (R u71 Z2021 71) 111),Z7595,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z3527,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5019 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5745 u115 115) u124 124),Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z7676,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3593⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1207 u32 32),(R Z5854 u115 115),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u64 Z2473 64),Z3806⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z5307,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z6953,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,(R u126 Z2809 126),Z4271⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5477 u91 91) u107 107),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1905,(R Z7409 u80 80),Z1905,Z1905⟩,Z3375,(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5045 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1075 u69 69),Z5771,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R (R Z2187 u105 105) u122 122),Z3645⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5190 u84 84) u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1312 u58 58),(R Z6733 u80 80),(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R (R Z2585 u54 54) u58 58),Z3858⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5366,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1736 u36 36),Z6993,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2878,(R Z4315 u91 91)⟩,⟨⟨Z877,(R (R (R Z5501 u91 91) u115 115) u124 124),Z877,Z877⟩,⟨Z1951,Z7499,Z1951,Z1951⟩,Z3427,(R Z4686 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5071 u84 84) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1113,(R Z5798 u107 107),Z1113,Z1113⟩,(R u100 (R u76 Z2283 76) 100),Z3696⟩,⟨⟨(R u71 Z367 71),Z5228,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1394,Z6832,Z1394,Z1394⟩,(R Z2635 u59 59),(R Z4114 u124 124)⟩,⟨⟨(R Z649 u69 69),Z5391,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1817 u107 107) u115 115),Z7101,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R Z2930 u128 128),Z4410⟩,⟨⟨Z938,Z5563,Z938,Z938⟩,⟨Z1977,Z7578,Z1977,Z1977⟩,Z3491,(R (R Z4916 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5100 u84 84) u91 91) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5825,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2386 126),Z3741⟩,⟨⟨(R u76 Z467 76),(R Z5279 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1533 126),Z6893,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2719,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z696,(R Z5415 u124 124),Z696,Z696⟩,⟨(R u100 Z1860 100),(R Z7294 u80 80),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z3317,Z4578⟩,⟨⟨Z978,Z5711,Z978,Z978⟩,⟨(R Z2053 u36 36),(R Z7603 u95 95),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3533,(R (R Z4957 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5026 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,(R Z5755 u107 107),Z1049,Z1049⟩,⟨Z2136,Z7742,Z2136,Z2136⟩,Z3609⟩,⟨⟨(R u7 Z309 7),(R Z5172 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u96 Z1223 96),(R Z5860 u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u111 Z2485 111),Z3821⟩,⟨⟨(R u76 Z580 76),(R Z5320 u91 91),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u1 Z1666 1),Z6960,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2816 126),Z4286⟩,⟨⟨Z811,(R Z5482 u91 91),Z811,Z811⟩,⟨(R Z1921 u69 69),(R Z7418 u80 80),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z3384,(R Z4655 u115 115)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5051,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,(R Z5777 u124 124),Z1082,Z1082⟩,Z2204,Z3661⟩,⟨⟨(R u7 Z337 7),Z5198,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1328,Z6795,Z1328,Z1328⟩,Z2605,Z3862⟩,⟨⟨Z620,(R Z5371 u124 124),Z620,Z620⟩,⟨Z1743,(R Z7026 u119 119),Z1743,Z1743⟩,(R u64 Z2887 64),(R (R Z4350 u91 91) u115 115)⟩,⟨⟨Z887,Z5539,Z887,Z887⟩,⟨Z1955,Z7508,Z1955,Z1955⟩,Z3445,(R (R Z4702 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5082 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1119,(R Z5804 u107 107),Z1119,Z1119⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3712⟩,⟨⟨(R u1 Z392 1),Z5262,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1409,Z6865,Z1409,Z1409⟩,Z2667,(R Z4127 u84 84)⟩,⟨⟨Z653,Z5397,Z653,Z653⟩,⟨(R u100 Z1848 100),Z7168,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z4526⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z5568,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1990 7),Z7584,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3503,Z4931⟩⟩,⟨⟨⟨Z267,(R (R Z5113 u84 84) u124 124),Z267,Z267⟩,⟨(R u7 Z1148 7),(R Z5833 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2393 126),Z3776⟩,⟨⟨(R u76 Z478 76),Z5285,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6897,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R (R Z2743 u54 54) u61 61),Z4211⟩,⟨⟨(R Z702 u80 80),(R (R Z5429 u91 91) u124 124),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u100 Z1864 100),Z7314,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z3323,(R Z4594 u107 107)⟩,⟨⟨Z982,(R Z5719 u107 107),Z982,Z982⟩,⟨(R u100 Z2061 100),Z7614,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3550,(R Z4963 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25694 ok25694)
