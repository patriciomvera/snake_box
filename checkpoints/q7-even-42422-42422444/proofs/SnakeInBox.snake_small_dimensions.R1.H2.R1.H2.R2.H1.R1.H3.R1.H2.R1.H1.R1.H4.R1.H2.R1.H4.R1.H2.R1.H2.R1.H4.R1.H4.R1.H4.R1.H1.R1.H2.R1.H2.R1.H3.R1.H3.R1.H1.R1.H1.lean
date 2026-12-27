import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s41004 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 8191327250706466537534) (lf 90117)) (node (lf 88253503491431971867082756) (lf 1117012562409111580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235342531) (lf 131956831289446) (lf 15235342531) (lf 15235342531)) (node (lf 105785658228184424395685918) (lf 7453250294686092181516) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1155085) (lf 3277145) (lf 1155085) (lf 1155085)) (node (lf 57727649128457) (lf 9371927866530652176424) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333745161) (lf 9371927886321861476428) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369781444) (lf 7453223278585886048278) (lf 15369781444) (lf 15369781444))) (node (node (lf 14161191059) (lf 1080956277062172679) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 9150566944242804670516) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 9150666044325327929434) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438324327) (lf 738678306798600224) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 119857371898002) (lf 12214255644) (lf 119857371898002) (lf 119857371898002)) (node (lf 1107989974220161174) (lf 8412670162993851039802) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061571222) (lf 7674701293364533772296) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720444884563640414) (lf 8191264187117543702566) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1597575) (lf 3326257) (lf 7969930297422576746566) (lf 1597575)) (node (lf 6641602578041397330052) (lf 94569274638376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747289221) (lf 963886874261880904) (lf 117111747289221) (lf 117111747289221)) (node (lf 140202699579599) (lf 7969903243938975268876) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 647185) (lf 3457383) (lf 647185) (lf 647185)) (node (lf 90068884532267570048622602) (lf 9371765739143089799212) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314768067) (lf 9371909876321398472788) (lf 129207314768067) (lf 129207314768067)) (node (lf 135255434215622) (lf 8191210135125922136086) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 14295670933) (lf 15301927012) (lf 14295670933) (lf 14295670933)) (node (lf 797232803100295312) (lf 119858981978166) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698586323) (lf 8855473108646722584676) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792259289136) (lf 7969903254934091546656) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 2080595991) (lf 1116994970222805020) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814629418) (lf 15033172040) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709622509781) (lf 8191264170624869285896) (lf 123709622509781) (lf 123709622509781)) (node (lf 3318163) (lf 7453376411968333201450) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3162431) (lf 999917871512141912) (lf 9463472261)) (node (lf 100616656707747) (lf 125355600674856) (lf 100616656707747) (lf 100616656707747)) (node (lf 98530627489893313900199942) (lf 1035951066443415624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025113761) (lf 7231844334202947633172) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1695903) (lf 3342703) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 8043735273822407524396) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 9371981933915436531796) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 66528037642341) (lf 7231844337501482516506) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 118209782145171) (lf 774711497837576220) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388627) (lf 8265096208204882935862) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 7969624018563054534664) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 7453277329477995986980) (lf 2023543) (lf 2023543))) (node (node (lf 1318945) (lf 119852807815196) (lf 1318945) (lf 1318945)) (node (lf 69823216705583) (lf 119860995244116) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245066907) (lf 6493920523659648335884) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 891809490222497840) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3424585) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 7896161319033439420456) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 1117024657037197384) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369789603) (lf 7674755343157132083220) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879456909) (lf 3473785) (lf 11879456909) (lf 11879456909)) (node (lf 792728653582860428) (lf 116560312827956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448519) (lf 9150621006130030886998) (lf 14027448519) (lf 14027448519)) (node (lf 61030076604459) (lf 8191210137324945391642) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 118757994446984) (lf 810742494416699420) (lf 118757994446984) (lf 118757994446984)) (node (lf 4228309015) (lf 9150593966940080570422) (lf 4228309015) (lf 4228309015)) (node (lf 119311441748167) (lf 738665112659066888) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 999889284209819684) (lf 17114783959) (lf 17114783959))) (node (node (lf 11208532131) (lf 981901273039798300) (lf 11208532131) (lf 11208532131)) (node (lf 1144019321196232862) (lf 123159932829786) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 696349) (lf 7231817308207136849932) (lf 696349) (lf 696349)) (node (lf 3162395) (lf 882809987951788094) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 999903578263633982) (lf 155659)) (node (lf 99517145063587) (lf 1053965465221333020) (lf 99517145063587) (lf 99517145063587)) (node (lf 55530236715075) (lf 136355146301546) (lf 55530236715075) (lf 55530236715075)) (node (lf 140202833862875) (lf 7453277316283856453644) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 81000834017453136196747268) (lf 3293535) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318121824393) (lf 8486529186987256873000) (lf 97318121824393) (lf 97318121824393)) (node (lf 99739700883462732043010058) (lf 9150593979034708475980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15369535652) (lf 7453232285785140805654) (lf 15369535652) (lf 15369535652))) (node (node (lf 12013756563) (lf 1008905281637974068) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672337) (lf 9150593965840568942644) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556881) (lf 8634103170363527299168) (lf 123709085556881) (lf 123709085556881)) (node (lf 110621361578709332567834670) (lf 7453250305681208459296) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 18143888236565) (lf 963870381587218460) (lf 18143888236565) (lf 18143888236565)) (node (lf 3691421737) (lf 8265123232001670463546) (lf 3691421737) (lf 3691421737)) (node (lf 1777753) (lf 855758703373565960) (lf 1777753) (lf 1777753)) (node (lf 17114775774) (lf 972868785957175334) (lf 17114775774) (lf 17114775774)))) (node (node (node (lf 873787397950718084) (lf 3522869) (lf 999907975907491910) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 98967321215016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 954875284410613892) (lf 1035944469373550664) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9371954918371161194654) (lf 8191327223218675843084) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 385055) (lf 3228009) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 123156845821996) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053962173263995074) (lf 8412724220483030745172) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 135255433986214) (lf 7453376400973216923670) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 10256632915856606773254) (lf 16107044871) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1080961229026295952) (lf 128655075131446) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134467) (lf 9150666049822886068324) (lf 14430134467) (lf 14430134467)) (node (lf 16174940336) (lf 972865487422292000) (lf 16174940336) (lf 16174940336))) (node (node (lf 6375596055) (lf 14362001436) (lf 6375596055) (lf 6375596055)) (node (lf 12550824107) (lf 16107044936) (lf 12550824107) (lf 12550824107)) (node (lf 15101272279) (lf 936823496263729160) (lf 15101272279) (lf 15101272279)) (node (lf 3178761) (lf 8191264189316566958122) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3309887) (lf 10000375941) (lf 10000375941)) (node (lf 127005875314855) (lf 136350717116456) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821735768159698950) (lf 1144037459110920264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709958062240) (lf 738671709728833556) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1140957193) (lf 3457393) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 9150566939844758159404) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 9150666041026793046100) (lf 1695823) (lf 1695823)) (node (lf 66527500738601) (lf 7453223280784909303834) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14563860629) (lf 11274616860) (lf 14563860629) (lf 14563860629)) (node (lf 1482805) (lf 8043744286519220420662) (lf 1482805) (lf 1482805)) (node (lf 117112082825364) (lf 7305586267904576503816) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147447) (lf 7969849213937586257956) (lf 8121147447) (lf 8121147447))) (node (node (lf 10625756950164884652048) (lf 136347495497756) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11732696719070564040734) (lf 128657088397396) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 122060489244826) (lf 7453151215494289850380) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326223) (lf 909823888732012592) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740061023700435124228) (lf 3260747) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727649128487) (lf 8486457129393218813992) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745223) (lf 8265096220299510841420) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772442819) (lf 8191327227616722354196) (lf 15772442819) (lf 15772442819))) (node (node (lf 14026940553) (lf 3416479) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 125356405981236) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 9372026971011221946454) (lf 14966972615) (lf 14966972615)) (node (lf 1630361895557480490) (lf 7969885237237047148570) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 50031738724379) (lf 981879282806915100) (lf 50031738724379) (lf 50031738724379)) (node (lf 7986405399) (lf 9371999931821271629878) (lf 7986405399) (lf 7986405399)) (node (lf 122610110881943) (lf 8191102041038283653128) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577650871) (lf 792724800862027814) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476983971) (lf 1053958868151468060) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 125359358771296) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034767) (lf 6125039685380314759180) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 8191246185913173721150) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548883) (lf 3309867) (lf 891820485338775620) (lf 548883)) (node (lf 95119098552453) (lf 1053967664244621340) (lf 95119098552453) (lf 95119098552453)) (node (lf 55530505183301) (lf 139654620758136) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025162911) (lf 7969849200743446724620) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 94567664820356) (lf 3375461) (lf 94567664820356) (lf 94567664820356)) (node (lf 92919873962120) (lf 9371972902526925963304) (lf 92919873962120) (lf 92919873962120)) (node (lf 113813212455107) (lf 9372062994310682837068) (lf 113813212455107) (lf 113813212455107)) (node (lf 57731273252903) (lf 7453250300183650320406) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10182836931262867980292) (lf 954863185621057590) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11216124826914660876304) (lf 9372062981116543303732) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1080978823360118928) (lf 8855473106447699329120) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 110621361574202983892762670) (lf 7969849211738563002400) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1946378253) (lf 1053942375476805660) (lf 1946378253) (lf 1946378253)) (node (lf 171527438237736) (lf 9150611983537613340730) (lf 171527438237736) (lf 171527438237736)) (node (lf 53332287348809) (lf 7969876220142187741192) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204243140798) (lf 7453277332776530870314) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 2483101701) (lf 3227961) (lf 936859780147445834) (lf 2483101701)) (node (lf 56628540153895) (lf 8264979106917989695528) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026937276964839556) (lf 981902372551442504) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1843297) (lf 7453160227091591118868) (lf 1843297) (lf 1843297))) (node (node (lf 1187975) (lf 3391851) (lf 1187975) (lf 1187975)) (node (lf 102816082649251) (lf 136350985551916) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921869) (lf 9150593983432754987092) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731273498697) (lf 7969903249436533407766) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 84023517546408279781031942) (lf 123151745351687) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959857203) (lf 954863182198407222) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 9372063008604333998182) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1666396739890462770) (lf 7453232293481722200100) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12819112095) (lf 15435874332) (lf 12819112095) (lf 12819112095)) (node (lf 105015911211163) (lf 117661435084876) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885013) (lf 999873891047030792) (lf 16711885013) (lf 16711885013)) (node (lf 3293449) (lf 972870984980430890) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3457347) (lf 13221666949) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 1026913080728682536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 963883583311200390) (lf 1117018059967332424) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1859683) (lf 7453277320681902964756) (lf 1859683) (lf 1859683))) (node (node (lf 2214731785) (lf 3424627) (lf 2214731785) (lf 2214731785)) (node (lf 11879686315) (lf 9150620983040286703660) (lf 11879686315) (lf 11879686315)) (node (lf 7449747535) (lf 8855419057754612645974) (lf 7449747535) (lf 7449747535)) (node (lf 62129453998121) (lf 747682207518474266) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10805747849) (lf 981877083783626780) (lf 10805747849) (lf 10805747849)) (node (lf 12148170917) (lf 9371909859828724056118) (lf 12148170917) (lf 12148170917)) (node (lf 52232775721031) (lf 5903651732698609958920) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 7453376408669798318116) (lf 7986798679) (lf 7986798679))) (node (node (lf 15100813457) (lf 1008918473160097820) (lf 15100813457) (lf 15100813457)) (node (lf 140200551866551) (lf 119861129461846) (lf 140200551866551) (lf 140200551866551)) (node (lf 794715) (lf 666609717644263436) (lf 794715) (lf 794715)) (node (lf 3277077) (lf 972874283515314224) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205152083120300038) (lf 3244369) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288670245) (lf 8412679160297501147176) (lf 3288670245) (lf 3288670245)) (node (lf 57729796874309) (lf 9150539935839179931724) (lf 57729796874309) (lf 57729796874309)) (node (lf 55531981545509) (lf 7453178242589612261398) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7674638256168252833928) (lf 3441023) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468971) (lf 136351522422836) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 8634085152666482901082) (lf 53331750412361) (lf 53331750412361)) (node (lf 15772237994) (lf 909811794104107034) (lf 15772237994) (lf 15772237994))) (node (node (lf 85232590831888008332066826) (lf 12080021532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841239) (lf 116560715481146) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631447) (lf 765686710423339016) (lf 122609976631447) (lf 122609976631447)) (node (lf 1693419988264484952) (lf 855775195645329446) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 15235113123) (lf 981902372551442460) (lf 15235113123) (lf 15235113123)) (node (lf 6644359235) (lf 136354475212896) (lf 6644359235) (lf 6644359235)) (node (lf 69825498701903) (lf 7969714092754625363980) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277089) (lf 7969903271426765963326) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 936856481612562500) (lf 1335429)) (node (lf 125905424130181) (lf 1117019159478976540) (lf 125905424130181) (lf 125905424130181)) (node (lf 117111747289283) (lf 1026932871938015304) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699612375) (lf 7453376395475658784780) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 112161729912964) (lf 3539301) (lf 112161729912964) (lf 112161729912964)) (node (lf 58826892337187) (lf 9150666016837537234984) (lf 58826892337187) (lf 58826892337187)) (node (lf 129206375243971) (lf 8486466160781729382484) (lf 129206375243971) (lf 129206375243971)) (node (lf 108203214755541699262988326) (lf 792716004769005590) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14295408787) (lf 14228185172) (lf 14295408787) (lf 14295408787)) (node (lf 97318390276241) (lf 12214403126) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107603027) (lf 9371999954911015813216) (lf 6107603027) (lf 6107603027)) (node (lf 62129856716849) (lf 7453376406470775062560) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214846491) (lf 981886979388424220) (lf 2214846491) (lf 2214846491)) (node (lf 171531867422760) (lf 13690830920) (lf 171531867422760) (lf 171531867422760)) (node (lf 66526963769429) (lf 7969885227341442498568) (lf 66526963769429) (lf 66526963769429)) (node (lf 3219847) (lf 7969849217236121141290) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 972888577569128522) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 116559507521576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630151028807) (lf 1117010363385823304) (lf 56630151028807) (lf 56630151028807)) (node (lf 6510223393) (lf 7305604288900155785236) (lf 6510223393) (lf 6510223393))) (node (node (lf 1302663) (lf 3244399) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 1035922479140896812) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 114912724082829) (lf 9150611997831264501844) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454243881) (lf 8191327228716233981974) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 12282224791) (lf 1144030862645379156) (lf 12282224791) (lf 12282224791)) (node (lf 12148170915) (lf 1116992771199664182) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 5460866824533992112136) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 7453250307880231714852) (lf 1859795) (lf 1859795))) (node (node (lf 14966579355) (lf 17046683676) (lf 14966579355) (lf 14966579355)) (node (lf 1482925) (lf 126457528238156) (lf 1482925) (lf 1482925)) (node (lf 6376087579) (lf 5903624713299868942348) (lf 6376087579) (lf 6376087579)) (node (lf 3244301) (lf 855780693203468336) (lf 3244301) (lf 3244301)))) (node (node (node (lf 188423) (lf 3227975) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 1116985074618269736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 1144040757645852744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913024067) (lf 855765300040679444) (lf 6913024067) (lf 6913024067))) (node (node (lf 5436088337) (lf 3375481) (lf 5436088337) (lf 5436088337)) (node (lf 11879686309) (lf 9150404814656219037748) (lf 11879686309) (lf 11879686309)) (node (lf 6375989319) (lf 8486511197877514797142) (lf 6375989319) (lf 6375989319)) (node (lf 108807751456828358694338600) (lf 7969786158045244817434) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 87970997764232) (lf 1053934678895296540) (lf 87970997764232) (lf 87970997764232)) (node (lf 99517749035156) (lf 9150566945342316298294) (lf 99517749035156) (lf 99517749035156)) (node (lf 103367511432038939215151174) (lf 7969714090555602108424) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 8191264186018032074788) (lf 16712130791) (lf 16712130791))) (node (node (lf 2885984291) (lf 1080976068271767580) (lf 2885984291) (lf 2885984291)) (node (lf 140200551833759) (lf 128657222615126) (lf 140200551833759) (lf 140200551833759)) (node (lf 794709) (lf 6493929530858903093260) (lf 794709) (lf 794709)) (node (lf 3227927) (lf 7453367415764194721854) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106507) (lf 3359063) (lf 106507) (lf 106507)) (node (lf 7046766629) (lf 8265123222106065813544) (lf 7046766629) (lf 7046766629)) (node (lf 57729259970569) (lf 8412697194487219961932) (lf 57729259970569) (lf 57729259970569)) (node (lf 13134550210374361710628) (lf 7969714098252183502870) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1812127763) (lf 98965106622492) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 8265060178308352278580) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 9150612001129799385178) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826572574827) (lf 972862188887408666) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 120407194820755) (lf 1008905279020367900) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505322647) (lf 126456320278586) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 792708308187611144) (lf 135804653068439) (lf 135804653068439)) (node (lf 2040024) (lf 8191246172719034187814) (lf 2040024) (lf 2040024))) (node (node (lf 55528357437477) (lf 1026940568519524380) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161584323) (lf 131956697071716) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451407) (lf 738667311682322444) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227941) (lf 7969930293024530235454) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 972881980096708670) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1144034160575987740) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161633475) (lf 136354877866086) (lf 14161633475) (lf 14161633475)) (node (lf 105785658223678075989245982) (lf 7969759128750899150860) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 80999653353768227677749252) (lf 3211615) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046766601) (lf 8412724196293774934056) (lf 7046766601) (lf 7046766601)) (node (lf 99135754527527676485877828) (lf 8412724216084984234060) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369781412) (lf 7969732112650693017622) (lf 15369781412) (lf 15369781412))) (node (node (lf 10403111059) (lf 1080956277062172683) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 9371927873127721943092) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 9372026973210245202010) (lf 132505178595533) (lf 132505178595533)) (node (lf 61030076833871) (lf 7453232291282698944544) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 119859250970779) (lf 100060390408220) (lf 119859250970779) (lf 119859250970779)) (node (lf 1107986125593821334) (lf 8634031091878768312378) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076770979996205891734) (lf 7969849198544423469064) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884563640382) (lf 909818391173873702) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1335443) (lf 3375413) (lf 936857581124190278) (lf 1335443)) (node (lf 8412526040113757855906) (lf 8264916056523206393896) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125907840311429) (lf 981901273039798344) (lf 125907840311429) (lf 125907840311429)) (node (lf 140202699579551) (lf 8191264172823892541452) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 253963) (lf 3506535) (lf 253963) (lf 253963)) (node (lf 90068884532266470469812234) (lf 102266124582956) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 981897982156300482) (lf 8265123246295321624660) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 135255434215590) (lf 855766399552307222) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 117110136283269) (lf 15436144742) (lf 117110136283269) (lf 117110136283269)) (node (lf 1080961229026328744) (lf 123157516910646) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295916739) (lf 9150621013826612281444) (lf 14295916739) (lf 14295916739)) (node (lf 1974480) (lf 8191264183819008819232) (lf 1974480) (lf 1974480))) (node (node (lf 4228112411) (lf 589852) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814629402) (lf 15301640264) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136903762043093) (lf 909801898499457032) (lf 136903762043093) (lf 136903762043093)) (node (lf 3350935) (lf 891806192090267690) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3211583) (lf 999917871914795096) (lf 10000343173)) (node (lf 127004935774371) (lf 126455112319016) (lf 127004935774371) (lf 127004935774371)) (node (lf 98531217785703672605851654) (lf 1053965465221333064) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709622460577) (lf 7305631310497920057364) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1695919) (lf 3375473) (lf 1695919) (lf 1695919)) (node (lf 26941055131685) (lf 8486457131592242069548) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362968260748) (lf 8855491114249139077204) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129454227529) (lf 7305631313796454940698) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7896026205551422750854) (lf 810740295393411100) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824099) (lf 8634031089679745056822) (lf 12550824099) (lf 12550824099)) (node (lf 118761551708356) (lf 5682263782215928414216) (lf 118761551708356) (lf 118761551708356)) (node (lf 8523817079) (lf 7969786163542802956324) (lf 8523817079) (lf 8523817079))) (node (node (lf 53328528793629) (lf 123151745351708) (lf 53328528793629) (lf 53328528793629)) (node (lf 11732412989545260630046) (lf 123159530176596) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245001371) (lf 7010429357724455305228) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 7674755358550294872112) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3162443) (lf 1368199) (lf 1368199)) (node (lf 57727112241189) (lf 8043735271623384268840) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852103) (lf 1144046255204073544) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772475619) (lf 7969903248337021779988) (lf 15772475619) (lf 15772475619))) (node (node (lf 14026940557) (lf 3506553) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 117659824472116) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 9371981935014948159574) (lf 14966989007) (lf 14966989007)) (node (lf 1630363545429098570) (lf 7453367395972985421850) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 118757994430600) (lf 11543085084) (lf 118757994430600) (lf 118757994430600)) (node (lf 7986470967) (lf 9150611981338590085174) (lf 7986470967) (lf 7986470967)) (node (lf 119311441748119) (lf 6494001586253917896712) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783927) (lf 7453250308979743342630) (lf 17114783927) (lf 17114783927))) (node (node (lf 11476967587) (lf 1008922871206674460) (lf 11476967587) (lf 11476967587)) (node (lf 1144019320927797406) (lf 126458467762266) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 630813) (lf 7305604284502109274124) (lf 630813) (lf 630813)) (node (lf 3195163) (lf 7453376422963449479230) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286731) (lf 3195179) (lf 104460987465790) (lf 286731)) (node (lf 125905424130211) (lf 1080987063388209180) (lf 125905424130211) (lf 125905424130211)) (node (lf 46734412128323) (lf 139653681234026) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025195679) (lf 7969786150348663422988) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 112709673787525) (lf 3318163) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318121808009) (lf 8634103139577201721384) (lf 97318121808009) (lf 97318121808009)) (node (lf 99740291179273090748661770) (lf 9150611993433217990732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892455) (lf 7969741119849947774998) (lf 1892455) (lf 1892455))) (node (node (lf 14161240211) (lf 12214919222) (lf 14161240211) (lf 14161240211)) (node (lf 11215841098488869093392) (lf 9371954894725486215220) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178579089) (lf 9150612004428334268512) (lf 132505178579089) (lf 132505178579089)) (node (lf 110620845065368920025317422) (lf 7453277327278972731424) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143888236557) (lf 981884780365135900) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120623157) (lf 9150566947541339553850) (lf 8120623157) (lf 8120623157)) (node (lf 53332287348821) (lf 7305793433487435923464) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114775742) (lf 999890383721447462) (lf 17114775742) (lf 17114775742)))) (node (node (node (lf 1089541) (lf 3522871) (lf 999907976310145094) (lf 1089541)) (node (lf 8412526040113757855876) (lf 100066832859176) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026932878448541828) (lf 1053958868151468104) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9371954918371161129118) (lf 972854492306014220) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 647199) (lf 3309929) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 125355869110316) (lf 102815948431523) (lf 102815948431523)) (node (lf 1053962173398212802) (lf 8486511196778003169364) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1108012517094375590) (lf 7969885235038023893014) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10256777031044682629126) (lf 16107233392) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1080961228892078224) (lf 131953610063926) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134419) (lf 9372063007504822370404) (lf 14430134419) (lf 14430134419)) (node (lf 16174940336) (lf 972865487824945184) (lf 16174940336) (lf 16174940336))) (node (node (lf 6375858207) (lf 14630469660) (lf 6375858207) (lf 6375858207)) (node (lf 12550758555) (lf 16643981384) (lf 12550758555) (lf 12550758555)) (node (lf 16711885015) (lf 8191327221019652587528) (lf 16711885015) (lf 16711885015)) (node (lf 3211529) (lf 909820590197129258) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3326271) (lf 11074117765) (lf 11074117765)) (node (lf 100617059360931) (lf 139649252048936) (lf 100617059360931) (lf 100617059360931)) (node (lf 127007486173379) (lf 1035953265466703944) (lf 127007486173379) (lf 127007486173379)) (node (lf 123709957996704) (lf 7453232284685629177876) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 2214731789) (lf 3482023) (lf 2214731789) (lf 2214731789)) (node (lf 1351106279510458404) (lf 8486511174787770613804) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 9372026969911710318676) (lf 5436465227) (lf 5436465227)) (node (lf 57731139051561) (lf 7969732114849716273178) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10805764233) (lf 92363808899100) (lf 10805764233) (lf 10805764233)) (node (lf 3557187621) (lf 8265105215404137693238) (lf 3557187621) (lf 3557187621)) (node (lf 118761551593620) (lf 7453160220494521352200) (lf 118761551593620) (lf 118761551593620)) (node (lf 8523800679) (lf 855774096133701668) (lf 8523800679) (lf 8523800679))) (node (node (lf 1297089471455674384) (lf 139646433034268) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 96114251522628260181950494) (lf 131955623329876) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122060489179290) (lf 7674512144379207122956) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178773) (lf 909823889134665776) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205138888510980100) (lf 3342667) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 2751782921) (lf 8855392010868080934952) (lf 2751782921) (lf 2751782921)) (node (lf 48933166964745) (lf 8412670172889455689804) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772442787) (lf 972858890352525332) (lf 15772442787) (lf 15772442787))) (node (node (lf 11879587985) (lf 3359103) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 126455917625396) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 9372062999808240975958) (lf 1712209) (lf 1712209)) (node (lf 129207851638955) (lf 7674755346455666966554) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 32437673615379) (lf 1026915279751708700) (lf 32437673615379) (lf 32437673615379)) (node (lf 34638307581975) (lf 9150666024534118629430) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 747672311913824264) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372063017957162926262) (lf 7305766428382346068006) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12013854883) (lf 1080980466318344220) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 126458870415456) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701915) (lf 7231844329804901122060) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178785) (lf 891817186803892286) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548899) (lf 3375405) (lf 7674755369545411149892) (lf 548899)) (node (lf 125905692598437) (lf 1080989262411497500) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042054213) (lf 954875276826345544) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202833862863) (lf 855760901994168332) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 112159850864772) (lf 3391845) (lf 112159850864772) (lf 112159850864772)) (node (lf 96768366002312) (lf 8855473075661373751336) (lf 96768366002312) (lf 96768366002312)) (node (lf 120410416455883) (lf 8043744303011894837332) (lf 120410416455883) (lf 120410416455883)) (node (lf 61029808136231) (lf 7969759134248457289750) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10182981046450943836164) (lf 1008906381149601846) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 97318524526761) (lf 102266795671606) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080987069898670224) (lf 9371981940512506298464) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1974385) (lf 855771897110446112) (lf 1974385) (lf 1974385))) (node (node (lf 18143888187405) (lf 1116992771199516700) (lf 18143888187405) (lf 18143888187405)) (node (lf 171531867439156) (lf 9371972912422530613306) (lf 171531867439156) (lf 171531867439156)) (node (lf 66526963769431) (lf 882780300735184904) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162371) (lf 7969786166841337839658) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 936859780550099018) (lf 4630585349)) (node (lf 56628540137507) (lf 9150422822457658785832) (lf 56628540137507) (lf 56628540137507)) (node (lf 1630279) (lf 1008923970718318664) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 7969669061156398088212) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1302673) (lf 3441003) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 139649520484396) (lf 129204361715875) (lf 129204361715875)) (node (lf 42336231399437) (lf 9371954912317672259668) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273498665) (lf 8191264178321450680342) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10671546515) (lf 123151745351691) (lf 10671546515) (lf 10671546515)) (node (lf 3959873587) (lf 963870381587365942) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 9150666053121420951658) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 8191102056431446442020) (lf 2023651) (lf 2023651))) (node (node (lf 14966595743) (lf 15704342556) (lf 14966595743) (lf 14966595743)) (node (lf 855786745484361882) (lf 119860458373196) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711950553) (lf 74774173515784) (lf 16711950553) (lf 16711950553)) (node (lf 3326217) (lf 93465871188010) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 13221798021) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 1035920280117641256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035941177349128326) (lf 1053968763756265544) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6913040483) (lf 792714905257377812) (lf 6913040483) (lf 6913040483))) (node (node (lf 3288473609) (lf 3473779) (lf 3288473609) (lf 3288473609)) (node (lf 11611234469) (lf 9150666019036560490540) (lf 11611234469) (lf 11611234469)) (node (lf 5302214727) (lf 9150566962934502342742) (lf 5302214727) (lf 5302214727)) (node (lf 66527500509225) (lf 7453250302382673575962) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14563942549) (lf 1008898681950502940) (lf 14563942549) (lf 14563942549)) (node (lf 12148170901) (lf 8265123229802647207990) (lf 12148170901) (lf 12148170901)) (node (lf 52232775720983) (lf 7453178234893030866952) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798647) (lf 891802893555384356) (lf 7986798647) (lf 7986798647))) (node (node (lf 123156108132496) (lf 1026932871938015260) (lf 123156108132496) (lf 123156108132496)) (node (lf 140200551866543) (lf 123159664394326) (lf 140200551866543) (lf 140200551866543)) (node (lf 745557) (lf 666609718046916620) (lf 745557) (lf 745557)) (node (lf 3293461) (lf 999895881279586352) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11342520453) (lf 3293521) (lf 11342520453) (lf 11342520453)) (node (lf 26940786647049) (lf 8634040089182418419752) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 9371900864724097204300) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731139018789) (lf 7969687076654419230742) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 139650057355316) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192783) (lf 8855446081551400173658) (lf 62128917192783) (lf 62128917192783)) (node (lf 129207784521898) (lf 909811794506760218) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 85232590957989897477251082) (lf 918833285130780700) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 100617327796375) (lf 117660227125306) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 7010555456314998652936) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712122584) (lf 7453367402570055188518) (lf 16712122584) (lf 16712122584))) (node (node (lf 8338730055520019054755) (lf 1026938369496236060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97322144410151951708749891) (lf 139653010145376) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 69825498701855) (lf 7010501415318493364236) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293473) (lf 8191264200311683235902) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 972885278631592004) (lf 1597573)) (node (lf 125906229502117) (lf 1117021358502264860) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311491) (lf 1035940071326974024) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610245099679) (lf 7969885229540465754124) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 139275) (lf 3359079) (lf 139275) (lf 139275)) (node (lf 58827831877675) (lf 9372026945722454507560) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 8634040113371674230868) (lf 129207314784459) (lf 129207314784459)) (node (lf 108203214782563847118569510) (lf 7305766419586253045782) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 117110136283283) (lf 14362402902) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833321) (lf 112162400469046) (lf 132503030833321) (lf 132503030833321)) (node (lf 5704933443) (lf 9150666047623862812768) (lf 5704933443) (lf 5704933443)) (node (lf 62129454063665) (lf 7969885240535582031904) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214846487) (lf 1008908577555300380) (lf 2214846487) (lf 2214846487)) (node (lf 1531963) (lf 14227767368) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 891787499989942280) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 855777394668585002) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 111058057232458) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 117659019165736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687899719) (lf 1008926169741606984) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332287299617) (lf 7453178241490100633620) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1433735) (lf 3260783) (lf 1433735) (lf 1433735)) (node (lf 1053944579064430763) (lf 1116987273641525292) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 112713566560397) (lf 8634112170965712289876) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500755017) (lf 972859989864153110) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14429708439) (lf 1008923973335646294) (lf 14429708439) (lf 14429708439)) (node (lf 12148170899) (lf 7822338321638029361206) (lf 12148170899) (lf 12148170899)) (node (lf 5704818709) (lf 5682227753418909384712) (lf 5704818709) (lf 5704818709)) (node (lf 1859763) (lf 7969759141945038684196) (lf 1859763) (lf 1859763))) (node (node (lf 12819095703) (lf 112155286896668) (lf 12819095703) (lf 12819095703)) (node (lf 12483723436) (lf 128656551526476) (lf 12483723436) (lf 12483723436)) (node (lf 6107521051) (lf 6051198665889813790732) (lf 6107521051) (lf 6107521051)) (node (lf 3260685) (lf 7453367408067613327408) (lf 3260685) (lf 3260685)))) (node (node (node (lf 319495) (lf 3260743) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 8265060171711282511912) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 1080992560946430024) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504023779) (lf 7453367392674450538516) (lf 15504023779) (lf 15504023779))) (node (node (lf 5436219409) (lf 3408249) (lf 5436219409) (lf 5436219409)) (node (lf 97318390243469) (lf 102266661453876) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 8855446079352376918102) (lf 7449731143) (lf 7449731143)) (node (lf 108807751488355205487591464) (lf 792718203792261146) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 972865490509791368) (lf 1080956277062172700) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1499191) (lf 9371927874227233570870) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 6125057697579801018376) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 909817291662245924) (lf 16712130775) (lf 16712130775))) (node (node (lf 2886000675) (lf 1117004865827602460) (lf 2886000675) (lf 2886000675)) (node (lf 860289795624386718) (lf 131955757547606) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 794701) (lf 7453160222693544607756) (lf 794701) (lf 794701)) (node (lf 3277079) (lf 7674728344649111994430) (lf 3277079) (lf 3277079)))) (node (node (node (lf 221195) (lf 3408215) (lf 221195) (lf 221195)) (node (lf 57727112224777) (lf 8412697174696010661928) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333810761) (lf 8486484170782192386124) (lf 57730333810761) (lf 57730333810761)) (node (lf 1603336999258325028) (lf 720658410730946582) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10134659219) (lf 1105948) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 8043735278220454035508) (lf 11879702695) (lf 11879702695)) (node (lf 101553901283135817486237712) (lf 8634112174264247173210) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826572574823) (lf 972862189290061850) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 120409073901723) (lf 1026919677798285340) (lf 120409073901723) (lf 120409073901723)) (node (lf 135801968320663) (lf 128655343566906) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 7231979435594699227144) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 891803992664358950) (lf 2089087) (lf 2089087))) (node (node (lf 55528894308389) (lf 1035947767908483100) (lf 55528894308389) (lf 55528894308389)) (node (lf 15235326147) (lf 136354743648356) (lf 15235326147) (lf 15235326147)) (node (lf 105784551419033653416149022) (lf 7453232280287582666764) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309861) (lf 8191291221909447508030) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 972881980499361854) (lf 286725)) (node (lf 88255274414894044227608580) (lf 1026943867054456860) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15235375299) (lf 139653412798566) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195735) (lf 765688909446594572) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 81000833945388945089052676) (lf 3244383) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318121824421) (lf 8486511172588747358248) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 8486511192379956658252) (lf 1663051) (lf 1663051)) (node (lf 125909249589412) (lf 738672809240461334) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 12013723795) (lf 11543085063) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 8412724202890844700724) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 9372063002007264231514) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438324303) (lf 7969741125347505913888) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 119859250946194) (lf 918834384642424860) (lf 119859250946194) (lf 119859250946194)) (node (lf 1107989974220062870) (lf 9150539925943575281722) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061472918) (lf 8191210127429340741640) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720444884563509310) (lf 909818391576526886) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1597587) (lf 3391797) (lf 8191327255104513048646) (lf 1597587)) (node (lf 8412490009117514285188) (lf 8412490009113151242280) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377182341) (lf 1008922871206674504) (lf 125908377182341) (lf 125908377182341)) (node (lf 9371954918371161194702) (lf 909804097522712588) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 385035) (lf 3539303) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 11543314476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053955576194228418) (lf 8412697198885266473044) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 127008761233574) (lf 7453367393773962166294) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 954862087049461892) (lf 15435874315) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8855234388183685070992) (lf 125356540198966) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14295916691) (lf 8855491123045232099428) (lf 14295916691) (lf 14295916691)) (node (lf 1974448) (lf 909815092638990368) (lf 1974448) (lf 1974448))) (node (node (lf 6375596059) (lf 13690830876) (lf 6375596059) (lf 6375596059)) (node (lf 12819325099) (lf 15435874376) (lf 12819325099) (lf 12819325099)) (node (lf 14564384981) (lf 909801898902110216) (lf 14564384981) (lf 14564384981)) (node (lf 3482023) (lf 7674755355251759988778) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3244351) (lf 118754638626904) (lf 11074084997)) (node (lf 100617059377319) (lf 128654135607336) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821732469624815622) (lf 1080987063388209224) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709958062288) (lf 7453205263087864905748) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 927837191354318982) (lf 3408241) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26941055131661) (lf 9150539918246993887276) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713499443340) (lf 9150639019429028773972) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129454227497) (lf 7453205266386399789082) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10805764245) (lf 819747494782369820) (lf 10805764245) (lf 10805764245)) (node (lf 12550824083) (lf 9150539923744552026166) (lf 12550824083) (lf 12550824083)) (node (lf 118761551708308) (lf 5903624711100845686792) (lf 118761551708308) (lf 118761551708308)) (node (lf 8121147495) (lf 792723701350400036) (lf 8121147495) (lf 8121147495))) (node (node (lf 53328528777233) (lf 126450682888220) (lf 53328528777233) (lf 53328528777233)) (node (lf 11732696719070832541742) (lf 125358553464916) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 120410684874907) (lf 7231790286609372577804) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 7969903263730184568880) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3195211) (lf 1630343) (lf 1630343)) (node (lf 3288670247) (lf 8265096200508301541416) (lf 3288670247) (lf 3288670247)) (node (lf 57729796874311) (lf 1144050653250650184) (lf 57729796874311) (lf 57729796874311)) (node (lf 15504007363) (lf 8191264177221939052564) (lf 15504007363) (lf 15504007363))) (node (node (lf 10805715081) (lf 3187075) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 119858847760436) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 9150639020528540401750) (lf 13893198023) (lf 13893198023)) (node (lf 1630363545429098538) (lf 7969876230037792391194) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1269787) (lf 918828887084204060) (lf 1269787) (lf 1269787)) (node (lf 3691307031) (lf 9150620988537844842550) (lf 3691307031) (lf 3691307031)) (node (lf 122610110881991) (lf 7010510420318724866056) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 7453277330577507614758) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013838499) (lf 1026937269984591900) (lf 12013838499) (lf 12013838499)) (node (lf 9371806279240076607646) (lf 128657491050586) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1826911) (lf 7453178237092054122508) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 7674737351848366751806) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548875) (lf 3244331) (lf 7674737355146901635140) (lf 548875)) (node (lf 125905692565667) (lf 1117015860944044060) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042021443) (lf 136355548954736) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025162959) (lf 792710507210866700) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 112711552868493) (lf 3342687) (lf 112711552868493) (lf 112711552868493)) (node (lf 792726454291169416) (lf 8855464068462118993960) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99740291233317385855918090) (lf 9150621000632472748108) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61029942616135) (lf 747680008495218710) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7748434236364146507923) (lf 12214255627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494582086001678942224) (lf 9150611980239078457396) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353681) (lf 9371972933313251541088) (lf 132506252353681) (lf 132506252353681)) (node (lf 110621361578709332567638062) (lf 792721502327144480) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 2214830107) (lf 1008906378532012060) (lf 2214830107) (lf 2214830107)) (node (lf 8120623145) (lf 8412724206189379584058) (lf 8120623145) (lf 8120623145)) (node (lf 48934106603593) (lf 7453367386077380771848) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204243140798) (lf 999890384124100646) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 872488965) (lf 3178809) (lf 108859033976902) (lf 872488965)) (node (lf 1368103) (lf 819747495990444072) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 1117009263874179144) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9371954918370892693662) (lf 972854492708667404) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 647215) (lf 3342697) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 126455380754476) (lf 129204227498147) (lf 129204227498147)) (node (lf 1679437) (lf 8634085149367948017748) (lf 1679437) (lf 1679437)) (node (lf 62129454243941) (lf 8191246163922941165590) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10256777044238822162438) (lf 16644104312) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 9150639029324633423974) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 87968313049120) (lf 811091) (lf 811091))) (node (node (lf 10805829787) (lf 15033171996) (lf 10805829787) (lf 10805829787)) (node (lf 105015911276715) (lf 17046683720) (lf 105015911276715) (lf 105015911276715)) (node (lf 136904298930389) (lf 972852293282758664) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 909820590599782442) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 918826688061177896) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023044291) (lf 1053967664244621384) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013431976446263456) (lf 747678908983590932) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 3288473613) (lf 3359091) (lf 3288473613) (lf 3288473613)) (node (lf 1351104630041640972) (lf 9150593961442522431532) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 9372062998708729348180) (lf 5436465223) (lf 5436465223)) (node (lf 66528037642313) (lf 7453232287984164061210) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14563942551) (lf 918826688060915740) (lf 14563942551) (lf 14563942551)) (node (lf 3557072917) (lf 8486466144289054965814) (lf 3557072917) (lf 3557072917)) (node (lf 1761367) (lf 7969669054559328321544) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 855774096536354852) (lf 8523800663) (lf 8523800663))) (node (node (lf 1297089471455658000) (lf 954875276826345500) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 105015911309487) (lf 136353669906516) (lf 105015911309487) (lf 105015911309487)) (node (lf 120410617757850) (lf 7969660049559096819724) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195157) (lf 936845486496284720) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605864921497911300) (lf 3178833) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046766631) (lf 9150539916047970631720) (lf 7046766631) (lf 7046766631)) (node (lf 57729259986953) (lf 8486457149184428113996) (lf 57729259986953) (lf 57729259986953)) (node (lf 8634112179769926238370) (lf 81371243282452) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14027071633) (lf 3383707) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 128654940913716) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412365) (lf 8412724223781565628506) (lf 53331750412365) (lf 53331750412365)) (node (lf 15772434634) (lf 7969903251635556663322) (lf 15772434634) (lf 15772434634))) (node (node (lf 50031738740763) (lf 1116987273641295900) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104730988573316399126) (lf 9372062982216054931510) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 7453250292487068925960) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 7453340380972290916390) (lf 2039929) (lf 2039929))) (node (node (lf 15235080355) (lf 1117009263874179100) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 128657893703776) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001999) (lf 7305631306099873546252) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211553) (lf 891817187206545470) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 7969903274725300846660) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 1117018059967332380) (lf 99517145063557) (lf 99517145063557)) (node (lf 55531042086981) (lf 981896874993221704) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202833862815) (lf 855760902396821516) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 918828891648401540) (lf 3424613) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 96768365985928) (lf 9150620980841263448104) (lf 96768365985928) (lf 96768365985928)) (node (lf 129206509478091) (lf 8265105231896812109908) (lf 129206509478091) (lf 129206509478091)) (node (lf 108203214782563847118798918) (lf 7453277321781414592534) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10182981059645083369476) (lf 12483354682) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 132503030849709) (lf 8633913996089433210934) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 8855491120846208843872) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 855771897513099296) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214830093) (lf 12482723868) (lf 2214830093) (lf 2214830093)) (node (lf 1405189058061565992) (lf 9150666026733141884986) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 66526426882121) (lf 7453376393276635529224) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 792726999885283370) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3309881) (lf 8191327257303536304202) (lf 1409392645)) (node (lf 56628540203047) (lf 11274879016) (lf 56628540203047) (lf 56628540203047)) (node (lf 56629748359235) (lf 1026938369496236104) (lf 56629748359235) (lf 56629748359235)) (node (lf 53332690018337) (lf 6125012668180596998164) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1433745) (lf 3457387) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 954857684640268332) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 8486529211176512684116) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 909809595080851478) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12282159251) (lf 126452897726536) (lf 12282159251) (lf 12282159251)) (node (lf 12282405043) (lf 981884780365283382) (lf 12282405043) (lf 12282405043)) (node (lf 5704933445) (lf 9372063010803357253738) (lf 5704933445) (lf 5704933445)) (node (lf 2023635) (lf 747687705076613156) (lf 2023635) (lf 2023635))) (node (node (lf 10671579287) (lf 16107044892) (lf 10671579287) (lf 10671579287)) (node (lf 1532085) (lf 123158993305676) (lf 1532085) (lf 1532085)) (node (lf 1117015867454570708) (lf 5534689831825006821388) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3178765) (lf 7453340386469849055280) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322021408760414342) (lf 1053934678895558696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 1080990361923141704) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181475939) (lf 7453340371076686266388) (lf 7181475939) (lf 7181475939))) (node (node (lf 5435957257) (lf 3506547) (lf 5435957257) (lf 5435957257)) (node (lf 95119232770189) (lf 9372062976718496792620) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 9371927891819419615318) (lf 6375989323) (lf 6375989323)) (node (lf 108807751488355205487820872) (lf 7969759136447480545306) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 14563844233) (lf 1026913080728420380) (lf 14563844233) (lf 14563844233)) (node (lf 99517816152213) (lf 8412697182392592056374) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 7969687068957837836296) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 7674755351953225105444) (lf 7986667575) (lf 7986667575))) (node (node (lf 1335331) (lf 1035940071326973980) (lf 1335331) (lf 1335331)) (node (lf 140200551866527) (lf 125358687682646) (lf 140200551866527) (lf 140200551866527)) (node (lf 745549) (lf 6051207673089068548108) (lf 745549) (lf 745549)) (node (lf 3162391) (lf 96764406071344) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11342585993) (lf 3342673) (lf 11342585993) (lf 11342585993)) (node (lf 57727649128485) (lf 9150548923247225389096) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333745221) (lf 8043744298613848326220) (lf 57730333745221) (lf 57730333745221)) (node (lf 1603338648727339076) (lf 8191048005539336503318) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 1008905279020531764) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 9150593986731289870426) (lf 62127843418185) (lf 62127843418185)) (node (lf 129207784521898) (lf 7969930273233320935450) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 85232590957989897410068490) (lf 954862082686615580) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642742935) (lf 123157785346106) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 7453277314084833198088) (lf 135804653068487) (lf 135804653068487)) (node (lf 2040054) (lf 7453376409769309945894) (lf 2040054) (lf 2040054))) (node (node (lf 1351717) (lf 1117010363385823260) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 126459138850916) (lf 13356277955) (lf 13356277955)) (node (lf 52232909938767) (lf 7453223273088327909388) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178789) (lf 909831585313407038) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3260721) (lf 999906876395864132) (lf 1204359)) (node (lf 125905692565637) (lf 1117024657037197340) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182403) (lf 1080976068271767624) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202699612367) (lf 891789699013197836) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 253969) (lf 3408231) (lf 253969) (lf 253969)) (node (lf 90067113590792198824411146) (lf 98967589650476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509461699) (lf 8855401042256591503444) (lf 129206509461699) (lf 129206509461699)) (node (lf 127008828350631) (lf 7453340372176197894166) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12147925125) (lf 14630838362) (lf 12147925125) (lf 12147925125)) (node (lf 132503030833297) (lf 116560447045686) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 9372026976508780085344) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792662138960) (lf 891800694129475616) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 4228128799) (lf 1026922976333217820) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 14362001480) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769417) (lf 7674755336560062316552) (lf 66526963769417) (lf 66526963769417)) (node (lf 3252619) (lf 855777395071238186) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 972891875701358672) (lf 4630683653)) (node (lf 88859811120685952419553286) (lf 119858042454056) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630151012419) (lf 1035947767908483144) (lf 56630151012419) (lf 56630151012419)) (node (lf 123710025179345) (lf 7969687075554907602964) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1695879) (lf 3285391) (lf 1695879) (lf 1695879)) (node (lf 1053944578930204834) (lf 8043699245025388494892) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912724033677) (lf 8855473099850629562452) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500754985) (lf 82470754910230) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429905047) (lf 1144031961552699403) (lf 14429905047) (lf 14429905047)) (node (lf 12550856883) (lf 8043699250522946633782) (lf 12550856883) (lf 12550856883)) (node (lf 12544182333624451366932) (lf 5903588682303826657288) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1728691) (lf 765702103586127908) (lf 1728691) (lf 1728691))) (node (node (lf 14966579351) (lf 116553870278684) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 136353133035596) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 6124985642184786214924) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 882802290967740464) (lf 3293453) (lf 3293453)))) (node (node (node (lf 581639) (lf 3293511) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 8412634124301227360296) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964805) (lf 1117021358502264904) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772459235) (lf 882786897804951572) (lf 15772459235) (lf 15772459235))) (node (node (lf 9731940489) (lf 3424633) (lf 9731940489) (lf 9731940489)) (node (lf 11879686285) (lf 12080185396) (lf 11879686285) (lf 11879686285)) (node (lf 7449862223) (lf 9150593984532266614870) (lf 7449862223) (lf 7449862223)) (node (lf 108807751488355205353373736) (lf 7453340374375221149722) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 118757994446996) (lf 1116985074618007580) (lf 118757994446996) (lf 118757994446996)) (node (lf 3691405351) (lf 8412724203990356328502) (lf 3691405351) (lf 3691405351)) (node (lf 103367511405016791359471638) (lf 7453223270889304653832) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130743) (lf 8191327236412815376420) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422904355) (lf 1144026463994478620) (lf 3422904355) (lf 3422904355)) (node (lf 1144019321196298414) (lf 136353804124246) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 794653) (lf 7969669056758351577100) (lf 794653) (lf 794653)) (node (lf 3293463) (lf 7969876249829001691198) (lf 3293463) (lf 3293463)))) (node (node (node (lf 352267) (lf 3473751) (lf 352267) (lf 352267)) (node (lf 3288670217) (lf 8486484150990983086120) (lf 3288670217) (lf 3288670217)) (node (lf 48933703852041) (lf 8855419052257054507084) (lf 48933703852041) (lf 48933703852041)) (node (lf 1603338648727093284) (lf 6272631657866327261206) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 10403094675) (lf 136348502523932) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 8265105214304626065460) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298487312) (lf 9371981937213971415130) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856897103) (lf 84669778165786) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 120409073868947) (lf 1080962874132037660) (lf 120409073868947) (lf 120409073868947)) (node (lf 855784546461073558) (lf 136351925076026) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061571270) (lf 7305766411889671651336) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975227999) (lf 7674755353052736733222) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 55528894341157) (lf 1053962166686400540) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 139653278580836) (lf 13624729795) (lf 13624729795)) (node (lf 105785658228184424664186910) (lf 7969741114352389636108) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3162407) (lf 936853183077679166) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3326247) (lf 999903577860980798) (lf 548869)) (node (lf 95119098552483) (lf 1035951066443415580) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613893) (lf 131957099724906) (lf 1613893) (lf 1613893)) (node (lf 123710025195727) (lf 7010555458514021908492) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 81000834017446539126980612) (lf 3277151) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92919941079177) (lf 9150593959243499175976) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829979623499) (lf 8634085144969901506636) (lf 58829979623499) (lf 58829979623499)) (node (lf 125909249589412) (lf 7305658333195195957270) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 14161207443) (lf 12080701492) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672361) (lf 8486511179185817124916) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353741) (lf 8486529217773582450784) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438291535) (lf 747685506053357600) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 981886983952621714) (lf 954863182198259740) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9076653868811560468630) (lf 9150548933142830039098) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 855758702970912776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310257855) (lf 936839988938145830) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597603) (lf 3473717) (lf 972886378143219782) (lf 1597603)) (node (lf 8412526037914533249156) (lf 9150359772062875484200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276964839618) (lf 1026937269984591944) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8265145767599913156766) (lf 909804097925365772) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 647179) (lf 3178857) (lf 647179) (lf 647179)) (node (lf 96218878664867) (lf 116559775957036) (lf 96218878664867) (lf 96218878664867)) (node (lf 1053962173398221003) (lf 9150566961834990714964) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1108012517094375590) (lf 882787997316579350) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1237015) (lf 15704580202) (lf 1237015) (lf 1237015)) (node (lf 1080961229026328720) (lf 126456051843126) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698602707) (lf 9150639028225121796196) (lf 14698602707) (lf 14698602707)) (node (lf 16174940336) (lf 909815093041643552) (lf 16174940336) (lf 16174940336))) (node (node (lf 4228112407) (lf 14227767324) (lf 4228112407) (lf 4228112407)) (node (lf 12819325083) (lf 15704342600) (lf 12819325083) (lf 12819325083)) (node (lf 136904298930391) (lf 7969930263337716285448) (lf 136904298930391) (lf 136904298930391)) (node (lf 3547567) (lf 7969903260431649685546) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3277119) (lf 122053173510238) (lf 13221568645)) (node (lf 127005338443943) (lf 131952670539816) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768226848774) (lf 1117015860944044104) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1013431976446263456) (lf 7453223277486374420500) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1187857) (lf 3441009) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 9150548925446248644652) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362968211596) (lf 9371999948313946046548) (lf 114362968211596) (lf 114362968211596)) (node (lf 66527500738633) (lf 7969714100451206758426) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10134659209) (lf 837761893560287260) (lf 10134659209) (lf 10134659209)) (node (lf 6863008549520194945170) (lf 9371900852629469298742) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 972894631594852500) (lf 7453151213295266594824) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147479) (lf 7453340379872779288612) (lf 8121147479) (lf 8121147479))) (node (node (lf 1297054836638056464) (lf 131948912115740) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 11732696719070832476190) (lf 126458065109076) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122060489244874) (lf 7305577262904345001996) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293455) (lf 8191264192615101841456) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 8412670153098246389800) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453641) (lf 7896161338824648720460) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007331) (lf 909808495971876884) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879456905) (lf 3219847) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 123157382692916) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 9150666042126304673878) (lf 14966972619) (lf 14966972619)) (node (lf 1630363545428901930) (lf 7453376403172240179226) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 32437673631771) (lf 954857684640038940) (lf 32437673631771) (lf 32437673631771)) (node (lf 7986405415) (lf 9371981917422762115126) (lf 7986405415) (lf 7986405415)) (node (lf 135804653084887) (lf 7453232278088559411208) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781943) (lf 8191147093527231856678) (lf 16577781943) (lf 16577781943))) (node (node (lf 15235063971) (lf 1035944469373550620) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 136354072559706) (lf 1597507) (lf 1597507)) (node (lf 53332690034775) (lf 7969687071156861091852) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 7969885257028256448574) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286739) (lf 3260715) (lf 7969885260326791331908) (lf 286739)) (node (lf 125906229436579) (lf 1144037459110920220) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412161093) (lf 139654083887216) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202833862871) (lf 7453340366678639755276) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 112711552835717) (lf 3514795) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768366002340) (lf 9150611973642008690728) (lf 96768366002340) (lf 96768366002340)) (node (lf 99740291233317385788735498) (lf 9150666036628746534988) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61029942616103) (lf 6494019608349008805910) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1220629) (lf 100064618414134) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795094032) (lf 9150666023434607001652) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1008921229322190992) (lf 8634112177562782056544) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 110621361578709332299202606) (lf 7453340377673756033056) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 15944730714125) (lf 1026920777309929500) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120606761) (lf 9150593969139103825978) (lf 8120606761) (lf 8120606761)) (node (lf 66526426882133) (lf 7674728314962298044424) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114579134) (lf 7010555475006696325162) (lf 17114579134) (lf 17114579134)))) (node (node (node (lf 1409359877) (lf 3211577) (lf 7969930299621600002122) (lf 1409359877)) (node (lf 56628003282983) (lf 102265856147496) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412670172895966150788) (lf 1144030862041055304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9371950412022486253726) (lf 76973196771340) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 81605370723245044590002182) (lf 3359083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167038635) (lf 128654404042796) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921925) (lf 8855446078252865290324) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500755045) (lf 7674755344256643710998) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10256777044239291965446) (lf 17046757502) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3691421747) (lf 139650191573046) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 9150666050922397696102) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 6494001601647080685604) (lf 811059) (lf 811059))) (node (node (lf 10805829783) (lf 15301640220) (lf 10805829783) (lf 10805829783)) (node (lf 105015911276699) (lf 116561923440716) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272277) (lf 972852293685411848) (lf 15101272277) (lf 15101272277)) (node (lf 3260681) (lf 8191327239711350259754) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 954855485617012776) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023109831) (lf 1080989262411497544) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709555343520) (lf 7453250299084138692628) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 5435957261) (lf 3391859) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 9150611975841031946284) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 8412697199984778100822) (lf 6376005711) (lf 6376005711)) (node (lf 66528037642281) (lf 7969741122048971030554) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14563860617) (lf 954855485616750620) (lf 14563860617) (lf 14563860617)) (node (lf 1387137825643986964) (lf 9150548930943806783542) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106587159) (lf 675614717875765256) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800631) (lf 7453367401470543560740) (lf 8523800631) (lf 8523800631))) (node (node (lf 15100813471) (lf 963882476215304220) (lf 15100813471) (lf 15100813471)) (node (lf 105015911309471) (lf 139652204838996) (lf 105015911309471) (lf 105015911309471)) (node (lf 999919527894007962) (lf 8191020978444014092300) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227925) (lf 8191327243009885143088) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740205152082650513412) (lf 3211601) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57727112241161) (lf 8265105207707556298792) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852101) (lf 8634031101774372962380) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876069) (lf 7010456384819777716246) (lf 1876069) (lf 1876069))) (node (node (lf 14027202705) (lf 3408255) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 131953475846196) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434573) (lf 8486511200076538052698) (lf 62127843434573) (lf 62127843434573)) (node (lf 15772434602) (lf 8191264180520473935898) (lf 15772434602) (lf 15772434602))) (node (node (lf 85231410240267290920763402) (lf 819754091852234780) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841255) (lf 12482838586) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631495) (lf 7969759126551875895304) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121032793) (lf 7969849215037097885734) (lf 8121032793) (lf 8121032793))) (node (node (lf 12013887651) (lf 1144030862041055260) (lf 12013887651) (lf 12013887651)) (node (lf 5570617411) (lf 131956428636256) (lf 5570617411) (lf 5570617411)) (node (lf 69825498701911) (lf 7453205258689818394636) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244321) (lf 7674755366246876266558) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 7969930296323065118788) (lf 1204357)) (node (lf 125906229469349) (lf 1080990361923141660) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926090784102505085681668) (lf 1008918473160097864) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245099727) (lf 7453367388276404027404) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 112161729937549) (lf 3457381) (lf 112161729937549) (lf 112161729937549)) (node (lf 1400875) (lf 8855491090059883266088) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 8412679184486756958292) (lf 120410282221763) (lf 120410282221763)) (node (lf 108203214782563847118798886) (lf 7969786155846221561878) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12147925139) (lf 1105992) (lf 12147925139) (lf 12147925139)) (node (lf 132503030849705) (lf 9371783759039157452854) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839167571) (lf 9150639026026098540640) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 7453367399271520305184) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302559) (lf 954865381221548060) (lf 1302559) (lf 1302559)) (node (lf 171531867439144) (lf 9372062984415078187066) (lf 171531867439144) (lf 171531867439144)) (node (lf 53332287332425) (lf 7674737322161552801800) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 7453340383171314171946) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 972888577166475338) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 112161460944936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834058006599) (lf 1053959967663112264) (lf 47834058006599) (lf 47834058006599)) (node (lf 53332689952801) (lf 7231817312605183361044) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695889) (lf 3162479) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 963864884029227052) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 114912724082885) (lf 8855464092651374805076) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454243913) (lf 909809595483504662) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14429642899) (lf 963886877550231636) (lf 14429642899) (lf 14429642899)) (node (lf 12550840499) (lf 1008906378532159542) (lf 12550840499) (lf 12550840499)) (node (lf 5973385237) (lf 9372063014101892137072) (lf 5973385237) (lf 5973385237)) (node (lf 2023603) (lf 7010528450110397169700) (lf 2023603) (lf 2023603))) (node (node (lf 12819095707) (lf 16643981340) (lf 12819095707) (lf 12819095707)) (node (lf 1532077) (lf 125358016593996) (lf 1532077) (lf 1532077)) (node (lf 1794139) (lf 5682263784414951669772) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 7969849220534656024624) (lf 3195149) (lf 3195149)))) (node (node (node (lf 73735) (lf 3211591) (lf 73735) (lf 73735)) (node (lf 8486322024707362447494) (lf 1080956277062434856) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1035945575865442438) (lf 1117019159478976584) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7181492323) (lf 7969849205141493235732) (lf 7181492323) (lf 7181492323))) (node (node (lf 3288604689) (lf 3252619) (lf 3288604689) (lf 3288604689)) (node (lf 11611234445) (lf 100067638165556) (lf 11611234445) (lf 11611234445)) (node (lf 7449731147) (lf 8412724221582542372950) (lf 7449731147) (lf 7449731147)) (node (lf 108807456308923179341512744) (lf 7453277323980437848090) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14563942537) (lf 1035920280117379100) (lf 14563942537) (lf 14563942537)) (node (lf 12148056213) (lf 8634058111277509328950) (lf 12148056213) (lf 12148056213)) (node (lf 52232641372183) (lf 7453205256490795139080) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114800375) (lf 7969903257133114802212) (lf 17114800375) (lf 17114800375))) (node (node (lf 2617548835) (lf 1053954470104891420) (lf 2617548835) (lf 2617548835)) (node (lf 140200551833775) (lf 126458199326806) (lf 140200551833775) (lf 140200551833775)) (node (lf 745501) (lf 6272568601973985820684) (lf 745501) (lf 745501)) (node (lf 3211543) (lf 7305793463174249873470) (lf 3211543) (lf 3211543)))) (node (node (node (lf 756683911430455428) (lf 3391829) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2751766537) (lf 9371909852132142661672) (lf 2751766537) (lf 2751766537)) (node (lf 48933166948361) (lf 9150548943038434689100) (lf 48933166948361) (lf 48933166948361)) (node (lf 1603338648727339044) (lf 7453205264187376533526) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 1080962874132201524) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 9371954915616207143002) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929895) (lf 8191327230915257237530) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 102815008776339) (lf 981883680853491740) (lf 102815008776339) (lf 102815008776339)) (node (lf 135802505322663) (lf 125356808634426) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 7969786148149640167432) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712122584) (lf 7969885243834116915238) (lf 16712122584) (lf 16712122584))) (node (node (lf 29140078370853) (lf 1008926169741606940) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624713411) (lf 128658162139236) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451415) (lf 7969732107153134878732) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195173) (lf 909831585716060222) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3309873) (lf 7969903275824812474438) (lf 1335431)) (node (lf 125906229436549) (lf 1144050653250650140) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377247941) (lf 1117004865827602504) (lf 125908377247941) (lf 125908377247941)) (node (lf 140202699612319) (lf 7674755338759085572108) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 385041) (lf 3424615) (lf 385041) (lf 385041)) (node (lf 90068884478223274941366282) (lf 100067101294636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 9150548947436481200212) (lf 129207314800843) (lf 129207314800843)) (node (lf 135805189808295) (lf 7969849206241004863510) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14295408773) (lf 15033491552) (lf 14295408773) (lf 14295408773)) (node (lf 132503030800529) (lf 117659958689846) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430150867) (lf 9372063005305799114848) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662138928) (lf 7674755349754201849888) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 6375612447) (lf 1053944574500093980) (lf 6375612447) (lf 6375612447)) (node (lf 32439015923739) (lf 14630469704) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900403601495457864) (lf 7969903241739952013320) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3293443) (lf 7453367404769078444074) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 114356592115792) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 123156577386536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687948871) (lf 1144034160575987784) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025179297) (lf 6125039689778361270292) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1433759) (lf 3309935) (lf 1433759) (lf 1433759)) (node (lf 1053944579064422562) (lf 7896161321232462676012) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114362968260804) (lf 9150621005030519259220) (lf 114362968260804) (lf 114362968260804)) (node (lf 57731273269289) (lf 6125039693076896153626) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 100615985488019) (lf 1144034161180262490) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388643) (lf 8043735279319965663286) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530437) (lf 7453115184498247565320) (lf 119311307530437) (lf 119311307530437)) (node (lf 135255098540210) (lf 7010555471708161441828) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14966841503) (lf 117653516124188) (lf 14966841503) (lf 14966841503)) (node (lf 69823216705591) (lf 117661971955796) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066955) (lf 6272559594774731063308) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 7453376415266868084784) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122439) (lf 3342663) (lf 1122439) (lf 1122439)) (node (lf 2751782949) (lf 8486421100596199784488) (lf 2751782949) (lf 2751782949)) (node (lf 57729259987013) (lf 1144042956669141064) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369789635) (lf 7453376399873705295892) (lf 15369789635) (lf 15369789635))) (node (node (lf 10805715085) (lf 3449251) (lf 10805715085) (lf 10805715085)) (node (lf 11611185293) (lf 112162266251316) (lf 11611185293) (lf 11611185293)) (node (lf 14027448523) (lf 9150611998930776129622) (lf 14027448523) (lf 14027448523)) (node (lf 1925227) (lf 7969849208440028119066) (lf 1925227) (lf 1925227))) (node (node (lf 118757323341960) (lf 1144006672784883740) (lf 118757323341960) (lf 118757323341960)) (node (lf 4228309031) (lf 8634085132875273601078) (lf 4228309031) (lf 4228309031)) (node (lf 103367511432038939215052822) (lf 7969732104954111623176) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783975) (lf 972867686445547556) (lf 17114783975) (lf 17114783975))) (node (node (lf 6644129827) (lf 963886874261880860) (lf 6644129827) (lf 6644129827)) (node (lf 1144019321196298398) (lf 139652339056726) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 696397) (lf 6125012663782550487052) (lf 696397) (lf 696397)) (node (lf 3326231) (lf 882809987549134910) (lf 3326231) (lf 3326231)))) (node (node (node (lf 614411) (lf 3490135) (lf 614411) (lf 614411)) (node (lf 7046832169) (lf 9150566937645734903848) (lf 7046832169) (lf 7046832169)) (node (lf 57729796874249) (lf 9150566957436944203852) (lf 57729796874249) (lf 57729796874249)) (node (lf 125909316706469) (lf 6493992586751244533782) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 12013707411) (lf 11275395112) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 9150548929844295155764) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 9150639022727563657306) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826572574799) (lf 7453223284083444187168) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 102265185853586) (lf 1116991671687872540) (lf 102265185853586) (lf 102265185853586)) (node (lf 1107989974220161190) (lf 8043735281518988918842) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8191327264458147414166) (lf 7453340364479616499720) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826438225983) (lf 7969903258232626429990) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 55528894275589) (lf 1080983764853276700) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161600707) (lf 128658296356966) (lf 14161600707) (lf 14161600707)) (node (lf 105785658228184424664121374) (lf 747674510937079820) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211559) (lf 936853183480332350) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p41004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c17d80c4a3bb01c48af81caa3ab068c03d91d4a3b70d7c87751d989c618ba8ebc36b2205475607c836b22b5474e152800f02dd474637b8c5ea37f034c26991bea39b132c02b83ed2399473e02b91cd88ce110a8e4d1c9015d472e43684faa3931f0c8ae806ca2fb015c01881d922fa0a923e4c7c9015d471e3bf83caa38b015c09551c38dc2123a83dc63720f547068ae8870a37f0a04236879d80ae1e728dec7bf015d46ae05787bf11ca205c18750f1a1e208e2474d1ab015d233e47488cf0e6146ee02b8261006201a28dcc39d078546de8ae881aa36b0fd422851b381a2099c1739102a36318dc27f51af816602fc3bf870f235b1c4c194510380ae44c44458805046e003c0029102a263015c3d887dd2261448e891823ca3571f14423c8bd108d44160579105039546a61608320a34f03e40d0807d073a0dac0b79193234b449c3f251a3911620428d0c1bb06fd467e0d1807b233d217e426885ea33f0f0c0b7884911161fa28cec1e30441466e3e080aea0f702bc27f907b0f7d46668af81c6a32f02cc1905195a2ba1ee28c9c0f902510a761ce829ca1c7018c871519185fa0f828c7c07d05394636477883991d220e28c5d1270fdd462645e880ea30f0a7c8c2c0832307204444587bca303038416d8320a2ff038416d914a8f431e8443a517d90220054445879ea2f70bec12850e385f6438a8bcd1271019237646f88dc8f8f1f1c05748f590fe223c47a487791d221da854c80921520c2a8bbc24506fd45d6124837ea2e7141c39447858e9a17bc3c25171836e0f928b7c333077e0e8a86ac0df21cd23ae47688eb21a945b61a68200a2d703743d151698166439a8b3c29f221702bc885880aa2cb2394404516383b61a4c11f516191ae20028afc7ef22bb235c3d6515780b6099c8ab515b80b202bc8928130906f23b441b5159901644b41865157805e01a28aac8e70f6d454e875830ca2a34154448514f8cee43f639890fd11214536071914b809602428a4c07d00b6076c89e829f0ffe451e473880aa247448c400511d80b644f23d1c04101211e8605787a30f911e563fe88050f2a1e843d4885d223945163e180ae8f3b02bc3df87c30f2a1e743d48859223b4474036514391ae21628a0c7fd227944fe402888b10b944f60ed8238a2770fb42ab8448a273016489bc02d019243a289ac04520dd44ce02c80d304fa02bc3df87c30f2a1e743d487d9226301a40018128a25f020c18587b7225b239c40c512b89be0312894d125015d448689080aea24f235c3ec51258fb2448e46b87c2a2431f1488fd09d0251207e3d0881ea23b001c221511b80b20d341c88129105a446647287d48f3301643cc511780b200c406890e980d202bc87487a8a22b22f43f350ffa1fe1ff2889c1a10251444647287fca21f239c3f1485591ca2152886c0af0fc6442e47387c0a2131fac0e4510780fa0b9406b81c7015e441687487ea8f3303e405787bf0f821f0c3ca87990f3a1fac3f187d9039205c42f3812a8fb71f6c45e8802a20704a403491018faa43fe47287a88f9b239c3e650fd91da233287dc1d921f30d3401d8200a1ef1e8440250f586060e0a879c8ef116323a445850f1900a02bc3d087c684570c0415d42238446006411550ef83b608da876c30b21d702bc40b90e991ca1efa873c04901214396031830321c7078412848c980c60c0c0f082528f4b1e9446450e18e861e0c82bd0570ee1437e00d802704414376023906e864b039c192482b89d612fa1efc4e90c890f761ef80bf07b91e9e3d3882a8b47168c3bb50db83d607b439f50d9827a0e0a86bc7450d761dc286ac7430f0920964748824a1a703b40e945598ea210ec2ac50d18eba1dda867d097005143360258224a1971d3c3c248d191a21cc2864c50b0e51431e3ab878aa18b1d643ba50c381d60c8243cc8ed10f1430601180250cd942fe18082b6a17b0bfc15c50bb883e12fa85cc49b097d42de3c0871d11d623b446150b5802e009421450b383c60b4c15b50b18aee15bc086507987fa41e2857c4e507fa12aa856d0ad1b4e11946cc50ada14636a42348d96a1570c343fe90a991ca205a853c4e9037a15dc31350a591ca2102851c47b08c6366a850c06508a61d94228509f90b6427645e87daa13706cc84587610c55426605e8028a12f07940f3873e8aff1d942bf806509ca114a84ac06509ca1142849c4e7095542463ab875b0c49423e0808530a11b1ccc39c8580a11706cc3134355804a0fe41fd812506aa1cfa844c0b10172074a843cab1076e2df2842c7570eed420e32084e30a25420605f81d2a0ff1d643bb507d80be039c1458076a0f72394436507989ca128a2c2c5850e6a15fa83bc2170d1141d62c0857f0eca41ca833c3f720cd41ce270862980ca0fd422946258c520304312507189c2144a837c05f01d201da836c1b30c8241ae271862aa0d3017c2708452a0cf12dc832c4df0945418e2708450a0c3087c1078028a0bf07a415b505d91b6224e4748892a0b71cf439a82490705416639e8735036a06dc1c0505791b2415647688eaa0a716cc3bb50518216060264ecc9d195e163c66d4c9d8b26166464e504f8a461494014504d83d20bfc12c504ba096164c2ca8ba0a0972e742ce8bd29667412c599859d1695412e2c98595166d41265ee8bf10b222eaa241c43b0905) (ReplayFast.packedGroup 6 0x514174807d21de38ec7668d531bca076c162829f247f203446b87ad247943be03e814505d2068c1ce90ef03b60a9440688d7248148de6a3818f1a7d43be03e8dfb1c960b1407b818f05421f9c0b74363a3a60d8c40aced71eca0f1e7c8807b073a0bcc0ed83c68ffb01ec07b818902dd0d8e8e987d500c20d8c7698f631ada068c02d80d304ce1ff478488151c9e012407d81491f4e0d7c5158b29051a43bc04880e31f4a477631d847d23b943be10386f3108319a4014481581a620160c4919922ad1ff67b1826701a6016c17480df028a393c1af91570f521eb447288d70ffa206c11b830b03ae0b048a58f388be3232c40a436385d2474c3ea923706c6016c2f88d531d8a034c133819d248a38ec0a48eed06be43bc40287fd111623943d887f3105a01c40e587e18b3a0e5a2f8c1db00fa0ba41ce83c7854a203446b923e86c70ba46b38ecd1e06034c0d1839d2486392c0a48f7f06c602cc0de8f810c6a072c3f888bd101e48a21b1c27d05d2034c0d1839d00ae01f41b182a5001e001403487a90f5a239446b87bf0fc221043f780af02ea0f1c0e584c90b6e1dec2fc86310c563e021b1c27d01a6015c03e82e9101a202c46b88e70f5a1f0440c88430be201c4057830f07860f1c240847d06c61bfc85b5245833a099c06981db00b601f417491570f521eb447288d70f7e20243f7881b015e0a7c0e5830f05820b0c2798ec9229a3baa2f8c0570f821fb442180af078e17c40e552438312461291bc07d05d2474c3ea923703b6051492088d7101a0a941ce8d531c7648f487f90eea4830ba491fc80121df016c1af921521dd48f60699156a46f037c17491d30faa359c766805701a60e740a28e4b04fa00bc03487a911ca2024914521b81be0b7c04851d3a3a63b5c7b28f9105e646e603d81db073a0a9440588e71086068c1af91b8a3a71f548e9921b02963c2406b8ed30346016c174835f04ca051c7278b190312071c3f787f111ae22f4400881d1f5608f435b830ea4370ba403e81db029648dc90d8de51d8a0b1414f880b11ce2064132922e90230334162818b102148e691c818b0312372291ccdef031e3912408c07d073a0a94408888b0f7a488c0018082a45f0ba4917523783b6016c174835f247148ce40088d72469486e0ed807d00b60ba41ce82a5101a235c400835f2435476e40688d71002016c17491daa45f035c185522380fa068c1ce922302dd474e1748f631d9a01f40d1839d02963c0c06b91411bf60b140c582a11022222c3de87e92481450606e9233228146160e387e380fa1fc43f688bd11ce203c3f191d2a2830ba41ce80d7034601f4150880b11ce1fb40a381c70312392a896d12d1015447e8c282a08fab45043ea8f6d1f6a3e5c74e8edd01f20684173805b06ca0994877911f100547ce16090d48fab1f5476b8f651f223a5403d839d05e6076c152880d11ae1f648c947d5a3e648fc9178ed31d22380406687d51e12062c0d191932316071a3eac36b23261f54472882d247948be174807d03b648dc9178e70a483020c001816ea46f076c03e805b05d20dac920836b03b601f402d82e9073a48dc15252419bca0b1414f9237a46e203291fc2e91ec63b347448dfb00fa068c1ce80f9058a0a84408888b0fd205bc0c5818f1e0648c60a88e4aa3e7483c9188ed31d220dac02080dd05d2017c8c987d511ca205c416923d1e12035c3d182c123e60c2a91ec265072e055c7d3876f1f5548ee18786b51f5548c69188e7106d6076c02d82e9247348d491bc8d71002486a91ac07d01ba203414f923385821e8a918c1db00fa0ba4917c39d054a203446b880100b60ba4908921b84ca43ba8c9c1a300b60dac8c9520f9d9a3a2402c81a31ec60e7406e82e92452203446b87d92422464a8a0d20f24363b7222cc05b236a11643d4868b11ca4502916c027004a08a485d8124a36b01a401991b51fb148ae00e802508a5483e9078f651ec6359c7668e89242223a2914c07d054a0a840ec82c122963cc2474c1a300ae0ba48c987d911ae21148dc45f58bee17d447483caa41f484490752258c86144a907c2f3244a354c76b8e7101a6099c907522585e601ec0d19225073a076c152880b11ce210c8dc5225a44a3e42913c06508b1489617981a31d2235b490ec2672439488e3f382a4a44318ac31691898a4e17323f3d1890fcd487e07685109093222c424521d81a6440a90ac2652429486e7b68fb51afe3a7417380d304ce48660d0921786ca440a90ac26b1ae9484e90885cb164148461af83611d11483e0d3910290d72134435520d91ca1f82905c0f502514826012842ea40f06e48fc511b81ea446a03bc05f00ed481607e8028a0fb011483e5203835e0312900c135021947fe0f08224a217442c15251e380b6478a3e2c7c5015d469e02d91a6a3fb03bc8fdc4e1018947e607791f789c603128f9c25b00ed1f4645e87d08f87015c05780570f7e1f0c47288d70f521f6403491f3025147d638c84faa3e7096c1ad8250a3e321543d451efa316072a8f6c3ed2385448e89180aea3d70bb487751e981de47928f3c85710cb239c43251e585f203128f1c35f047d478602b80af0f7e23943d4806d000a43c218ec31d018944963bf8602953702bc892812a90b302bc3df87c311ca235c3d4885900d6001c2204a9795262a5c3808a9aa3bf)) (q (ReplayFast.packedGroup 6 0xd8c1ad87e11da63e5c6b681a304ce034c3838f09119620047488e4f009205247d3912f1f4a038c8ab800500d21ec48b18090a2af0b9c11b9111102e455c0485163903e455e160922e8e0f034c1338f97034601ec173805b06b60df40a28e4f247a1ea488890a5111e08f41e487071f59450679c913d8096486a3f0c2a105ce0e1402d836306b601f489e87e11afe3b74787826701a6232c0cc880120c63a7472a90f700c21ec43e384c9027a052403891b51fe211ac7f147e183b60b9c1ad87e104ce354c1ce9071054a451c42147e183b60b9c1ad90630ffe200c87b91470fe220cc3d882a5073a354c76280d3248a232c0ce8e3b1ce2052403881cb0fc23bb289ec1db05ce0d6c89e8d7f04ce418c3ff90f7228e1ec414f82c121aa48f472a513d86b648540ed82e720c61ffc87b91470f620a9414f839d0582354c86a923d1c750e16150836306b60e147da8ed71f220bbc1ce81a303b61f568a082a4870b0e14150836306b61f5489e8f0904ca035c769819905ce051c7278189038e1fbc3f991611062207c11e923b072d44f6132913ca29303dc851513d83b60b9c9199062a273451c14f9125858245aa1c2c36302960df61be8737070923a63b7839685430d8c1ad8ecd1eda3d8c7b2839d05de23a46fd82c50542203c423907091d33b347b681a31ec60bbc1ce8f6506c60d6c89e8d6701a623a4744806122923c0c1e19139108a210c7258831228e012407d82a5054207540ec82c100523cc4914809901c644941a4827d0721452676688e91d12034c0d182ef073a0514725827d005e0f0c034915d108945064078847078544f67668f6d1ec63d94907914102963c0a3e1c0630f8544ee26e91aea273066492145f5835617d23ccc1a50f3144be02b91dc900b0b944025125803648b2891c079225d43c602d90f0a23f016c891435580a20d5288bc07d22f9444e03f91be8f2b01743ca50ef8336445a854c079227115fe2bf8580a1470bbc911429d80fa0a7284ac4cf2361420e174830ea09301fc8e148ed80fe47b2473c4dd2249239617991d491bf01748b148d789aa44ea46ad04b2091234e0cd920a91a301948fe48cd83364712465c19b2365230626691ce917f0bb48a448bd88fa428a036c05700d901a602b806880df015c037406b80ae01aa038c05700e105be03d816e846f016c11b408780f2021a044c07901110a8e03e82a2853f01f414f417180f605c20bac07b02e9111602e844488870174221408380f2020a245c07f0915110602e844088930174224444780ba111a0b9c07b02e508ee02d823a847f016c11f423980b608e211ec05b047904c602c813082570164095412d80b204b2097c059025d04a602c8128891301fc244448d80fe1232042c07901090a9603e82a4891f01fc24742a180fa0a8245bc8df11a1227e46f889e90c3237c430489591be22523cdc8d70f3522a646b88a89063235c41847f991ae1fe23e7c8d70f9d223e47291bc8f2723943c9486391ca22da427c8e510c520fe427883e9053213c414487f911e21fa1f9c8cb07e522d646588b49143232c45048979196225a3cfc8ed0f3d22be47688ae913723b444d484d909a2302456c84d11592236426888c90eb213443a488b911622fa455c88b115520d644588348ff7222c3fd4887917a221a440c8bd110120ce45e88328fe322f43f8479791ce1e5a429c8e710a51fde47387f68e632354398485191a61cc23cfc8cd0e610fce42883f2802b1e7c00a479b8f3600523cbc79700291e4e3c980148f7f034402b87bea0e30e740d182ef0785418e02d91eaa09b03e402c91128ffb06643fe481580c645ea2d1c75b0b4520460329062901703a483847d981da420a128c06304a10966031825884ab018c12a425380c6094a12bc06304ad114e0328452828701840a1445580ca115222bc06508ad114603284508f830ff484a47ad80c64132057c0f9034202bc7b247a38f5a3e0a057c04101ba0b9403e87a3012602bc14f81d90f6f0b7c79840af82ae3dfc02f8059101a202c46b88e70fb21f0440c812b015e0c342a685530aaa13243898f811eea420c22883f5097d1eb638b8f8486c71f541b18f6d1f6a3b747cb82e700f6076c3d68f0f01ae1edc70782c504ca20123dbcfb50f5a3c3c06b8edd03323e5c0ed807b05ce016c3db8d7f04ce200472a804902923fc440282c123ba3fbc404c0e301212016854829e9003035c0cc88048f6f3ed43d68f0f01ae3b740cc8f9703b60b9c02d814f028e39541328189038e48d43f888d7117a200440e913d061e3fc47fa87790d6e1dbc5d547ad9f2e076c76e807b1f6a0b9c0a28e550f5a383c06682c5006a063c8c347ad9dba051472a8f9703b601ec7da82e701be052c6bf80d322ae1ea44728809053e0b04161914b1e8d14de29b811289df174c08943638faa474c1b1881505d213bc3d68ecd1aa637947698ec504ce01e416281db053e44b491747ad83461eb402d87b71ada380478480d304ce00b40c587bfa33201a23dbc07b05d20e740ed82a50f6e099c8ed47b785d2355c4088d3e8f5b01ec1748f631ace3c0c6fd839d01a6062c01682c5223d13be8778ed31c020514727818f1ec635b413380d300b6068c03d802f05d2455c3d487ab0f5a239447388d70f7e1edc40d80af010a0c3c25684c90e2613bc90f8fa4a1df) (q (ReplayFast.packedGroup 6 0x494e3d491fd83b6494a29bc59f002a034c05781db05ca14dc0a2923322f70b14016917a90f7120423f8e210c86387a29bc59f002a034c05781db00b60b9403e91db10f60b146e4923301ee00bc91e814d0f521eac8ae8e21222245943c987cd223a0a9429b868b07ce132421e84531c3114de8a281670a6d22062bb922690f7076c17288bf053e1a2c406915d1101167e2cf801501a602bc0ed82e5054221ec8ed8e77037647f405a80e31e3e0524790847d00e21ea4929d11122ca494611b87a3054947f68ed8e7701f645f477f804b02923c848fe924f858202428fec1bb01a6076c02d82e500fa22fc14f9159101a468c8fe915d22c21f1c0388237034a11ac1ad8f231e3215dc0a1524d8d16489a3f3c16f0fce0a9243dc59f002a45f477f804b01a6019c05781db00b60b9403e8e4501ee48f401787a90f561ec48ae911122ca1e4c3e6881f046e447414f82a50cb21d4c160839f249a044c28d91db119e0c3c43d81630b1239dc8fe9145034a3c8c2ad85690de22f62926c1670122223c0718f1f09a23c9a2cfc015015e167c150524ba12e08a291fd15d00d9167e89e859e910348f4440814d1c612206069923d00e2491c731847d08d639848398e5e8b3f45f40d881db05ca476c740814d028a3d5c91f8e47058203dc91e802f0f521eac3d791110f9a220411b835b2492005c02681431e9e153429c8477022a0e2c2cf524981be0242923c0d3247a01a40198e5aa47f034c0ed82e510460a7c91f8e46a48b1c1c40641dd887e0f7200ac0af002a03340ee8def1a7e490e0a59232a45b0fa422151eb828a37220eec015014202bc17281dd23d622fc88e8309100e21343858f26a3d73c943478f2683bb02bc0ee913d23d5486e3868da4a3d747ac9058d46a3d70f1c6ae41dd82a2077221fc7610f11005605781db05ca47ac00a8def1aae0b1414f91a30f7a486c6f79239241e391200ac1db00b60b9403e922d1a7e0b1445f829f0d1620348d191270f7a49040a28d4b034203e409587c70a9a10fc2648d95244e0f9c1fa801500723632920cd3f246e483c6a3522d82a248b291dc80310660e42916c14b24660b149165233a3b6376a916c1db05ca0a7c8d187bd23b638c46ed9223806a063c041520f806a020a8f5c0af23d6483c6ab921b828e47b2907c151241705148ed8d4aa3d702bc0ed91eb1aae0374020920b22b20b0404a91db1cee053c7908e451e4a1de43b7920f097a3c5c2a5853908ea30b2907cf251e3e1cac23d8c60a2b30b948ac829ea4173c9438b8f26a3fb1bf479351eda3b639da8f5c1dd1a8e0f1c89e8d5c83bb44940ee51dd9c62476e1b291d5a0c61f6c82641dd83ba02ba8d8c14b1c6107760ed82e5053e20348b0823722d6052c1b28e31078e0b7c74040af815e3c0c0ee91d523611cc643f8730a3ab096c1388f31008a035c0cc82e523a637ec0c581c70fda45548a382c50106001414f51d381ba01da8e1c0f903321ee43da9127241a04a40b787a386b60e6c1ed41dd815e3c0c06b81dd1ace1e8c02b80d703320b9403e81911e62012c8e182c10122038c7be912300e2473e3d487af0f62223c3f8881f039613cc18751c5a2ba01c28e1c2e500fa0c2c402881b000a3ed28dfc199031200bc3df51bd81c646d625e8094a24711fc7c1482383b200c48bd41dd815e3c0c06b81dd0f4737ec0c582c505ca01f4891800510091e7e266888e86d300dc0ec81df8106460c14f41dd9e061e8c0878155028e3dfc744912501f2035c0c8819905ca01f41858805103620740ee81df224e20c43f881290256072c1b4854f0b261e7c1cc8823069d1e8e78180d703320b947258189038e1fcc40f87a3061d064603e82c303b22012057c0af1bf60b14066819123620544725818f01ee00d404187b90f9e449c0a58e89209a0e2408841919bf6033416282e50322392c0c78035224506466fd80cd058a05446b3802d00d21eac8aa8190a153068485484d11f0946ce8808068a36309f46b351af87f60fe439f519986b606c402f814b1d1201640d0904d213a1f1426480c507ae3e1426e84d11f023df43209220a30f01a4880904c815f02bc6b3827d015e359c8be913d1e6145f606982e500620b0c0ec917b853e20347dad15d00d11f863b087b78c1e1e22057c0af04fe3e0a1e3c2e505860e1601d8362815f0544725804101be0b948b580930582052c74480af01b63df425e8f73007a1edc1b1c1d9069a0a7c10087f910190a861b182a1070a0f1c7da8ed71f223824177839d0346076c152880f234644543de917b1e16062c06581732146000c3f0517b9f6a076c4658e5105de0e741ad82a5101a458411b81512429232e0c79148878f0e14150836306b6232c1e38ed31f2e380478481a303160df4132917b1ada00b43df517b84ca38047848ed3031603340d1814f038e3e9c3f7883111d23eaa465c2a104ca0d8c15083c71da60e14700837d019a052c6b6802d1196458e87b87b100d1455e076850e91973e5c700837d1ada0b9c1ad8237001e232c0c781451c9d06460c88082919700b406681a300d21ea43d5920d22aa05c43f0c5d501090f1e15082e7070a0d8c1ad81db078e379416287e1053d0f1e0ed82e7078e1f86406916104ca08da383d16120c50f1e152829f073a0b14707438585420e143838fb5078e3b5a383c3850542) (ReplayFast.packedGroup 6 0x1a2c0e6d111223900f600a8f65007a09b47e4403d802a07347858f651f223b5c8ed8e95007a031c06580d91c123f0c0a78fc500823e447e4876f24be22fc1608095097a1bc47dd84750ef231721b8c68b08a500f67b28ed723b63a54785819900f6051c72880f7028e39440ed82ed1f920dc401e83671f7d0dc692f90f0807b076c176805b24c23f0c7e584dd1f8e03742bb868b102244741f383f50ffe1e5c01e8fba86cf136c7e541cd802a3d9407281cd04b6097c7a0835d808a01da0e6c0151f223d9476b91db02963a520e1c2c706c5064601d834d022102be8d7842c802b02bc00a82651da60a840c88f090332070c6b681cd1c0200b40c587be839b0b9c13280d70332486474888011c9e0d747d28e6303990d7689781491f4d073606b81cc859b12f429b41cd81c6024404982c1097a0c2c7cf881b00663ed20e1cf091da607347698f0901ae0b9c13281c324b63a440cc818b038e1fbc3e787ed22aa062c0a38e4f01ee00d4119c0850bbe044a0e6c2e704ca070c92d8e910332035c11981471c9e06240e387ef22c20732119c2e704ca070c92d8e910332035c03d83bd06ba051c72780f70312071c3f787ed0fe64584887881f0ffa0c2c1d0883d0be23eb4166803b06cd070e0cc80d70fba446440f87eb0616071c160818b22d638020c8c0af002a099476982e70386034c0c88d6c838702bc00a82651da601ec17381c31ada486474883711c0200b403487a90f56215488891550f9a0de405581a51f5205340a28fa71c9e03dc0c781110226020c1a4834d0a720b0479c8f9f00a608cc11b81d505260882119cd6d04ca0b9c4028fa108d608cc80ac2390026110a119c2331f592016274903089df0fd4228437984ca35b401680690f561f343d4920d05ce486474881451c9e03dc0c784ee86e3005405782e71da609940e18d6d24323a4415081b1100a06947d48fad028a393c017923d0f521eac8889015047a1a2c3498fa109d215dc913802508020ffc0a1837906e21cfa80aced301ee099403d82e706ce4502119c05b0d1608cc34987971f420f9c440c4e911013996173868f0e2e1c2a1b3c35d06ce1fdc3e6805b03ae0d3410182390f2e0454329840d0d26146c1f9885081bb13a406e4e6380f6016c0158049009601340348e4f1e723e7c3d580f703ae0d343e687f70f2e04542068202900b037c173826524323a440d8807b00b60514727923d0f52223c92e8fa51f5a13747d487b98c82074a277c4ef02e11c1e04181110f9e1ee237ec365209a13ce3ed823c838702bc00a82651da60b9c0c8c191038606840c641c382a2393c07b81c3039b08f47d6868f1f55070e401909d025206320c8c365031b052c7484015815e076c00a82c5019a01f41328804802b02bc00a82651bca076c03e82a1031a035c0c888051d920b0402584f30156066c73886fd1aa61c1c04880e31dd607340e18099095a0524776847d00e2470427c41cd82923bb431d847d039a457c038470784ca076c06b807d100a0b040c88ec905ce38ec91e87b1103e0c3c8a580e31dd61c6477946fd80fa1bf2279c0d704ca0644764804b03b601f440282c124b2354c2798e3b21ce038c775926b1de113ce06b82e700b648f43d487af0f62223c3f8881f0122072c18780e309e63baa37ed12510090f1e40683650e0d063600a8de51d8a02bc13283c71aa645f40c643c782a238ec13283c7031b44f476440dd8aee115a00ac0af002a03740cc818d04ca035c173805b220e071c3f787f322c2207c88e830f0dfa389a06ec015015e0a8406e928104ce066406b81db00fa0b9c73191cf100a0b0487380b5016602dc071902f24d649a4732925700d201c401984671d6a052480a9035203e40c61fa9278a05f3abc8188149205d40c613380d7206601c42409030a067035c03e82e700b61ea43d89111111e207c88e830f0dfa40ca923c47d0c7601c48af81c8a39f099c8ed4e6585ce494a731c26722fa066406b81db00fa0b9c02d8801100a391c160804b0122038c730912f1cc6495c73291cf248d495e06b863724ad4a0606b82650322357402581db00fa2014160819923b6352c94081890122351c0718d9d0292367c31d9257a4ae072a91dd23b20c54a0613280d705ce016c88381c70fde1fcc8b0881f223a0c3c37e8da4a4ff40e426e9034a4b345ac160826524b149f6893925b86ca413206ec0dd015e099492d4369858e0da20efc02d0192077a93dc331074102be76680af1ec549e62bb8450a4ef038c17681db00b600ac0198fbb097a0254160829f117e20348a3868b22ba466c839807108723efa938c02f033201ec938527581be11e4240846d1f763f147df84bd0c8649ce270850ea4e30354176805b00d21ea4930888ea4d311f49345247818e02dc038924708ce397c937c3f50aca1142936c027085549ae06380b3016a0b9423f9269a4a601c2933c47d00e1499684b8224a31718d42a981c9231604aa855c2e70d1e1c5c8558238a4c7155c098526189a23f2a92fc68f1f95472e44791caa4bb13447d6525b802a02bc0ed8041249e496a92cc0d703b6496292dc0d724b301f440251a58bda17a409591a502e1495e05980b505ca47f43f5517b86b60f6a00ac0af04ca00522cfc3f5244d14de1608094802b02bc0ed82e5002a034c2cf853722f637ba92ac1452465)))) (q (q (ReplayFast.packedGroup 6 0x74c31880c9215211fc74484ff00c21324062484381d601a43fcc25b10851df6064802d00ae01ec0c5818f1e06392c07581b103a6054c0a28f7f1d12068407c877d0f52457488c812b0aa63e043208f851efa134417891448efb01a41418f828a6f00f46b384091bf603240168f631d9a00547b682ef073a068c3be87ed0ff21f8c3da87a904b6020c042806b058212b48918f7d0a6e03bc78181c90c620c84061850e8a6f00540758ecd1ec610246fd803d1ace00b47b6877d05de03241b48f310ff2096c3f687b5010a1ea40358083058238247258537064138263f687cb01ee232c088811303aa0d24207822100a63dca3bececd1ec600f46b384091bf6032401680150316063c7818e4b01d61df4034806b04b609dc798853710870b64190453781d63db40d1839d05de015c05f8f850a6e074c0a981451efe484423e83cb1efa1dfc3208f808a6f3db40d1839d05de01ec4218847221e451c29b87c48ffb16dc0ba477d83163c0c7b681a3073a0bbc064805700f61ea49069165111e14de152800f02ea16dc2648f8509a213747be8f810c8241b484d878a881300f46b38409002a45fc13b8f3088130054070803d1ace3b347b184091e06034429b87f91eda0bf43fe80310ef91ff6068819900ae01ec03487a90f5e457488c920d0fe207243fe8e8901f22334826816f02e2179c1ad839b1f0220160df83da8ffb01840dd80c5099235d48a247f98fda1ea40348003000a428a3f6c39d05de48348b287ed001e0a9229bc0e10312392c024840d85ba0242204c01501c200f46b38f631d9a10247b682fd036244f47988537013e03547be88d11eea00c40ec805703a6190c7bf846b00de1ea420691651c9647cc14f47ed873a068c0b74537836200c40ec805700d2103472581450a6e3a22206c7ab0fee1f343d4807b01ee0d343c9820104060454160840d0fd914de03491870f520d6c8b283db073635d415244099ace45fc798803101c20bbc1ce9229101a45740378537245220343fc803103b203dc1a68363222e080c16084090fdb02440268f72807b005401e8e5104f23e0a151c2ef073a3a5201ececd1ec62014781803d1bf6005472880cb0316066401b82c701060a863dd87f1038d00f600a8ecd1ec62014781803d1eda066402f83791e620764150809f014203647be87e51f020a8c3f6814702aa3a247bf80f90aa604ac89c87d68fdb0de479881d90082039c7668e4b01ee00ec1a6819106c61f4c16087fb012a080c25e8f730ce63e0a151c18922d6392c160814702aa3a241518f7e8fcb0bf40df91f885430de47988d7505410de617e8e0885431f9417e819901ce017c0ec87ed1c96051c0aa8e891efe03e41bc918b09920a823f6c19901ee06443e587cd241a1fb40b885d103911f9617e819901ce017c03d818922d645fc72582c11e62051c0aa81d91d123dfc07c8d750fc90a8e07c81990aa618d409587d70fbe451c44682a302d217ea3f2c059053e20348a39127233604ac264855305430a840624379833201ec02c80f90f321f143f38f81213a0e6c0df917b209900f6177839d007a37ec0c580cb1d2900f61ce82ef01ce3c2c01e8e4b028e3a2490880f9233d00f6020839d01ee1ff41bc90a30fca3cc40ea80050f9e0a2c01e4f0b873a0bbc0c492291c963b5e4078147108e48448384e95833246124a2c3e90881201600a8f631d9a20144a28dfb02a2392c74a809f1ca2070e01a81c29d2b063c6ba83691ca341f4798494585fa039c0a88e4b128a027c1b38f311c130a2c8c04945928a35d61788f84928b3b340a58e890342016402f81b1018a132403d91990f8e0f6c8d1839b245120167b18ecd002a3db44028dfb1aea3cc414581510296392c1be9211031e25126bac1d9119648c2402cf6d1ec600540a88e4b06f21df68bf8f308a6f392c1f7c2dd21a90de61778367807644941b142a1837e3e0201ec11105b60d241104015802a3b5c03d8f911eca0bb402d82a1007a35d490a91db1d2a06ec1f78f0b033203441b38e09005a062c03487a90f561ebc44791550fe247f42648085039202d4256863109da143c7e1436781a2066403d82ed00b60de47df8367111e1ea4034807124ee119c7e1437981a2066403d82ed00b614dc7e1927700d23f2c3d48379111d14de0688199037601ec176805b24e2498472887c7111e03ec87b87a920c601c41ad847d028615b47e243f181f6050a1f7cf9123b63a540ed807b05da016c29b80a101aa03247e18e091f9620147df8693117e447416087ff100e43dc86a9147109a1ec472882a50e161c4407b802f073e1c4c3cb806f0fb20fc41f792751f8e1c843be87a510a120167e58f9103b601ec176805b100a1a2c45f911d05821ffc40390d5228e213472882a50e2203dc017839b0ef61e5c1f38811027a0f72402c4e120e6114c22b8fbb08020ffc2b686f51f8a11dc0a28e510a8e200629c8c2a8a6f076c03d82ed00b614dc704802d00d21ea43d5916522aa1f3414f82c7028a3d0472880f7031e1e4c089808507ce14cc256840b1f7617c602984288a6f076c176805b0a6e1a2c2f88fc701ba3f2c3498fbe8be301ec0d285f109ba3f2a2f8d19b111e451c3d4829f00d20b0401790d51ca114de17688bf223a0b0487b90d50f623944017806886f30bb405584dd24ee3f1c03480dd0f52) (q (ReplayFast.packedGroup 6 0xbf417681db00fa016c06284c91ec53df632e86809eeb41f47b9d1db1d01392e040818b247239dc0218e4a9ca3052c17e82ed03b6394412d815106420b0414f880d2346449c3de92231e07496c7184e5183620bf417691fd0f6a17d41b482331d020a2c0a883211c620b0490745f5831e05448ee41cd839a17d47818e51039a3c0c6f78f6d83323c2a7b2c05f1d653cc60a392389e0706ec02f82fd05da076c03e805b018a1324798825b1e0606647b1c7c723463d068d4829e9e63017c0dd82fd018a13241768f0b0332069479187e509d23c9c78f8f190d264474403884d0e161c547924f0b80be06ec759c2fd0fd917d62fa92331ca3097c83e8df48beb1f8c72885f51d660de47444eb39e06017c17e82ed00fa3acc0df8f0b0f3203e48d281c924fa1fba785c25f06f23d62781c3791d9b097c77f4eb385da01f402d80c5099249f48a245f585da076c2fa917f05820a7c406912724b63a2612f8e809ca31f8c02f82fd05da076c03e805b23b61fb472891450f8e45848d1888b20c60a9414f835b07360b041ee83270ef61c4c3868eb69ca306fc75984dd1d6d1fb606284c909d91f8e0cc81a11ced07360a581cc89db0bb40ed807d00b645143e39161234649421c2d1fd0f9508ce0d882fd05da076c0d080f90fce0e6c1ed835b23aa08cc82641cd83620bf41768151039a376c718917f22d63a04160825f0709073617681db00b606840e6923324b608ce12d87d70642451c160829e839b017c03e916b018a0b04264916682e700f417681db00fa016c00a817301ce038407580ef1aa635fc6ab8d3f0efa36741ce818b0fc61f9c15287ed0392000c8a387b5233613b40424173807a00540b98edd1aa60734762819d1d1237941198e711d9a0d7c0e38e510fdd3b360c981471c7508ce7448de5039a3b1402d836b1d9a38ec01a819311a603d411987d69d9b0dac0e68ec5033a0554776840920c6200c84e87f1106604bc0e58593072d3a5617681db058e0a7c40691611c4e418a744c2ed03b60d7c91a8e51a2c2418c204c26d1de107360e68de5081235d60a58e7088130dac0d384090bd3054471d440985da076c03e805b006a03d409487d70fba42743cb90f70f8a0f9c11f84c9087a1a2c2298ee6839b0bb40ed917f22d63b24160825f053e0d7c9224173807a0bb40ed801502e607343be85e91aea35fc6ab839d21461fb43f180030f6a10226bac2ed06d235d483e8f469aeb076c46591a71d1117a604082ed03b6062c91c8d571e1e0e74152880d224e464c0a38e76839b076c29b81cd1afe232c8d38e50839b0bb41b481cd1e8e01140a58ecc839b076c46591a7039914de04082ed03b6063c1518d7f246e0e74152880d224e464c0a28d4a85470a8c0a88e5485470bb40ed839d054a20348939193039b052c0a88e3082e700f417681db00fa016c29b8d750efa07346bf8d57073a469c3f182a51a96072440791470c6244548cd81730b6e17a46d090a71b2a136c6d241cd839a383c1518dee839b00f400a8f03028e3a547fb8e951caa03dc020807705da096c14581cc9e073a540208ecd9c963a7274ac1db2146469c07b8e899d12051c1518e449d130a8c73b4d758a6e00f40ed8d751afe428c8d380f71ca3352c0a28d46839b3d1c7fa81910d1e07343e54e4ba3b6389e12d80769c13449c0a58d669087076c85191a701ee46c229bc03d05da076c03e805b0a6e38243be88431afe0e74152880d228e449c8cd91930992352c03080c5037a368426e8da490870bb40ed884305da076c8b582c1053e20348938e271e1e062472a81471acd389e8b582c1008201dc0ed82ed053e20348b0825b1c470d7c8314e098a6e00f417681db00fa016c6ba8d7f073a068c152880d228e449c8cd91930992352c6fdc061240535d601e82ed03b600546ba8e0f073a0a9440691272326052c6ed4d7585da076c8bf916b05820a7c406912722c2052c6b3919324223a0412f90629acf496c74e4537807a005429b8d671a7e0b742fa4d6785da076c6b388439c1e48e41ce82a5101a449c8c981471bb51df60d181991e1d17d68b580911aae01240c48d468a6f02fc17681db00fa016c0e985370c8217d46bf8da51b420e740d184dd221517d600a80bf03a61904176807d00b6052c1be8d671c1e389c7118ddb073a484490984dd0bea239229bc01500fa14dc4218d671afe1df46d24d67a2d6010418980768a6f005470f82dd0a6d1f561ce81a306be1f52421c07d1c1e389c3bec39d0346134488545379b3a45ac70f403d9ec635d401e4409810a077e2ed81c8807b00547668f63007a359c2048dfb0a6e210c78181990efa0324016805700f6077c0778f7d224601ac3d487ab0f5e223c8aa87f1010a13b40e441df9ec60054766803d1ace10246fd85370efa03244218f03033200b402b807b03be1ea43d587af111e45543f884c9010a0724256863109da143c7be41df83321df417e80c9005a015c03d806904b63e1419082c103be020c00787b50f76483444787f102e2137426d81c90b6e3e047ba8631037e429c8e18e8890873d8c6ba80151ec600f42048dfb0a6e3b344218d66846745543e68232908703ac0d881d30efa0bf4064802d06d23cc442187ab0f66455443a808305820c84193825b0e263e0c7048f7d0c863dfc3bc84810ede2722704cf830362) (ReplayFast.packedGroup 6 0xb403487a90f561ebc88c91550fe2496c0428e91028a3c240cc81de88b310f4727826b1da61034700802d031601a478487a92232051432c440d84d63b4c0708e63081910f61358ed301ee00bc03487ab22aa1f3421e811308b238042ef808488b33b4c135802f00d21eac3e6843d02e60f1a21ec26b005e01a43d587f7031e38040708e6322fe024479c82c103ae45b21e3d17f1e7105ae0b3803d002a35b41e38d6d1da610f4700816b08b2252232cd25b1d2111660c7818b1c9e0544784416b85163ce47d584591d2205ac01b81d700f6016c07b834d031e05cc3e587d30fa21e4c3fd87bb07ce080c042866f0ce612b47cf8047085511661458f3903ae0d9492d87dd21ee08dc17a8fac887b35b41f9c2dd22d50f1e12f82dba0fa3ce20b9c0f7032105ae0a38e4e82cf00f400a817302ce05ac16d8de504d600b417e82ed00d21ea4888906306ca1df473842db84d605ac16d83f3032e0bf417691fc85b7038417e83c70f5246ec03480711d9200ac01982db012a3b8c25e8eeb08fe3bc21e3c2ed00fa016c888888f20c613241b2851b1ce105ae13583c7034a066417681db00fa016c21e84590fc637bc791802d00d21ea48889165223a0a94345816b0f260f9c793869311023c622f6c4e9244d116622c843d878e06840d2819705fa0bb42f6865923fa1ea4038843d00c21fe43f287ed0f311fe689e8f588fdb038417e847f08ce3ad428d913d1eb213a47a84799a27a3d5232cc0e1034a066405582fd05da1f8c79180610a361f942748f271e3e3c6434984670f2a44722f6c19705fa0bb492991ba878f09ac1e382ed05fa17b43d486590efb06ec8fe465985da17b43d49111223a476c75a868f1d6d17b60348071006600b470b92331c4a11b4240847f1c32388470f83f50ada204222cc2fd05da06c48fe87a900d200b401791eb24650f1e1e3826b05fa0384176805b00fa11643d4888f0992146c0ed9165053e0b04152839b22224464831835b0bda19648df8f028cb30bf48b483da8bdb486473b451b80c206ec062445984d646ec8bf80e105fa392c7b943c785fa0bb40d884590f5247f413083c688b306c407082fd23760f1c27684c9018a018421ed13d1ee50f1e12d826f23023d6a0b3c17302ce005401e83c71dba09ac6f2802d00d21ea48888e2287e71ea48dd917f1d910f1e76e826b01c20bb40ed835f20c61ffc87b91470f620a7c03482c1005602421cfc7610c1e1e320b3c173007a00540b380e101d603bc3be839f1c1e3c3c7f7818b04d6476c8df92471d3a39540a48ff0873f1df417681db073a0a94135843c82cf05cc01e826b02cd0da63d9887509fd07366ed88cb1c61059e0b9803d05da076c03e805b002a0da41e381a30efa0734707802d00d21ea43d5911122ca45543e69063223a0a943a9839f02ce05ac0a280850f26395432c81130a36102c42883f30d223fd20e6c1a30efa0bb40ed81cd21aa395407b802f00d21ea43d591650f9a0a940b38191227a3d1a1e3c03d02e60bb40ed83c7087a0a941ce8e0f005a01a43d49111223a3fdc3478ff4887b0bb403e805b101a451c8ae9161233601a4038911d099200cc01684390d16385c3148e18878f005401e817306d20bb41e381cd087a3c3c8df90e71ca910f603082ed03b601f402d90d51caa03dc01780690f5244444478793223a13241f3843d1fc611647fb857709ba3fca1e3c2ed03b601f402d839d054a20348a3917f22ba45848cd91bb00d201c488e84c9006610e43458f4f0c523d421b4c2ed03b60f1c74e839d054a20348ae91bb00d23a040168368878f0bb490c4369a2fe376a0e6c2c105b6208c7a34173807a00540b981cd1aa60f1c1b48e710f3202ac07381bb05da076c77885ed223a1a3c779479981ce3c2a1b4c369078f097c83e8ec886d3039c17681db078e065c05583690bdb0bf43ff8807228e2134152829f07360b041f083270ef61c4c3868ef2878f039c02f82fd05da01f402d83c70f323b141b29063100643dc84e87f10f8e04bc0e485ed1dde06fc3f6479981ce017c17e81b10fd90f1e07382fd05da076c1e38de50ff206c476281931c76010c3cc47f981ce3d923ccc36520c63a543ff8ec9228e0a2c7a043c785da076c8b582c1078e0a7a1b4c36520c5073617e81cd0166039c07580ef1aae3674150819909da13446d241cd839a0a840e683691aae06643cc8d4b037601847594369839a0bb43cc8d4b0376018417e85391b1a34fc1b48d5d0ff207346d181cd1ca206946d080ab05da0bf43cc8d4b037647f43da80611b1a3cc43898327058205149204f3185da47f443681d30c62190431f8d9d1b3e11ec27f4e5185fa07343cc8d4b1c9706ec03087ec9b1b0bf4176913d018a3574264825f09da06946d084e91b4a365434988bf223a0b044038327109a1c4c385453983760bf41768145029a351c91b8d9f01ee45fc6ae825f00760d348fe83630f960b0408a80910a7201346c64799a3b60a861368da2839b0bf417681cd1ca21e6472583691e62051c150819920fa3bfa150c2ed06d241f412d8eff1c8e00d415091a901053cc64ac8f6d1dfd256614586f112b1392e0408f308f33394417687e31c960da47ba8f63037e1e641368eb48f3341f407c82ed00fa3bfc7ac925b0f32469488c91089ec739441768e4b06d23dd412d805f0fc6))) (q (ReplayFast.packedGroup 6 0x6460678039096a021a0c6c47b0ede1b6a0b9c17f0306042c2e34167858607648ac41158a9a180204bc66b10810226336873e810b0bf4193403d8ec61e2201dc60f0c8900be20083ff0e7d005600a803d010a027c044803b1ada034406a80c91e123e9470083ef1da64504727802f03ae098404b82fd036223447d08fab08da1a440378111a1fe08e204bc26103ae393c01780f71f2e0254748834d06be08dc3ff880321ee1f3441987b1022a0e54037859b029a3e9a04ac36b23261f6c11b403b8112021400a803b1e12032c1f98e008077054401e8085011200ec70080971da6027404f80151c9e063c04a82fd03620b6c07b81d702e61f2c906911102de1e8c11b409784da3eaa04ac0891da600ec7008e4f031e00d4042809f007a00540c68f9701ee0dac8c987d70fba1f3487b8111046e0d240ea81d71e720a2c02282d9044100ee0a88015007a02240b38ed31c9e025c1bc8f3900760d340eb814b22d63a44160809524b5059e12f83c6812f3e5c727814b22fe45ac7488f390582464c0eb803b069a025610087fb0fb90226042809d013e031c01e80150112034406a80c9012a3b147758de5012e0fbc71d409784d600bc04b82fd036223448fe8ee70f5201bc2368ef0812f3b7401781db012e39c41af90630ffe43dc8a387b1053e01bc1608091029a013477684771dc5025e1b580f520c61f6c0944095810a022406480d1013e031c01e8015012a37bc04b826b24a9044e1359062812f025c1378e24812f372404b8e0f03620bf401791fd0f5201bc0d881d310f6389204bc26b0a6d0256042808901aa0344063803d002a0254024826b012e0bf41f78f1f23da06ec4688f2702ce3c6204bc095010a0224068803d03b6027c04b83671e1d025e0ed90d505820a7c406912722c2418c0a292111acd02560428089007a005404a826b05fa035406881db0136027c063805b012e391478f80f7005e47b40dd88d11e4e3c64349911d117e1ffc160879707d23c5c02691b4812f0bf406a81db013e031c0d891fd0f521f2c3fa8113005e01bc0c888d1012e45fc7a88f73029a11ac7ab4097805e019c0d882fd013e031c0e9864302be146c280843d012d064607b8799069a0d8c08a82030582104c048804d2025044e0d882fd1cc244f44688e471cbe00c40378e6708c21a4c72d88bf009a0b3204ac08501120354068803d03b6026c04f805b002a02547878e451e3e0e7407b802f054a20348ae91610f3645fc1f38eff04c201bc88e84350d1605ac78c4095811200f413580850112035404d809f007a005404a8113032200bc29b81df009a07320efc09f018e45fc048843d1e8d07367ec814d1fe2152c3788477100106460ed83671ca9044e08980f7005e06448ed8e9c8323076c02d839d054a20348ae912722c21e6c0379193223a0f9c21a868b1d5205ae2708452822739540b58e30812b076c1b38fee8113021404e803d002a02246a983f31bca032c76284090bd202541b28d74812b418c401909d029639c407a81288113021401e8015012a02240c88113054202240c881131a7e032c9058d568227044c0a881de822705440a381128387147c2a1419181120fcc150804905fa031c8ed8d4b037605146ab80d91b3a23446d28d9502cf1a4c92788be81130bf40ed809d013e06440448d47246e34fc07b80cb0fce355c1cd81b107b60f841ad877b039a4584150906281130bf404f8089247211640ef8113037625640e180cb02ce37d20e1cdef03863bfa0efc1df019609b471241df84da3c92089d233019647b2044c14b05fa076c04d809f018e016c0ef825b06420b0414f880d23461f3c89387bd1e0603dc15180cf031e00d411981130f360224757840b21ba3a92151d25b1bb5077e04f80c7246617d41198e31038641f4740419185fa027404f80c707e6351c07b8191081a355c06c8d9d0542476c6a5806103761f944688da51b423654349911d0ffe443c2dc8170839b028404f80c7101a22e414f82c1064e1c4c90d419185fa06c489e8d5d04be47f48ed87cb1a9614e40b94167870a05ca04ac085007a02540b381cd0cb2064469f80cb1aad073604a803d03b6021404f81cd0faa35fa0e6c049018e064471391db028e3a720c8c1db013e0e7476b82a482cf025401e8085013e05440a282a2812b00f40ed80850136027c063801502ce077c0e6877d2372395478780f701b23fbc83e8f4704be01040ed805b00760d8c0c882c10f9602548888793097a44741f38fd90d1641a41f48fe28efb116407b90a30cb3383c0658f0e88b339140658dc8839b00f40ed8015010a027c0b381df08b2052c0e6453783b60d9a0e6c1cd1d3a476c1368ff488b3076c4218e092469077e6bf91491a8d07360ed91a70399059e0b381df247245fc22c81891d99116612f8e4683bf059c29b81df08b2052c69f4459a2fe052c12f8d5c83bf076c15181df03b645fc8b582c1053e20348938d6723263a220efce0f03be376a151c1db1afe352c0efc39d232645e4152416788b2077c29b816722fe490a0efc1db06ce0a8a0b3c4590a6e059c0a581de88b3076c6bf8367873a0d7c92282a483bf3dcc0ef8367246510f61608362881b351c0c48d56854739540c48f0e83bf35fc6a5816b86d647520b3c2a31a8d021601e801502ce3b4c0b5826b087a393c22c840d1c02) (q (ReplayFast.packedGroup 6 0x4aa8afc45f1b1d456632d8682a29f1ce43998582a28321943ff4ec38ca619d2354c2f323ad1a9635487330d4937b66dc819b1b69378e6f18ec3031e37b26f1c1930312378a778d119025135463a187809a8b0dac1798e1e9a871d7c8a04d3d83423bc269dcd3b1a8a34e40c58d429a7734ec69e818f1aa134ee0c981891a7545260fe867c8a6f004c00285369f1b145c2ac438587d20e127bcc06500c2147c2c1491192221de2756c23f0fb604c249bc9371f163de43468f8c926f24dc814868f205524de3488693208d24462d88da51222244c86280b9017a16ac31685b11d5a248c48b843b126d3ab6032806300c23ab41b28f78a283019403186a8a273018c03083d1067a0e1a897c06300c20cd41c149138eae1dd2488c9130bb22442896c06500c644a632d86a69277089c1dc8224926f24ec2ec89368e631d443988558a24b006412851238f5e216c2338441000e01aa204c19d0811445e132830ea2174404097510985ce43c23cac7950471441e39c873d03e543fe15f83b7057142a61f4845d0881429e4f985931409428e0eb909f85ea08e284dd23f10e1151e00d8021004e413c2a3507187ee128a836c0f7031e05c2740c7630f151fa62e081868f77436c128416f873a0b143dd816f0006003c74047bb8fd244548d187bb053a0014041505184fe0c3a819c5bd02e940c60d582f7238d3a061728e80a05f068407c8130a03f01640d487c6a02714a47fac4050e7d3fce2e190789fdf0bb411f4fe380a210aa7ecc1070ae6050a7b1c1a702610d9e24983669e4f16847ad8f27028a3d8a7e5c6090f113f2603180c49f8f1d7c3c44fc38e8a1dc27dfc51f1f771da439f4fad88263eae32a86749f53104436386749f4b06c47374fa18dc643cc3c04f9f8e861dc27cbc49b098935b6341868100a635b26bac6f90caa35d43714f918dee195c3714f85802e48227c1c5af1aa53e0644a88c69eeb16c43bb4111822201b27b9c75f0f153db60fc867c9ecb13d438e45a78b4e355a7b1c51f0c1e1d842c04827912e209a7adc5a111013d6670982c71e95381e16382c31c0d37ce6f982c51e7d3d5632a86769ea31b1433b4f4f8a3e3d1e2d285449e8300b4034483d916a20f229cc4d30a713ce62d48f269caf395c0c78e109e633b7c788818b1c213c9e30786489e4b1d6c2d587769e470bfc0f482529e3f44040944f1985f6078414282529e2f04f428f85430b02160c27486289e1f07bc0f8873e9e1701f417287c69e13134c1f6844923ce123a781c63f0c593bfe26b83ed0d261122779c693088d3bc607c8a9a9ddf368c2554eeb80fe13544474ee785e606ac8a24ee38c661802770c1b7076205fa76ec74b0f053b5e07581b101893b360758ec983660312762c2f9059e3ade0f182b69d6b3ad46bc826b1ed13ad613f826504fa35aa759c6c70d823152757c6b50d761abc62748eb91d62362754c6bb208a3e2434990269d4b14a42ba84010e7d3a560308e949d43195433d44b1896212bc6e24e9d8e3e1e94470437986f2110274ac0650b093a4607680df1b951166266846708b2111a745c6e102cd3a2623384469d030b140419183231d39de17e83da9ceb46540414e718dc21c32737c3010189399e37790ae9cc703d407c8db69537016454d4e5f80a600a272dc6651cab1d9c39f4e5185ca0c2c896918e9c9f136c34684429c97030c05b8e4784a6391600c80769c771c641874e31836a040c0a14e258aca388e27484569b1b13946c64e1f833644a40974e19836e0ec418083da86570ec485f4323865602d41914e1785361be47ce4e0f8a22192a704c5b30ef138061b08e8a9beb194c33b4def8d2e379644d88909bb7194c8a74da58eba1dd26d1c5270b91368607e817e9b3b1be43c14d958a42150a6c6c3fd08a535fe39a87769aeb19d4218c8951165109e213801b086135b61fb84288ee71dcc6b3c7330d05357620986749aaf1d6c3bb4d538a4215126a5c49b053d351e29085489a7f19744acc49b0dd92376290841f0a91235e09e87690b0d234e19a880091971da41c048bf8bca1e0245cc7390d061a0402983f90851220628f854490f70cd41ac485189361732421c5af0a85191e0a286469083107c34348238a0e193a400c769027a0e023fdc65d0dd91fe624d85c68feb00a433086808fdb1da409e85a50b011f9e33080288fc70c041f047d58cc2197c01447d38a42171a373c07f00fa1b9a18ec31506391f460e880c48f9f16bc32247cd8e6a06dc3c647cb8cba1a0a3dec8dd11651ee6271850d01891ed632a86e88f470c041d891708f37016c42e914321ee45143ccc00b04711e5e03f84d7111d1e4e06f80c48efb005c11046599142214230bc04d01250f2e1ce83ca8beb129c25583f7098d16e62fa81a10b7117d62fa8e6f03523b822fac1a7034606ac73a45e981da1ee22dcc1a503463a8229cc3ed08da14de2218459a3e201b216dc1ad05b510f60d980ed23ed10d602c855711ae427c098440d806a0164065840b11a644643da440b8326020a204c2e907850fce01980d3050211e403643ef8cc61bb21e3c2e90f8e21241e14385806611842218379a3e201aa1b3c6170a4e171a1b1c1b5020605fa16dc5c120a10b3638a868d0e150a8e1b081288543069c1b58128853f149c30285c68467050c2b4816283bf03f40e6c1ad02fd) (ReplayFast.packedGroup 6 0x2f0a992d2fb26264c7e2f0931ea6471d9c1c1532183ea1a0a98fc5d913594c76293931b8ed204f42c053198a0e192a98bc5070c894c5639e83b2a627141c3915311863e0c5c062530f8ece1dd2986c6c71f592c1e5858701160d31ae2f18c6aa603177c4e952fba6024bea985c04b01313fd62018ff4a6131d9c350530798d21292982c6570e021b8a981c0ef06414c062f085df13494bfe3b3924498d3137c39149d188521a1a4e6c9d118d227342ed89e298d317742f18c6893a3177c2ec85e113a14bf64f685e318e14bee5d785e3134d4ade5e692b715c13ea632a8fa91735209e413834ea5f326dc938d27112e14bde3578fc2a5eb0e3c51f52f38e8e2f7a978c4050cd94bbe2758644a5db0e3451452eb871e28da974c4df0e514b9e297817d0b914b9626f84a4986f163c2cd8c36a5c70cf472d52e187fa139425252df8826268a96ec4b709be150c291852109554b6e3b0873ea5b302dc25552d78da61aec54452d589be1912815c70120554b4e7c887bd25454b4625584df098d4b3e08c9200a59b497c5fd52cb81820f8a902c5430a8a0fdc9024ccf8bde333a964c6c10d863172963c3f725854b1645988951f554b0e2d88542a583077c32452bf925a0e2c48552bd836e0f8295dc38f14794ae61c78a4aa56f0e2c58e4b2187162c8295ac52900514ace20284aaa5630c7439452af8eca15f2956c25f0d2d4aae3af86aaa55310141fb8680a54f1d9c1bf52a58b5215f2624c5990b363122621c5990b36310a951c6b51f854a863668770a53f1bec35a90e0a53b03b4289529b8d821c7a809d01309554a661098688a52f16246ab52959162231438e502b8bee40aa949c74b0df61e02947d28f19854a460778328a05710ec815528f8df632ea946c6f90e023152945c2f320a1344637c87011a2132f637c8701197930862c9859d18414a260148345250f14ac39f52838eae1e22856c65525063eb245ed0ad11794a16029842ca397036c8e543f187e20582941c4310dd1330637b8cc0a50310ec34a48b7916e22cc374521ba436316a93ec4510d5549de093855aa4eb1be487052718716260245ac8b511e61e0a937c21d0d0d49ae37d8edc9c3f016470f50578d22415a934c7bd1f8549861c78a44a4bf0e2c592525d83d20bfc15f5259816a02cc15f802302fd495e07e81249873165c2cc858b187148760d681d2a42f0e2c594416f85d205ba119c1bd046537be3568deea32b1d2c8ca512381aa448a88bc2e9222d414613592169c0f0ba48284df39c0e37ca71dc0db1c753b9e02d8ee69dc7133c771445981aa116278bc5a51e2d10d60d4843487970bbc1e542cd89b60b3204ac2f3012942ae13490aaa3a30b9c90e518b89d647428afc46d22bd46168c2918aa06706948194ef389b63bca759c6af1d653b5e17e8ed69e0706cc781440b806a102a151c1a705450a76177829ca12b036484a508381ae420a824c4d7209123b626988ec91cf06ac47348df85e2237a244c4cb0911250e0dc8942a3b706e48ed52558d5a37d2929c0e3012517a60d985e88fd306e43f451c78602471a8e9c04123a5417e17f905ea4a3129c252852107ee1522927c6930f29491e274926ea48b0cf41bf4f5183f63d42921c6b303f237d2920c2fb04ad216642c8001001a0de28d3c2fb01c2469a91fc1e104a914de29b823aa47b1cec3535163a2c608f2487c365121d48e6880806aa46f1cf41c150e3850a438a1f8c3f102c51e5629b8794a46b075c12f82369fdf076c7f75233809e049272bce571dbd48c63a887470e9a34c2914c0ef01d6193290ac6c32429488e36186b70d9a348a8e8c4672351316690d91d118b1486e37d86f918a546063b3865b0d41459e8b386b50d9e294a8b3ca590d72315a856d167215922f68b38da9117a36b28b3d18122cd486690a8c510d9e294290ac6d10d9a2a3a909c6ad0d861b0462b4eaf98a23abc625496b805a25aa908c67d1f021c7a3f4c10b0fd1483e3ed812ea41b11a4348823b1006201c84e885f025e02ac223520b83ae0bcc11b520983c60892901c5210b9147f60dc8da0a3e71cfc8d791ed8cce00a282bc74320ae1e0285ec3f5102112261f584af091139d60f490bc92f70bcc1af911e92d7032473a806892c30344034403d87c200f41ed494389ce170c31549418cd2126437641f7928207dc4b081fb12d507de0fb81f912f525064a0895503fa250a3dfc19d0f7d47ae0f082589bdf194c6fa86fb1bdd45ee0268090a1f309c487c917b0615479e00d8450a13f1a4c84f425d83ae09728eec63d0b6e189a8edc5c30301473e26c8a9aa38f0e9485951c38336035c54d51c186b638628dfc5310e7d46e60d491b58aae04aa8d8c4b720ce354c21451a9a35211cc23c9022a353403423f9010a34f0b7419051a58ed20e1a8d1c681233f1ce42a451998d2209a417380d70f36112400680132211457e232915e8f4317ec44687de89fb1e8427e51958df61a528c9c0d304ce0b9c4478a9b0f52000c034518f88d211d46c5518ba316403c2409010a31711dc23c9026a30b1184236846b20354606235846708da40f28bec1db21e14476176911c9e2f1da478b517b8fee20628bccd9b08ba364a8b8c0110891097612e9108a2db066c0e551398ec644e28b3d16708fa11fc8135167a0421204811516590b6450c84e91450012))))) (q (q (q (ReplayFast.packedGroup 6 0x216602e88589d6b2dc41df8b1c9ac73ad4141827f04da358a9eac0ff02021cfa9dac74327694f4e0d883e0a7a31b445d553cfa2ce295c62a86bd18c14bd61c78a4697e34bd45f853cd80c202e41f0837ca6c71d1467152ed99624d8c5784cb199624bb264dc52d094917d65d6859517bd124626185f50922424a61bcc371856165464d53cb973616545df53c9a792166c2c78c30a793324c2ca8c22a78f2f042cd8b9ea78b1d9435153c39f3e4bcc3b853c18d8e1b045d446e9852e1ba29dfc5050c5d35fe39a854299c335fc2a24a278e963382374c4850dd107ee0fe81fb144d4ef61fa8454a777195437153b98d6234ba9dbc6c70d921b0452b5217a42e2bb274ec3d11d01146628c851717a1307e37c8e9d1f3d105620a8c1ea5031bdc94053b58e9a1d3c5a753b3816e18ba9a0d3b30ba64d029d9cca70bbe31fa9d8d0fd24a9307e2098c1ea75f0f4c3c553ad8a12140406250cd83c6433292fd25f15d1209e0fe88271d414eae3b2873f23db19948f653a9a69200a29d3c4190a9123d6029842b004e08922adc8f50ab54e560fc9394a74b049c1be53a385d2036c87653a184120854014539f95e60e2c597539d8ed243629cdc5291cb52c865908ae4a7333f1c39287e50e454b16962938ca72f036c38c82eb22a54e5636493938ee241747aa5391890a1ed29bbc7c5110e17ea688cd1126ee3472668c5eb0bde33429c7c5b10a894c962f59324916b22d49c6c6550dc94e2e0138530a71307f49c3c6b11be94e1601792268c5716042c184e90c554e0e340805304414e0605b862ca6ff030428752db8a524b6a9bec3070e3d4dee294873ea6f317bc94953778dee344a9bac4e709494dce32d8684a34b04f48d24e558032009c2144a698cb63952527ca690d761af4527537184321a22976d2ed15ad29a661486d314d14dbe330820b0d0d15f6857857c996732cc2ce8c2ea6db2d842cb8b38a0eb051483a536b9682166c59b536999624d8e5968389149132c61c7838b145532561c78a38988f139c3164c3980be01840b04c21988e30e46109362988f32549b48c46992b3254658859518494da62c7859b18654d9e22886a4a6cb142c2614cdd80c2017c0af4c47988e163466e5363993e16446164b678e861d243a28b66a6c3195c37b86e4a6bf02dc313434586860d1401452d1a5a213129aec41f26b70fdc2524d518df235429acc3430cc21cfa9abc76726ab09249a9c65b0d454c962f78bd0a2eb1d9c8ba53058df61ad438e52c797e20e2c5914d25849a1a8a62dc4050d013136014834323e51fd632992551122225c82a889b11c24a4c8ca8551254512a61fb84a88f9f1f3c36086cd18991f3e69286c718b5129e99287cf094e1fd24fec5dd13f91f3e99287f50a4217243e79304990f4b1c64385e314111fd63fa930797da4b1e2ee89b2a5870c5c1464c6984960f341be47f5a5864c9463487f4999f17ac6674c6998d212ac20192c6a5874c943fa8521258e4c1c99287f525864d4625b8722a5871484961534f85f61c929a6c6571a454d2e397834ea6931d9c333873ea68f01240708090a68717dc2f58cdca6734ce467a85d714194ce62e885dd14014b2e06192ca976b4ce45da85d517c14ce62e885db17651fd63fa933926854d1682e8770a6874c9425389ad935617444d653398fea4c9499c84a7876e129a99cc7f51fc54c9e23d847508d24032879c5f719ad3f8e2eb85dd17c1129e253864b21e64ce2459c8b3113e1a52583c5211fc523f62ee88fc95eb2fc446ac5dd136d1fd646a93250a424b9c57a8497083e15241db8b07264e177447d87f4a64f107c48f87f5823e1fd2644c5dd12e12bd657a9324961719841058682960f141c32590d5098d242632d868091ab23544db932511aa14842e485dd12121f3c5f84b05823e00a2484d305191123561db93250a42242446a89af12c6268c32a81fd0d8e19dc44b88e1264e26e47cf838b0b1216544c0931b135123569928af50f9e4c941db89090a422bd42ee8b050caa2aa45d0838b03fa1b1c5918677112e23849938bf31f3e162498d88d4960b1f3c5f44afd8eca1cfa57ac5210b924c1457c490992e24c9429085c92686177458289090b5e2b9a484d3250a424b742a184210c8a14842a184070caa1724973848512122bd490286c706863eac4488897115e2384371932716162c1c7cf91f30b2a1d9457e5343a60a25ca7f1c5431aa60fdc7f14b05960a1f3e28387cea60b43cc25280270042006c2d79204a1e7137c3e74edd9912276c2ed8a0c9913178c2ee8c8899074c1450c497992f2176c2ee89d295f32be45da85e313592be62ed85dd134925e664185e3140925ce4b98af90bc625e24b9c5db0bba25ca651c52100a6013c2a44afb8bae2bea4f1c701260a43cc76e49e193c217442eb89e293c3328c2ee89e0a6831754638533f867a0eca934d3050d5e49a299ec1fd03f628824fbc5e113ed27f62e889fca677043c1a749f78ba617644fb44a789be129a99cc4ab267217d23c0c7010e961e0297fc24925fd129e28384a6a673006c92453379156217299ac5ef0f010f560bd83d50b924cce39a878ca66317644c6532f91362362996c8e111421a52993c78f0f121cd41d385c8a64b4c9499389a6a657195c3809280a653177465847e78d121a0c21187e6a64f4bec98993250bba) (q (ReplayFast.packedGroup 6 0x46baa6bc98b0baa26128f7c19b23de04a2876c07d05ca0b0c87654d585ca0c3aa47c365291d534e1c48ae6a0d706f483554d183d20bfc12854cf81ce0bec19454cd89ca0ff491354cb8d1e428c40388ad0dad53263cd8443298f003400990f0a98b0fdc9ba54c389ba1c42a60c6090b914b5630392d50b8d52fe58d838b15bd52f609e8160a977132c27d54b980a608a2a5bc24d0441359e10b8d66a96b091c06254b3842e4562353c665089a1a9aa1cc3352872504aa58c217161641dc341835907f6014408b8028880b1ce42e485cd080a4dd2a57c4e7094552b639e87370b013e0638e8f810ce952ae36084130b3619f482e92a0a9533e0494d46598cb21a52a53c6630d451fd635a87f4a747133c0d593a2a94b22844794d679ace1dd2a51c1cd0b914546935915124a94a5694a86e28afb424c2be54a180a6506aa4fc1ad01da44aa8fac0db23e9472602b91c8a93b436c12a549b850e52660f0825082270d9408954978f5a1e8c34f8788a3ef03a402f81bf23ed525617f80c4a7cf134c1f68440a4f70aec15b81f10dd9498e0d49262927303a431e93e691fb038c26f84b90126006c25148f98cba1bba27bc4f7292a23f227bc93911f2246c48f806300c2164c3a3838b121644e41be9489122a0ef448b949712561b3495084f711b6238441c87a524f60a5ca4c86ef124d526603280630e3a1bdc9558922a92f24e447c838b071e242c89c88ff00c6017c149831b077552564898938a92316c484248f9923e177447c53cd81a601b249cc9391872241c05d806300c20e2c4859491279924e648d89391259524619e83829273524448f89110b6217bc49c5491817202c4030805f03a6058261cd0892922162461c48fd91fa247aa48d4912927247c49689110eae1d6c49785ef123552464839491123e1db4a49891b0bde24bc3b192bea9271da495f549180c60184483838b12161d9c3b1837d124624bc1de88eb0d76245a49cc5d91271415e3499056a91f0d847b5548d88c24062a45c76100ca018429386190b0d522603180610e761ccc1c14de59bca1a628e8c1210b6937be3a58dee9c770bac71d43cb83460f2a4fbc36523a127864fb89e08817032c20554878eba414a89dc2f7227548362aa920c9a8b016c6a2512180b244821e3c19d078d459602c9164a4170d7c9054e0785d21f1c40f8e06a24711cc019806a919b200c3d78069000a08e21bcd12308ce4274466801100060de269ec07b1a79521602290cea9071a94351866508a152060288428a8ff1d5c829547d80ea0312a3dc1f50cf951e62d78544a8ef18243c75475860a1c92621c4930b8d30de304864a985730dc3028c431856167465648eb91d63e7aa39c6ef20be1aaaa04d1851b2250246d654719b1a05ac25f546fa57a0e02a36c1410b0650342c05041a08240942368daaa8d74fa49fb5469826a0e0aa33c13d28cb4c6c39e88caa8c71cd439b810ca8c3107c340545f88464dc2a2ec76704921a8aa2dc65f083a1a02a1fd43f17995166a0d85cca8af0a6c93d416f819a05ba963d2c715cd515634486830cbe10a2a29c42526e151461be82850d06513e39d873307015136330820b289709040f95449848a0f82a23c37f02720f82513c743144d511632e8d6d0ff5510e0df83e0a6db4f4c0ac53438ece1a9a598cb3126d933d6330820d0d05334e9a18cd319e9274633089d0a6f70cf49ce53638ed24dea918d23126c551062ed92eaa87f2eac2c68bdca87b2b741c78a34a5d74bac56f543b844250e60f0939ca5774aec5725437a8062fc2a1ac3351cb550cea12872885970a6c16553cba79650c62c7859b173950a63028da2a5d350749745287887633aa7c9c41d0a46152279dc765250d380e82f94289bef37dc7c98e0b058e3d0a6fbcdf705860b247014df79bee0b1479d542fa7d23eeaa16c4e30c5950ae39a86a2a8531a949e287c0a84f0be415d4fbb8a4e3eea9b3d3c526cd5076061941ca84b0be4377542385f20ada9bfc0b326fd465e05f9196a8434fe4a0fc2fd0641507605b8320a707078c15e41e58e7607949c1477d80461df2a0dc3f70051274600c802713a1212e426884aa83304ac004888ea82f100c25154158b5e152a9b5c7390d0d2cc69b5859d16614ece05993b2944f48c45135413827a4e7446594118606094a623cc470b99503e43c8f8ca81b13a42294b97972e2b52a05c5571a79502622f8d98a80f05ac393512da6ea173259bc737225a0d12598cb31166e166459c53e38ece4fa439f46e5915e1b92515d3e3145550161198158a807176464a540195c60e3c51d4c95992a2b829ffcfb71e920b0c7cc53fd87064fee083873ea7f302d405983e0972f34d414d8b96a7ef1da494353f58b322ad29f9c5af0c9d4fc619c833b00514fa619f93e8a7df018c05d93cca37b01348de4abb95762b342cb8ac4a7db06f40b053eb826e05629f4c34100514f9e271850e9a9f353c2ab8d9aa7cb3a642ab8fc0a7c70efc51753e189c61c9a8c9c05b23254f7e5be83bf16594f5e1c193d706fd334e2f78cd2a7af0c040dd83e097e32fc457352b995e64ae46084cb38ed214ac1a0873e8ab314742fb855898934f5c6248cb2a7bb04f498d85850a52114a9edc13d06f94f6639e837e91af235c2da536da6da2d129ebcc65199a165c68f4b6796ce1dc2241c4f50905) (ReplayFast.packedGroup 6 0xb9c11695ad1b6e06640d081a51b7236d46e78577299a03940a681d1052641fc6e68d53193a2a62ad6c68f0156170c6e781a91b6a040c7708dbf223a201c43a884d09fe17cc38741118002002c08855ab80fe132c8f049f793ee36d23ecc0db0fb2372a8ebd1d71b6956a63bd862cab433744166c27f0d1a119438c80db099a0b3422191432b410b3638c80db08ca133416695a190e25682166c3e91b8a004c003871905d6036cad4830d05821a3423284cd22ba4584454806d04721b5c69c8dbd0cde011cad58dbb058636fc73a86df059a218c43695a0ab570a1c8ff55a98d1a1194175871901b6133440d88171042450c43188751c9e111c166870f23ea13fc1f383ed0bde1b7c2568dc926ea373aad3cdc105d61c6412d80db08ce3744ad195a5903e0c3aad1c85d0f62393c003806cab4347d42ed84feab3f566c69c959d829e37342348dd0ab3711b46e85599a0fa565e12f8dbaab2b0bdc268845108a615342bb856d0d16373c6e6877f0356564e3878ee3110e22eaac7cdd3102241a42a685770ada1a2c6e78dcd09ba563c6e182f70efe06ac38788bb110e180431a9591829636e2ac7cdd3037603a427080611cde36fc17888110aee373c26e856d1b9a41a4345857321423744062830305fa36f49b38dc103b6198c1348239100e213438586e11b923bbc9708103096e52146e28dbb2aca11d4a65558d8e2a1c5c6e58dc105fa2342ac5c69307d2136c224558989a2035413e871906d201c29f0c0c527c21e22a5dc31f0e5603a414a51eba3d636442339016a3d7116c2308da698f3175c63c4e7f964a0efc5bb4ab38ad6158439f4aa3953e2a8c1df8ab29cc315bc2ba90da896b12d412b4dd9a7be30425bacb23077e2dd26eacdd5058e0b0c6ec4dd59baa0b1473f44b5a3d60a52259d3e9119512be2578e610966372a257c4b5095e372284dc0d5213652eaac3c19b2b0b15540975583899a18ec23184feab03006c229557f8c261e22abec7d7228e0a72024c049024921be25794bb0dc221bc432848aaaf7014409254bb895e52eaabcc2f504de4782abbc04700ed55d626e90ee9e6b0fdc2164e7185e239c26add5751e6a0a0c6ad557584ee09e46b55573839e19220f2c1e5044542468488774aae317642ee894ea18f04240bf50918e4624448639090945328a499e8a40aadf509439250918eb61cd427190910c5a4dfc0dc8850aadb119c22d8d92aad7109c21683f7098555a623890208b5716cc2d58624aacf35b421350c78c7a1de2488d085218e4a0c39185e50c7a2442636c5e10bc631b28d4c51f15f9204e1dc83208dcb1cdc39d86a085970b2c14d86e5102538e623691a89bd3063c6f44de39bc638e291ec737247955966dd86731b89558e0c581c8aac31d7c33186a0a33f107c8cf8840aabf1b1c3a38b88aabb009429694df8b9a537c2e3555b936a26e493589b09ea325c44da8f51129155665e185dd134d547648f85dd11f52e269a28faa96ff1b1ca8e4a0d93da176450649998bba17644f249979332175c2e98996933326642f08b7e9337266c5c485dd1331266e2eb85d11335555e50185dd19ed3f8e26384c3080e12146ba49ad9fc626b2aaac419092e1312aa9c4930c0e171a937c42524dd33c6330820d108127f64fe8a090bae33c221fc619087d554635587c10dd9553e1b291eeaa9b170c845554b81ea04b2aa4c4b901c6137c28850fda1fa19d2aa3c7a900d155168f8806e8c2f12f430b5543839e184432446218c421e22a9fc50d2a7d550618b8245052554fe0e8864ea1d7036c87550c78e46431c392553da4821c92a9dc1bf0c4d54e62b287c0aa6f100c2df84aaaa6b0f4497f55338a421514a98c5cd2a5f47f42e3552d9e1e0ae2936c01924d9086e10d9158aa57107c2a1546ba8d600a2311c7610c461e32a94c4e707dd549e3af86a2a5031adc9404d4980ae016402e8d48aa4b015c06982e50f89548ea748273236d4b3e290833d02fa4b3aa90c51f2a3f1da409e8582a18f4a0c3f290c68ab7145c3a687850bde162c2ad47ed8a3e1fb2a8ed30d0b364d12a8dcf5b0b425466028854287430efc19983a0aa2f04f40af55158cc61bbaa89c0fd02021722a88c6ad0df61d2c85b550f8a0e12fa6efc35f2a19064e0c981891bbd5436179823ca7b31cd49ec55098d2253225bccc0516f20efc593524f89b6493a7b4c4e108ad3cbe7b4827f04f209b47974f69aa12097c1388f68aa133d141328f349d83104433a4e6d8b92128a71fc64501da19226f5c6910d2639b26f0cde1031e06246f54de19bc2064c7604e399c72371a71ace351b7938e6721818b1c7138d671a818b1c7d1b06a84950d0d822a3435a8a888d831abc3608a92aa1b1af436486cf1a415426a848a59151e1b0c54c5509aa123184a85c6cb1a5154263689166a9d300c4a745507850201c2a82c03100d5540e3f8881caa03099c46654ff80ba10e444754fd81f204aaa7cc65d29f153ee15986eea9f350948fc54f79e1e0adaa7ac1b7076205caa79c4e720e153c616282e5061553be1fd842aa9db3c3c85f54eb80d246de8db830aa9d309cc03454e78166030428854e5820e050a9adc4df26b5538e24285c6a9c305fca6dc01729b50e8e19983a2a9bf06e40bf54dd8cfe52e2875c2eb21d638ea728c1d905863942a6dc025085553660138025068e))) (q (ReplayFast.packedGroup 6 0x223cb0fc2f11ba5587601380b708a5398626584cd099e37246e38dcf1cc25332b0dc19b05da4142b0cc5771b9d41ee267907aac2b13446e552598b9a18ba3f4c0652c2a0ec43f484e9037e496473756178dbe0afa92cc3b11dc2496470c8017004a198c9f15615a81a009477056138a9a584cb08868f1ba1584e401909d06ca04bab08c2f506ca08f2b07c011002604ac3ed8238ac1b216c42e909d21ee04ac0078238ab2f096c074835d2b2d5066438886d224e5062b05c6911ba1582602f80e70189581e233846b1b9618f46e641c9ab36373cb0385511b9a05346dc819f222257d41ad8057018e58246e183751b7a09ac03887af0f661fc443a81c9111e002c11b41c9833e031c05b80b3016247a46e586370392178c27c5609833e4294afa813506b6015c06380b32bf657f46e080ef1b9618dc0e587ef2c0a4712afdc07b014a57eab03d59b027a2e72b02c2831ba1580e06380b100e25414035826b1b7600ac6de81e12835580603380eb02b257d409e80c7016e122427796011b8d12260778dcb01d636e406380b701663714258912308e61ea43d9884f10ea122427c85b70c6218dc3138dceac030fb4affd1f11ba157f60ce82e9111d47c62368283088647c403855fb878657e66db839b02fd57de03e82ef228957d6afa95efabde372aafad5ed1a72028405684c9027a50fc8b1c35b09de3da42288dc50d161d9c017803306e636f41359162abdb053caf651e985ce0bb46e091e91b7d57b6afa95ed1b9557d609e84cd0996371caf9c7c11b9157c674895ef89a2374aaf6c13d1b9a151ca1fd1b11b8d151e40890bd1ed2151c9e5907f287d57ae1fe88109cbf46bc72f55e980c653a40348dbb005607840198029235e3712af3c19b2bcb053c6da55e386ea36f2af0cdcf0aae15446da95df829e3732aeec14d1b99576e0188538ab0f07846dd8a231c8928966df8dbb1b820b841618a249447006401381ed03d6561c0f481f5016e039407480e71b820b845114a2584ea2892511c1e91b7e0b0c6e68dcb1b7218ec01384511cc219346e882751445561e5598451016e01da8b8c1e1050e094a854c27122e236f4ac390a92bb30bac6e9558790b6217c84e87b32b0e04b40978db9000602740d381a900d2370c6e78d39060647dc6e895af1b9542a68548d3901a611aca7487a9223204b4097801101561102854d0a9099a118c06d8441001a387c6dc86d51ba142a66e590a92363136c6e950a98b1242a46e280471ba211a49f384411b920f9c8d85171a2e2374aaebc00f046d45c617584db2b6e1a4c1b2823d1006201c84e885f22e204b2aeac0d500d956beae486d5ab5e37141f486d5008a36ec6e9871504f25712ad7c0472b9613346e9868d2baa56bc22355d5859a370438a868d0daa004442d885d213a22ac0c6826d04f2052c6de8dbb1b6a438c2aa95d386b604b236ad5cb1ba61a34727871510ba22ac0c6876f04b609b413c86d51b7a36ec33795d183c224eaad7c5552b5d573e06d871b09fd57361668dd2ab97119c2318d392b93055c6e655c784fa5352892d12500ed57163468dc52aca117c72793370dad570e141806eab831a341f686e111da3c2443385570aa2450c6da8dcd1c9e11b4adfc14f1a7156e623295b8ab7b139ca9b55bb82720e02adcc7c11b8d56d603f89251b921394352517d80fa45f2ad9c07d00fe36fc6e484df1cdd56b6adb82f50d26136c11684331ba21a9449295ad08d237340ab814f1b7236d406b819b06ca447aad6cdd10e2e56dc34984db2b5a035c6dc81571b9a1dbc36d88a710aa4444ad955ad9ba21c5c17a95b72b6a56b2adbc2691ba156d634984db22864584ad9c4430026427aad8c0db05ea099c233924ea6b712dc9ad559181ae067cac753c5896e37123ecc305278a563c06b8db90e4a1f629e2c7170d1e09a417395911b6e06640d093c4ab5f052c6da5591ab2236fc88e8807109a1c2c36f86e11b92170c857559189d206fc02f8e6f076203946dc819b06c636d264ec09d0d1e09a488e8807109a1c2436f86e11b92327485753c5ab2236d2959c7170d1e09a4173805b03aa002c009800503b636fc18082b9057e0b041d8830d1b6e206c8a1915d1c9e01b46e38d392566373c26e81a52af14ace032830109d206fc8fb8e6f1b9603942689397033236e2384c7170d1e09a41738e650e12132426d84d109ba135c3bd8dc71b96373c6e481bf2566076c6df83012b5e08f41ad83e2a5670ff46e787170d1e09a4173822d0472201c45686db2b6234e440890692a7215bc9e28dcd0a8a198c61592b2ab6344443d49506ab5f4584ad6c81b061d563e38b868f04d20b9cabc807d00f6002c6df8db7215608e41d883010582201c15d884d0dbe1c2aabcc2e721e209740ed8dbb238e36fa8fac68f022255e264ec269032e02ac64e84eb20f23a446dc8199033e56b283cc3fd09ca019438b868f04d20b9c7378dbf03b644748558803100e4444161909d109a1ea46dd870b0dbe4b8425b8dc507e634e4408958f214215342938db5290a0d94079812c993b1c5c34780ab032e0b9c6e582cd1b8e019427283fd20f256bc6e18c9d1cde36fc88e880710ea21348fa870b095a1b7c25255af8356068cad6cdcf0b8636da83cc3fd09ca1c5c83c84ab095a1b7c27d8e65111621ca64ecdcb059a371c18287270e2e) (q (ReplayFast.packedGroup 6 0x19ce17b8dd28c73154c6dc80d903361fc421cc639039507b60048128838f0d842a98db90336071c6de81d704be0bcc11b8095100636dc84e8847025e0f242a685570ef6373c0dc863d2859071e1b085531b720ef40fa81270ce6371486e825b051237040e384390e7607b4a278359153e2b5c16181fd1b7e2c9417f87cb0571071e06b819b058248bc40e87f1039617740e344399ba2096c1b0932108722c9458c86c30d8e420c1cb8833103910e606b825b06c20ef40cd8127049210e46df905f07360cf42048381108a211c3ae8831103a0e5c84186b524462e9221cc05d058643b45528439155919ce1b083bd024e202ca27840703ea3744342845f0ce62e8a405cb1908be374236ac3611b69154e36d86d5051237041438dbb0aa6371c6228dc302ae37340a58db506c21c262aa90a88dab37442a98dc70e12055c6e684690db631146e186d5029636d41b08a2c8dab0d6c2a98dc71ba2055c6e686d51b9643746e283e908d21b6c6228dc3029636d40d395850fbe217c7278dd28aa7154c384c25b1ba2039413c86ff86ba36ea2a9c14b0db631146e18dd11b6a154c6e7815709d2373437f836111d11bfe36d805f01ca06cc0628dd323be37041718c451b8620c440d882d223242940d981a706c20f2471d812f0ef6372c2a686410c59154e36d8c451b8636d40d38dd305ee1dfc2a986ff105a0d8485283c88aa736d4405868b0db631146e18dd30efe17940d380e502ae37342a98709109622247718dcb266e41a2425c6db1e4636fc6e984dd188a370c3bf8dd11116212c27084e51b96372438a8e709097222c42486db1e4636fc03e8dd309ba31146e1877f05ee069c02c8dd101ca561c8ef82551b820d6c38b90310e1a39c414d8dc9272e0ff48348dca8dff1b6c6228dc31ba20a246e083610dfe23a46e6480b8db631146e18db5034e37446e982f70efe137440582891b820d8438b83c910961c3a405cdd309ba1b6c6228dc30efe0bdc2f28db5034e37440ab8dcd0aa61c2440584e11b961c54ac9480b89ba1b6c6228dc30efe0bdc6e880e500be477ca4a8dc10e2e1c3c45d88871dc6372c86e835d2aca1a24512470982ae1b6c62280bf2b0e094c128869f0f22519453b46dbab5e096c6de8dd100be374c34788a702ae011c6e6814b1b6a0d9436d961108f611a44018dcb1b8e427483990bd09c20fd43b293670a9a1ce439d812d01e647ca36dcdd1114e055c6e6876f1b7a052c6da83652b5e011c6e9868f04b61c246dd81d72146201c456920d0db61b646e387130e2a19bc1fa8dcb085a20447ad880a8e13055c6e68dd11b7a374c34782f52b5e096c1458dc10e2e1c22453cdd11b7a374c34782f52b5e096c6e295c902ae373423a94cb05163704384c76f0db6229c88888631bbe08e48e18dc325661b7c38455c99b8a37446de868f2b5e096c38b8dc1051636ecab290a3100e22b4ae484750ede1b62ad7cdbd1ba656bc6e08dd10d1e0bd40ab814b1b9a36d4136876f06ca08f440388ad2c4a4374b118dcaac4b1a3c6e284750db241f4ab255af9ba21a3c17a82690e2e055c6e6814b1b6a1dbc1b2823d100e22b40c686db1b9611d486e8dc4a99736ecab294caa66f006c03b4c4581ca589403b83030362039402f825b051237046e88c45018a371c02f8dd32b5e1a3438b8dcb087a055c26f8dcf1b9a37243b784690aa24f9c99b86daac4b01140238dc52c4a096c1448dc11ba231146e383e91ba61c5cae256259ba20c0c00c8253008e37140228dbb188a559413c93731b8e117c5284c4580be03940d88303018a13846e58dd30e2a13a46e784c92c4a3704393827f01b657243b7847b0c6613fc43888a90dba0634337868b22e255941fa8047085a11547ad8c44ac4b017c07281b10606031427082890e46533a279c4f3025d588e38a818cac4336346e4513388f244c622983f51b891bfe0d382e902ae34e4069905104fa36f48988849103e0f241e1830b061e0e6c160905f1b7e01f489986ff1ba556563478dd2a387035c6dc826501b6372c04f80c700be447411e8dbf06be370c7d284e11ba656b46e34c5d9ba61c6426880db0d160b8c061854d238636d402c81a7239636f417f869d1b7e3c2c445870b0e1e1b843bf8dc91b9e317473351cb834e01641b58ead228a456c8b0800f047d3ab6004800b1d59470e226959484bb01f40ed825d221236ec12d826706ba34e262ec297110215342bb8db50d16170c6db902f1b82398c03e82e318ba372c8e185e91b7140be17182fb05fa36f46e181db06d6312262ec0db1a79312611f87db205d30ae38c91ca9103374c26d84dd09ae371c6e78dc90aca3734a8a8565215e2204302861920fe31243828c2b18ba345c2cb8cc48fb336d40d48dcf01561a2c2a681db1b9a58846e182fd1b82374c3b285831ba21f6464e84811a71588617181a706d6483c11f561d8a26372ab0dc19b033a57be6da83751b854fee1ba8143020a4feaa82c0ef2bdd39860738d39006203ac6dc80ef1b96031c05a819b2c3636f4a8284cb099a39846e48dc704a60964a66825b06b615348858068aa0b031c0738d3901d636e4b0d8dbd033600c403e80b7016a54146e3961d04a6096412d835b00d243bc3d482ef2232370c097836f06ee15349c2550581d636e40738d39033601f402b80ef1b96031c23395050f52) (ReplayFast.packedGroup 6 0x72c21c8dcf0c6a37340a78db506ca575c0944439837e532c6e140959ba2026c6de826f087203446dc81af035a06c46da8db71b860dac4a380950fba427400290f70f5e4834345950c887310e404d8dbd04de065c3fe8dc70d2211b4a6482f31b8646d4878d10100e11ff63fe8dc900fe026c6de826f0872065c8788dd28ffb0ff404d8dbd04de1ff406080bf1b1a1f04850868b23e63714019847900da1ea4888911d1b7e529c8578eef0a4e05ec78782bea3e71f046c684b726fe4b847ad86632acd10e604d8dbd04de10e46e947fd813636f40cb81bd037e36d43548dc288730284056809b1b7a065c26e8dcf037a06fc8eb8dc283830afc255839b0ff9026e0e081972b4a446404d8dc1051234e421c957500ae4c246e18dcf22ba56bc6dc80d1264236d40da8db700f6374c8f984dd2289571606080b30a2556be0d786d5128d026e04d8e4781ae034c722cdb90aa634e221cc1c10376391204dd5a5223207040cb8439103620748ae87f1261234e42a982871b7236ec0e58e470136371a723d1b51b86532c7238dcea99706f40dc8db51cc60a8a723c5531b7218d46e681c72bc9026e31881c11ba256944318e472b5e1a2ca658dd3013636d40dd81bd1b86373c3bf84dd05d61c3aad7c0c1017e09640138452887310e4ac28dd0a36b065c0dd81b7037e36d473191b51b9d56963d48817261234e421c81c11ba20a246e085531b72035cac2d3971ba5532e06080b30e261c6cb0e539785d64e5a984d3091ba1526e06994e8a613070421c93091b820a146dd803112c236e40d78e44a613070406080d307e6541c6e2848108da37346e384ef1ba615b404d8db4a41b01a403780d508f211b46e591659b8a41cc6e34947835e06b44a350ed837606dc4a3d4cb1b690f0e06982e92a460f0c16082c3128d391e0e081391c8b36d404d8dd2928f36fc1cd905e83d7115c6e341c1838207ac69c81391c8d07ae0f581c1035e36e40688057037a373c0dd8dc30872065c034915d128e53446df95f7146313746e94947827207020f5c1c1017e02e401880331b7637140f0825304a21d9c1b9813f1cbd07060f581c1128e371a0e0cdd11c8e0d6c2a98db91ba636d421c81972b0e2b5c6e080d705d61c5c0e0812f061e207c3ee49479c8e0d6c2a98db91ba636d40cb84db128e2b5c6e080d705d607048b24947816639120f5cdb51a7207ac9908db483d736e40d88dc30366373c0d68db7017e07ac12982510d160d6c6e9904d09ba0bdc3ee920d1116034c87641eb9b7206c46e181ad1b6e10e40f581e91b7e0ecc1ce81cf146217744a351e7806236ea0e0c1c1024e057472381270a9a02fc8928dc70aae373c0df8dc3289e071c6dd930922e1449606080b323ce01da723c0b3017e449221cc0bf2b0a391ca4d84391b75391e72381391b69391ead28e472b09569612d80bf04a2006405980772b09391e723824d024e374456b959384fe3702723c25b016602fc72355859ba20a0c69c5575837a06cc6da9465a64236e29fbc88710b5489626d84dd09ae371c89dcdcf2a723722876d13b1b8140c62ab84468137096c04d81b121da36e204dc25b032e370c17b809b0aa60a246dc8dd11b821c5c06b8361061e206c40b9127214a41341e48db70efe519204dcdc304b634e481880010012026c03491cd8f52446415150319a72370c17b93211b7206b40d98db71b9e137481880311b760a1490680d31b8140c60d98dcf0efe13740d68e631b6e0bdc12d8059032e030405990e901a603546e08dcb1ba20d8415187dd213a21243d783cb206201bc6df839b090207a4a118dcd06364892876c1b7037e36dc6e7807b281634e48f991cd21da4fdaa05c4dd051237446e082eb0e2e035cad2901ea39b06fc6e784dd036e36dc03d8e63032e030405f8d3901a247cca0591cd1b8d551e1b08dc2aa6f01ec8905165a2ca387c03e800d1b7e11243458f22a99741346db54658372373a9fbc1e11b754e5e38b830ea66f4fdc228532183824ace0938158a41b03e403d819706c244828f9c0c1016602e417882f71b7e370c7d281bb02b1473603d8d3d0f861534019910989de3712878c05705ea1a3c83cd0f11ccb223c0029546993b01940628e6f05c60c0c17e8dbf1b7a370403e81db2b2a08e40699109100e3274426847908fe39946e28dcb0dc2372483c90668be70bd413784c909d21384272870f1b9e372c6e4847f01aa56ac2f984fea3871a342369545088d43b60d881bf1b7255d46e750a98dde54da738c0771a7137ee0dd8142988b374423284cd1b6a0d6c6228d3901aa056414180eb00e21ea442a9119209a36dc6fd81ad1b76477c78c868b239a111c6e4855709ce373a6fdcd3904f628b2622c28901ce391456bc0e705120bec12980771ba201140239373008e371402295651b76006c3458db50aa636e4b0d828905f60d6c13c815d14a211c422f8dcb1b8e2344408869d1ba615342b28ab3025e373c1b787dd1b86222c89d4a7781d637ea516c4cd006211fcaea87b310ea03546e9871509fe229e2ed84fa9113018c1b9873f235e041c827853090971c546e848459b8a0fa4ae2480b851256846e04639ac16075c11d863910051a1617a8dd2887309e46e841c7838e372c2a98db90336133406c83610c721a1489387ef08711a162a98db90336017409480090f8a)))) (q (q (ReplayFast.packedGroup 6 0x4a489389459ba61ff626882f722891fa69338dcc83db099c9e640119b7a075c6e3909f1006201c87b909d10be0044af08dbd1b8e075c84f8803213a458426d82f500b6154c6dc822f1b96035436d8dcd029e579c6da914506ca07b236dc0d51b7a371c0eb909f100e21d42a98db91096560a008c4db05ea1a4c02d85531b721124223800d00221b6c6e7822f1b96035423187c72bce373236dd1b92b3a36d231cc0d100d5151e21986a489e3201c888885f0f52110c003806e88730a2435242a19ba228b46dd423b80fa0b0c8a9422f89c603a41178dcd0c7a144c04d8dc700be02546e880c51ba61a3411d8dc123be0c5c6de86a504da290a11dc4e301d208bc6e6863d28ea144a117c4e30136371c6e88469045e37046e880e91b8e374c38b823b21ba0d746dd8275108908ee6e88dc71ba61a346e0805f01d20254062823b292a0a1c1238dbf05c236ec1618ab88477371c6e98dc12b5a36f2117c4e301d202546e391df1b7a37ac3528ba48137374404d83fd1b920fd46e2801b09d2154c6dc805f012a08bc6e584c1095e0354265847104763894af3868b0542039c8ef960923ca01dc6de82e31b7e096c8be42a19b96370438d8727183908ee6e584710aa636e46e6863b0c9e305a117c09b07fa0fd41178dcd047636d42bb85468477026c1fa83fd087208be2628938813713a42a98db900be0254a0684510a9a15942bb8dcd1b6a026c6de8dd31ba2098c1178dcb01d252d411d422f89a208ba131c09505c60bac131423b9ba2017c04a80e921ba0d74a4a91df26e65594512422f8336016406a863b0e2a11eca0c84fe81373744117809b1b9613a42a98db9012a06bc11d82e305ce098eb048dc08477503434584e908a215342bb8db5033606d46e180d522fa34f46df87e91b6d08be2a98db909d211442bb8db503361534a06868b015a37440d7836509e506d61b5920f2a1906be13182691b7641f46e0409b89d211442bb809b1ba5029687b8fee8137154c6dc8db50336565cb094095832e026c6de80951b96035405281af1a72154c6dc81b51b9e06f40df81b91b6a370c6db8e6305e60dac03d912109e247ba0dac0951b9606bc69c85531b7218dc26780d5013636f402d8197045e36d40dd81b51b8636dc179807b220908be04a8dcb099e06bc69c85531b72035431c8dc7013636f4060822f036e370c179836b05421a2c22b8d8d0a9a372403f8e1e845f026c6de81af1a7208bc1738dc120fa36ec0eb8db7012a372c2a98db90c6e133c31c8dc7032e03041b2925b04be1f743ef90f7111a08ec34584571b1a15346e485bd0bf508be6db807b1cc602546e584cf01aa026c6de819706ca44820d7c0a5012a372c09dc47f1ba1029604a8dcb014a132c6e484cf1b9e18e46e3813b2a72373209dc09b1b7a02546e580a5099e373c0df8dc3037a36d41b581b31b7206e473180d50c7647ba052c0951b9603540d78db9014a370c0dd8db5037e373c31b81b71cc6026caa78dbc814b02546e580d5027608bc69c80a5035e36e404d8dbd00b6065c17987c50fe20a846da81bd1b9e18dc0e542a1813636f404a8dcb01aa02940cb82f30c72371c1b591cb223e153412d9124814b02546e580d50c72371c04d8dbd018201fc03d80a51b9236dc1fe81b5036e36d46e191cb046b1534228422f812a372c06a809b1b7a08bc03d8001001236dc0da81b71b6a370c91c82a0845f02546e580d50276026c6de81971ba209bc8f082f31b8606ec0db8db51b6e01c43d4911924b506be04a8dcb01aa026c6de81970db606bc0d88d391b6a4a2c6e140d581aa0364722413b8d1608bc69c85531b7218e46e380951b96026c6de80c108a6115c6c683f507fe15346e484c100fe12c409d8db51a8a370c0db81bf1b6e173c6e785bd182908be34586391b8e026c6de8197018208bc2298d8d07ea37246e2807f006609ac8e4422f813636f41798235045e370c87890ec8c73026c6de86391b6a06ec6e182f3012a372c0d78db901b21ff469c8467099a25148dac26b0f29251604d960b1b791ff631c8db5029e1ff2472c45b12891ff604a8dcb0c7236d40d78db9037a373c31b8dcd0c9a118c2a8813b186518e604a8dcb099a026c6de81970ffa36e406c86390aae373c0df81b91b8636dc73182f306d654da31cc0951b961ff46dc80d9099a23946e181b71b6e34f404d8dbd05ce370404a8dcb0ffa36e426680d906f234e404d8dbd20fa36ec12f83650c71239604a8dcb0ffa36e426680d9013636f4179960b23951ff604a8dcb099a026c6de86db035a06cc0d88d391b6e373c6e180d50aae239204ac09b1b7a374413680948873154c093815c812b10e43fe8dc1012a34e404d8dbd20fa36ec90581d71b8606ec6da83650d0a08da21cc09b1b7a065c401909d108e46d46da843924b60d946e78db7036e370c17983c90efe374a8dac1bb1b8647cc8da8dcca3e70254adf51b5900620cc6e8809b1b7a0d7c47447fd812a34e42a98db901ae374404d8dbd04d2065c06080b3236a144c31887fd23e648346e181cb0fde20c41af8ddf0d6a0e5a906c6310aa636e406b809b1b7a06ec0db8db51cc6553a8f9c5531b72035c0cb88030fe2072a8dac7130ffb026c6de80951a72374413487fc928f0c1414747fd8aa636e406b809b1b7a0b9c0cb830f1036207489391610fe2) (q (ReplayFast.packedGroup 6 0x2a415f81a50332373c6dc84e909c6154c6e98dc71b9634e434995cb23690afe26480b702e2370c2198dbd00b6040c6db807b01521f1c8a290f71116450c6e983cb09ca137c6e38dcb0d26123c009909f04b656dc6e082bf0dbe46b438542bf80460e9415f448f8992110c46084632bbe34e21e5c1031b6e01ec05484c9086636f402d87c5222a374c8a2914301e6008c6e483cb057e0e6c8198dcf09d2371c34983ed2b3e110a1e5cdc91ba6132403d80a900b61f24435914522861f1c44586df0ff60f2c2de8dcf09d2138c6e38dcb0d260fb4385844309ea122a1e5c4c9004a005c247848d07d612b42158dc484d30254134826f1b82582469c41c58b9212aa0b8c1031b6e068c2198dbd015203cc00e8023012a374c1e580c701aa03146e584e109c6137c6e38dcf1b921a4c3bf85bd0e0a15446e68171117621a4a6188ed0dbe43fc6df417181aa372c2718dcf09be37242de80a1222a221c0b885ff038a215e0a68db88e0b3bfc9fb88e68797374c0818db7034610cc6de805b00f602a438288570f8e1f148a290f7110e450c1e5854d162a371c34984490026478a58ac54d020636dc0d180250aee15b46e78dcd0efe3b8c0b58dca8797040c6db807b0152068c2198dbd00b6215c3e3888b21ee009458a8dcf07961a4c22a8dc687971dfc2198dbd0152008ca6186df21fe36fc7f7835b07952c562198dbd00b6040c6db807b0152068c42b87c721ee00942f68dc70d260d7c4bd92352b6e09ac6dd8dc120fa34e242bc1050206137426d84d71b9e371c6e490b129991c166e984331b7a016c08180250d161c143b2875f0ece0f2c42b84d109b6372c4088dc690af1b7c3458dd31b6e068c03d80a90f8e1f1444587f10e221dfc6e795290346007404a80c50c5a18c40e881cb1b710f2e0818db7086636f408280a9004643fc6df835f07951c163458dd3020636dc0d183bd086636f402d807b020e041405480f3004a005c011873f0cc6196c87f8dbf0766076c1ce8705053a0a9416086e11b92203c3e2917d222a096c0ba82250b6e36ec84981f91b9e1e443bf8b92901f0414081802509ba134426d8dcf1b96371c85888108e0b01ec05480f3101e451c88a919b02ea136c26b85b71b8e42bc6e443cb83460ef402d807b052e0e747f783b3162a200c8b08847228a1c141e54433826a10ca3cec4db04b6202c69c84670f3a19ce3468dd08867041c082802304b210cc6e384398d3a1a7c39f4433804609646e9868b04a2040c6db80a9086643b421c8d3910ae43c40d28dcf09ce138c6e48dcb0ce6569a42bc4db01e6008c06a8dcb09be138c6e48dcf1ba20fb42de846d0886570442b8dbf221e2194819848f0736585a878c4391a72374c26d825b0d1601ec87844399ba6136c02e843304b601ec2a984391b7237046e8819901ae1f1c40f9396a1db008c6e98251003a025406290ed1a72202c0748dcaa1db007404a80c5018e008c12c8dd309b6094412d868b020636dc03d80a921da43c6acd879ca1db007404a80c5034a06646e78db91d223b34ad340a98152374a17bcdcb01de03a46e08d3908da541a056d59b00e102a60548dc721da43c4056809f05c6008c1758dc105ee37241f683ef04a60a2469c8dd10d1a47c2339cdc704b20944871868b04b610e46dd8d392bb6374217bc2f71b8602a487690f105c6008c04a867304b255841f14673a1da0bc46df86eb05d6370417b8dc3015243c404f82e300460d6c1a0837506ee1cfc6da810b1b6e1a841298f1904b60a246dd8d390062461a054cdd305ee370c171801d012a02a46e484e5018a43b48788025002e008c17882eb04c636fc6e086eb1dae19cc12c82510d3e0c6415b928927f60562339c0a91b92139487682f11b7e1bac0128341266d02a687690f10152027c17180f3004612148f9835b0ce6370c1ba91e71b6a374c17882eb1b7e37047628dbb07de094c56b825b1a7200c48d98128a3cf0e6c8f9835b21e202a407983751b6a479c69c81290fae443c90784e91ba6373c17890331b7e0ec46db520f84c6374a906c01d01d247ea8f3d1f321e20dd41a0802523ce372cb0f84e11b7e0ec4086852b08a1479e05491f321e20dd46da835b01e604a484e87af076a12146e990ed002e008c17887fb1b7e0abc55c822923cd47ce24290ed21e20b8c01183ef04b147866e790331b9143b68788dd305e236fc92e82f721d946ee21a8db4a24b0edc73a83b2a1e31a146de50ed874a370a733c7891cc71ccc37645f38d1e0bd41378239100e21d442685f29c8b1b846df4deb8cce37ac3b38d249bd7199c011809502863f643b290db0d4521b63338027004602544368db502863f64227876521b64d9a436c4d101aa199c345802700b237ac7228dbd05f607a4121869f0f7636fc6e8807d05e21c543e3888f111621b438586df0dc237242728e67094a149c25695b909f539166f580d503aa025417a8e4500fa01fc6df8dc905f2078c2728dbb2c1234e4130823922221ea48dd4e4585ea016426880d503aa45148b08365047d37ae00f81a90336069c6e78db91b8613a476b4c4985ea155c3498c489a8b016402d95e31b69307626884db1b9623446e347bf8f5e1fc40d387bf0bba072a512c1a700b203545128ab90f52457488c81290012251255cc0d5027704ec0354a25834e016406a80010006) (ReplayFast.packedGroup 6 0x36d400b802300ee02d4128813a825704b40828db52a8e04ac69c84c9047e009400e809509da39bc4408dd310225852276c0e90136372c2678dce825704ac264812d06b6008c04a84ed016a3744140826f1b82477c6de44ed84b609446de823584de3742095c12b014201c46e98dd1244a13b2095c025099203cc05581051b6a1ea488c82350255180e0828db5003a0254301423f804a08fc22946038fca03bc6e191df06d636f22a3c7191ba50afe01980d5213613ec6e484ad1fe508fe096835b020a36d401180c304b204ee1b28dbc825b04b42748dcf020a36d426481a909c2372c06a80f3015213946e4807f224104b60828db50152009400b809508a2114c2a6868b047e372c0968d390aa648340748db900ee066c12d824709e636f2096c13b1b820094228852b0a9a114c0828db501e604b42b28dcf035204c484e8e470d1604146da80a92a0236f421c81091ba636dc26e8d3c825b04ec6e08e47004a11446e6812d213a1ebc6e884812a0d04ee11f8dcb004a114c228801d012a04ec07791e5110108fe01284530d16114405480d50a8e373c2b28dcd013634e4301812d08fa37043ee909d057e43dc3d78dbd00d6001411f4603804a11442a38dcf0aca3734096909d08fa1ebc219454781aa0094229868b08a214ac2a681051b6a02a407981a9099e456c03d8ead1b6e36f408484388867391ca838dd0857f025409d82fb057d04b60828db501e61534096411184de044488f413b820a36d4079802502760bec17e82f91b7a370c6df845108a615343458f6306e31f6c7f7413b820a36d405480f3003a025406288d12c12031c0758dcb1a7236e40cd81292242427400087af02750afe60e8dd28383041436a417189d213946e785bd1b9104166e98171020a370417e82f905f6370c6df8dbd03821ffc15f868b06be3fba15fc1c10ffe05c40828dc105f636f417e8dc305f236fc15f8dc706be237a15fc171018648aa0e0c1031b6e05c40828dc105fa370c17c8dbf073a0bec6de81db0382030c05480f3004a451c88782a502ea1b7c37085b709563722082c1710186041c082802500460afc6de83711b8e10cc21c922702820952219c3711b8e0afc6de817101860094123845286e30dc469c827d00ae040c6db8e47038201ec05484db0f8e207c72393971ba10dc60818db702e20afc6de83031b860bfc6df839d020a0ecc05a80171c4e391c7288dbb050e28ba15fc171016a005c15f825b04ce39c215fce47038205c406181031b6e01ec0548025057e373c26e84331a7256b46e383711c8e45f46df830112f6370a219c1c100b6040c6db807b01521f1c87b84331b8e399484f443382e2030c21944ed89023732247c033226110ce012813708a10afe01282bf09a2136c6e584ed1b8d0afe72381c1057e370c0e081031b6e01ec0b880c3004a49e46e3869312f50afe723958f1ba107060b880c3016a040c6db80a9003a02740558199034636e46e185531dae0c0c6e98d391b8236f413381c11b8e493c23595dc8383025464e8dd082e3040c6db8025057e151c6e38171034a49e46e74171803a025415f80c5038236e47488dd314ee3704268848f018e05c46e184331b7a040c6db807b0e0a55e20e0cdd3101e0702276c577102107060818db703321c142768dc91ba6123c00e8095057e031406384331b7a016c03d80a901e6009401187c50f8e4454445860322fa1c446df86df03811c162a38dc7057e00941b84603820636dc0cc82bf0a8e371c012877b06e210cc6de805b020636dc03d80a9003a025415f80c5018e1f1c44587c5222a151c6e384ed1b92374c24781711b8603cc012911f06b60f941cd81750b6e12ac36f870b2b1a37422a3cdd3091e007404a82bf018a031c2198dbd020636dc054869309b6151a276cdd3091e007404a82bf018a031c2198dbd020636dc05484d709da371c34985478c0636e40cc85468c07031c2a98e910b9f572c9278d3889db0afc012845109da1dec6e984d7003a025415f80c5018e10cc6de805b020636dc03d8105015215348588dcf034a16f43e288870c0513b66e984d7003a025415f80c5018e05c46e184331b7a016c0818db700f6041405480f30b9e371c276814121620f946e7839b034a443481944ed8b9e371c6e984d7090a123c00e8095057e031406381711b8610cc6de81031b6e041c05480f3004a489c34584ed24b2373a2e7cdd3086636f4349848f003a025415f80c5018e10cc6de81031b6e02a42698547033236e42a98e912b961e5469c4547ab3e5322276c05b00f6069488f87c506b644541f2839b2065123e15f84331b7a09a46e842bf886636f41e584331b7a151c15f8dbf099205c46e181031b6e02542478dc709d213946e78dc91ba6069437084ec891f173c6e584331b7a151c15f8dbf1ba6076c26481031b6e02a484f8693100e45f442f81a5091e373c1f684e71b91173e2a382bf1b7e13242198dbd020636dc05484e109c6371c6e98dcf0d2606948be4547886636f40818db7020e03546e58dd309c2138c26f8dc71b9e173c6e486930b7a0f2c3828d3901a236e40a68dcd08d6151c61e47059b6e03546e584df1b92138c6e785bd09c2374c35285531b72035c6e08dbd01aa372c2708dc70d2629f414580111b750f2eadb8dc104d6566469c42bf899210cc6de81031b6e))) (q (ReplayFast.packedGroup 6 0x3c246e186e1060236fa11fc0c30476042c6e781051b6a03cc04e80d51c8e372c6e0860305f204c46e98dbf0fae2194150423b800e36f40858dcf0256371c0828db5012a15342aa8dcd0476035472381c11b963704061863d0c060be43138dd31b7e1a4c7f79141054108ee0958dc7020a36d42aa8dcd000e36f40858dcf025a36dc054801d0476066c6dc85531a72374c11f843d1b96572c135924e847f18fc05a921c847704146da80071b7a0d942a68dd3047604146da80a901e644840958dc7000e36f4349810b1b9e04b46db8025003a025403e807f124a36fc6e484e70b8612ac06293b30dd64aaa11dc0071b7a042c6e7812d1b6e04ac6e38025012a030c11d807d00fe36fc6e485c30956374c31786eb0d264aac492423b820a08fc6da40078216373c00382ff1b7e374c03e80a905f6370472381051b6a01641818dc3034e1f2443582a1111e1fac06180f3012a08ec6dc8a9b034e1534313863103950a860968db70256371c2db85c311da372211dc00705fe36fc03e80a905f6370472381051b6a01641818dc3034e1f244358dd30186042c6e7812d1b6e04ac6e3823b0a9a15546e6863f06e2422c6e485b711d908ee00382fb1b82391c0828db50606370c0d382ff1b7e01f41b540079ba6001c11d810b1b9e07040958dc7020a36d4079802305ee34e423382a10d16111c42d885f213a1ecc27695d304a113b60958dc708ce10d612d807085430bdc69c812b1b8e008c129825b2b4e3c6415040078476001c69c8dd305ef04ac6e381050046202c1288dd115ae0b346e040078256371c0828db50aaa37342a6823b0216373c0e0812d1b6e02a4079802305ee001c0cd8db90c7e0dc46e48dd3047604ac6e38105004610d412c8253188a569a21ac12b1b8e0fb40858dcf03821a2caff437189ce553217bc12b1b8e119c0858dcf025a36dc012809500fe00046e4806b09ce170c25187b30c4e12b443a863109f1001e02c91210f921f0c1ad885f000e096434588c08477042c6e781c1025a36dc0958dc7020a36d402c80a9003a02546e5843d09c636e4062819b01d234e411d854d0aaa373431e86270b86372403f888f0f520bdc6e8423b8216373c0968db70256371c0828db5015203cc54d885900fe11846e48dc50b86419a0e0c01d012a031c06a80c509c6372a085c12b1b8e04146da80230aae08ec6de81c10606042c1ad825104b6374c1b88e471b82438c1448dbb1ba234e401891c286e304b46db85e50382042c1ad8023047636f41818259027636fc03e81051b6a06a40958dc70aae0dae05480f3153504ee7e387a2821708ec6de81c1060604146da81a90256371c2ab812d1b6e042c08480a901e6008c93187df10be04ec8ad807d00fe00346df8dc908920ec4345925d04b21bac1bb873e827704ac09d8dc6838308ec6de812b1b8e370c0e0836b1c8e370417d813b9ba619cc09d436b9b8604ac6e380f3020a36d40e092630fbe217c893823b1b7a06a42ab812d1b6e042402c80a90046456cafb800d1b7e112417f868b04b2374c1c088cb0ec61dfc49e423b847610d46e0812b1b8e374c349836b020a36d40d48557015203cc09d8ead22b50dae0958dc7020a36d407982f905fa36fc6e1836b06e2498a21acdd31c8e04146da81a90256371c2ab80a90d2656dc1f2c79b298e1122096cdd3025a36f40828db5034204ac6e380a90d26136c21a869f1b82391cad683e51a720dac2768dc28d3f10d4061812b1b8e04b46de8693020a36d40d080f3012a0be417e8dbf1b86076c817839d06d631242a6855511be0f946e78dcd0ffe03548878dcb23ba05d221ac12b1b8e04b46de8693020a36d421a8365027510d60828db5025a36f41b283e4827704ac6e381051b6a03cc00e8095018e03540628dcb09c6137c6e784351b9104b60958dc7020a36d4079801d00460254096813b018e03547238dcb1b820bec8ef91f904b2137c6e98dcf06b637246e8868d086904ee34f81051b6a1c14181813b1b851c166e9807b020a36d40d080a900b20594096869f0f8a42740958dc701e6008c04a825904a60d6c1a0879d22b6498c0868dcb0a9a15546e7852f1b9a1b56271863d0c4d1a7e095943e87cb04ac6e384db020a36d403d81a1047f03cc0549120825b05940958105025904ee0d0807b00b202a407987c5213a0704094412da8c61b943508739021904ae096812b0382370a095c1051b6a0164095823f0e0a36f436a8db7034202a403d87db0f8e222c8cd910f1ba2374c09d82470d3e1a74345812d06b603cc0128017003a008c04a958d07ca0e6c1a29289087214bc0ba870f0e1605c436f90af0ef618bc8f047db827608fc3828dbd048e007404a80c701aa0314388c4e11b950f961f2877b0f121c3c274884d018a031c3e446d58212042c21c423b820a0d946da413b825a04146da823b027513b617e83011b8236fc723826722f908ee11d8d39025604b41ad81051b6a0164011881529a209446e98dd11b8236fc18187171c8e0a046e181a71e16207ca6a423b825a04146da9547020a36d42a98db9033604ac11f812d06b60164054809509da096c36a920d1b9603543828dbd050e0a246e98dbb1b82212c04d823b21d636fc03d94971b6d1c160828db506ca04b236ac68b016a0bf412383011b8236f46df8e4704b913b6096835b020a) (q (ReplayFast.packedGroup 6 0x37442a98db90336029c6e384cd08ca5422053c3950aa636e40cd82e700b6374438d8e4704b6029c2048dcd2356132c267913a8813029c2a98db903360b9c02d8dd10e36391c23d907b0277026c6e740a78aa636e40cd82e700b6391c6e8807f014e002c6e483fd09ca04ec6e6847b2b9e21c4a0c91610a9a493411c413b80fe372403d8db700fa36fc05385531b72066c1738e472a721f046c6854d0d163ab48e5835b0276370a1cac5531b72066c6e880950c6218dc31d8dcf1b9a0e5403f807b014e37246db84e70b86189c2a685652332371a1cac5531b7218dc6e7819b05ce016c6e8871b1c8e096c04d830f1b8e1e7c40b43799c8e072a1b8c5531b72067c1b5c22f1b9d0cae2a98db90c76577a17bc4cd08b648b2167cdc72b42374a151c19f1b710a866e0871b09d6391c2728dd30e4e372415081e103d236ec6df82751d150a862728dc900fe13a46e78dd30e36132412c825304b60a8449490ea84df11fc13742a1835206acaf7426f80ae01fc17584c918564724258802b07ea426211dc23b1b9e133c06a8f191b7600c413484e51ba637246e8847f04f61c54036909b0f521ecc6e2911910ea0fd427f86331b9a11542a6856d0ac215ac6da90db035209641ad812e847713a41348e251b9a11f4274806300ae02546e0826f244e15dc6da843322ba0a84062823b1ba10a8606a830305fe370c6df8dd3034e01f43fe426f9c4a373423e80d507ce0fd41fe8dc51b92132c137825b1e4636fc6e9871910dd09be1fa8dc500660ff46e48e251b9a11f42a3909a84d3025411f91de84c30e6c204423f9e3236ec01880eb1b7203bc6e58067018e001c11f92410f5a096c6df80691ba2374c73087b308fe212c6da8875212a08cc6e7423f9ba203bc6e580eb1b72586c1ad8f191b76015c0638007012a09ec23f80710f524574852823f1b6a0dd46e195fb128908fe06380ef1b9611fc78c8dbb04f601c43d4911901d636e41ad80311cc241346df8db70f7e3c8c0f48dc306320caa11dcdc1050208ec3d7883300ce02d425a835b11d108ee06381ff1b763c64a838dc083ff00c4063863900da36e413980eb1b8107061338e4723890636ae78dd0830f3714019847d04ce151c84d9620826336d40d391d6825b11ac23b91648217197434340d193ee34e2050c06101a236e40338e471b8203546e580a1013e025408288d123f2042c6e98dc71b9e2174346846d21ee22ac09681311b9a0a0c3b791c30db200ac00280310cde08e46dd8dbd03c20a1449d413181a2215a096c5512bb904ae7238dc101aa372c04a8067020a23446e3846d0142027c6da812b0aae373c8fc8063050636f4348836509e208f2095cdb51c8e370406a8dcb012a019c08288d11b8e11b4050809d013e04ac6e791f909c6018c6de82690d22583cb068442825736d47238dc101aa372c04a8067020a23446e3846d014204ac085903100c61a446de412b88da216c42f909d0f6646e400195c2820b34e47238dc101420bec17c8dd31b7a36fc347826f223a04146e3846d09e1041669c8e471b820bec6de826f1ba61a3c17c8dbf223a44443d48807115a200c41982fd1b8603446dc80d51b9604b40a68dcd06be04143b78481072a1b6403783490cde07fc01580331b76089c0958dc4825b36d47238dc105f636f41378dd30d1e0be46df911d22221ea4401909d05fa370c06a8dcb013a06d4151854d000601bc23c90bd1b89041669c80d11b7204141488dbd06be391c6e080d51b96028412d80611ba61a3c6ef8803100e4444419885f115a1ea40858313029a37343b7848100de0e5436c84f1005600cc1a4866f1b8e3714114812b9bd641ca085c095018e03546e58e471b82374c46880c51b8e137c05283ed1b9104167238dc101aa372c063825b012a0bec142828923be23446dd8d3909be374c6e380311b9211b41f69545014903ce17d80f31b8e094c345809507d211840198dd3183a110c42f87b32c0a01ba079c2fb04a20dd46da836f04a61d9c1ad868b00c6001c04a802f0872374c6e88ad7183a563469c88d100520a0c6e5802b01aa11fc55c91870f621ecc6db88ab10ea063436b84fb1b9a19bc25680f31b8a12bc27285c5094503ce29f84268153061c6db40a588da393a00ec0950f62207c8ef8dc11ba6391c1409396800f04ac6e391b11ba6042c6e780a5038208ec0968db70256371c0828db5015203cc00e8095026237049038dcb000e36e40cd83791a7258242738dc900fe2a6a003c23f04b602940858dcf003a04b46db81311b82481c6e5823b000e36f4054812b1b8e1a4c2a98ecd01d6572c69c84e7283a0ca477982611b921c4c42e8dbb11160b3c722870a847f02940858dcf003a04b46db81311b82481c6e5812b1b8e001c6de8693038208ec0828db501520f940cd8db90aa6173a098c12b1b8e001c6de86930216373c05281c1047604146da80a9003a56dc1f2819b1b72154c21e8d392b62372a052c23b000e36f40958dc7020a36d4054823f014a374c34991cb1b860bf41808dc11b7e56dcad0911d1b96201c42f8eff2b1637248338dc4814b030c11d80071b7a042c6e7812b1b8e04146da80f3013a03547238dcb1b82180c17c81311ba636fc3ee8693014908fe6e9823f025a36dc0858dcf0b8637242db823b000e36f40958dc7020a36d405486932396) (ReplayFast.packedGroup 6 0x1a9409591e5018a36fc08282fd00fa44746e1916122221ea403880111a7211e42408dc51b9a491c9128ee71b9d01be0508dd3002234e404a91df035e371c372846d01aa372c26f84e31b92373c1f680a510be1ecc05390e31b7600c403740a7802234e41f680a510be1ecc2368767014e01ba06ac0111a7211b400380d5038e36ec87181e10ece397c6e282f70066217c3d995d4835f132417d8007012a234427484e50896372c6e78dc9035e00ac84c824d10d906be03f80111a720bec04a88d11b9611fc38a80d500ae575484d87b10f6645746e288ab10ea1b5c84a84ff09f619bc6dc8633095a109c6e6853f087205346da81a923921ff41788dc31b7e0dbc1d683da8143004469c8095035e36f413482fb1e3236ec05081c71b8e234411d8dca845f436c12941c7802234e401885391b92137c5168dca835f374c0088d39012a0bd409591e5018a36fc082911d22221ea40d78dc709b604520d7c0111a7244cc0088d39091e01b2095c2f5002234e404a80c30992028408a8dc711a213a42728dcb1b9e372438a847f2b5617cc0d281ab03b636dc6e18dbf07623b140eb8dba822b11b43ca40a1802234e4050812a814f004469c8007000600cc0188dc51b76438c0f08e5f06b60dcc8dd40118022374a04dd3fb1b850176b0c8db4802300446e8805d0d161a3c3468dbd1b8e029c6dd9171016a026a053cdd100ba1a346e3868f1b7a1a2c00880a7016a288c12940a79ba2004402e868b0d1a371c347809b1b79027e161830c813701dc725958080bb026c6e58dd100ba371c00890dd1b8a117c00890dd01d237441ae8dbb2aca09e4528937314a5026e02e8dc71ba20b346e080e70e2a004483e95771b7609e4422405d8022374402e80b709c213946e58dc90136370404f907d2aee371426084b126e655942388c18813f01746e8809b1b82027c00881af1c9636f204fc5531b7213a46e784e11b9618dc008809f0c962a1204fc4e51b9213846e580b70022374483e95772aca1304258937314b9026e02e84e51b9201fc2a98db909d2373c0cf84e11b9618dc6e8871501aa132405b8011060a0bac393809b120213f4abb84b0813702dc0088dd104ea1bfa02ecdd100ba564c02e8dd1012a039c8ef81af1b79017604a805d1b7a026c6e080e723bd026e008805d1b7a561c2a98db90136373c04f8dc3033a08bc6e584d11ba21c5c18280111b961c9c481890121d5027e6e88717060a00442a98db9060647dc1288dcb0e4e586c6a284d1013d026e6e88717060a098c00885531b72017c04a84dd033e026c6e18303018a09440748d451b961c9c04fc90321d5026e26e877f21061c3c431881680bb374413185531b72026c6e7819f013e370c0538dc11c8e1c5c02e9082814f026c6e7809f1b861dfc2a98db9033e1374131805f012a039c8f28dbf223a45f4401880701aa221c4268dcb0e1e530c38986e10a26372431881152bd5027e26e8dd10aa636e404a95911b820bf4b04405d80b6017c003881b102e45843cb8239214637240ea8dbb07fa011401440119ba2025412d805d1b820a2c1448dbb1b7a029c04f809d01aa372c6e9868f2146200c423801111a20bf46e1835f07921dfc1b5401184b601746e0828b1b760a240088dd2814f01746e082891b7a1a146e98dd1012a01746e080a72c1213241448dbd00b60a2c6dd825b0aa636e434790a322c2071c8a2819f1b9e138caf384e91b961b6c6e641c79ba236f434795b4814f01746e082891b7a096c6e885531b720b8c17e82f91ba6370c6df868f033a45f426884dd06d6372a02ec25b1ba2017c04a8e47014e372c074805d09c203141718dd3038e0a1c6de805b0d1e0dc404d93971b9e206c40f84dd22c21e643e341c79ba2374c38b805f014e372c074809500ba138406282e31c8e0c1412d8dbb038e36f4a4a82471b7e0b841b8807d0586059c48291530e062ab20e3cdd10e2e0b8c72385531b721a3c0eb823921564584161881b1b7e420c1808dc2827709840bf405d9ba601740538dcb04b637442a98db90e2e0bac1178dcf033e1024a81837880bb371c09d863100b904ee6e881278d1a374a02ecdc7024e36d40538dcb01d2096c02f80950276017403e807f124a36fc6e484df292a1a9209dc4d906d501762a98db90276370c02e8e471ba257f440b9584827701740748e471ba2154c6dc805f012a56cc6e9868d0e2e0bac26d84091032205c4328863111e1c3c0cf81990ef6373c6db906b09c6250c2db8e6f1b9223b46df41279c8e04ec6e18361024e0a1c6dd81c70e123732093cdc306c2154c6dc819b024e096c6e88dbd06fa1a44486897b036a10dc58c413b814e372c09d8dbd2b5a374a09dc09500be03a4ad9825b0aa636e418191f71b9e502c6e940a784b6154c6dc80a71b6a066c1678dd11c8e154c6dc813b03961fcc40f95848277154c6dc86370275029e19585531b72029c6de82871b76374438d8e4704b6053c6e6847b0ede10cc6e3958310e221cc41888a9103e0e6436e81fd062110ce6e88dcd08f613ac2a98db90136373c32684cf033e24cc4988395a1d6374a053cdd10e36096c2a98db9000e025417380a71b6a0cac1ca8dc70812208443a814f1b9a11ecae790951b9e15dcaf681428813391c187439585ce133423286912b9e21c48a191612029029e1738e4704b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a46e5800b001e13a46e78dd3033e06a46dc8db5029a373423e86332b11003e04f8dc7002234e400e8dbd0016003c6da81a71b8602540328e6f1b7e01743d491110225003e00780a91b96029404f8dc700de00746de82e7002234e41338007012a050c1ad805d0f52444411b823d000a1a2ca66859f1b92371406a8dd280bb003c0548dcb013e371c0088d3900de00746de826701564422007c0a91b96027c6e38065002234e4037801d1b7a099c7238095001e370c7378dbf00ba1a2c88e91110f5204542b687e8822b00746de8095013e371c032800f1b8639bc6df805d001636d40d48dcf0ade15943ec80c480bb002c0548dcb013e371c0088d3900de00746de805d1b6a06a46e785651b9a18a40c3405d8152372c052809f1b8e00746de806f002234e42b685771b9a373c23e8633038221c40c6400f8016027c6e381a703560172005c0a91b96029404f8dc700ca01bc00e8dbd05ce004469c82671c8e025408a8dbf001e37140198473015647243d4807f001644446e4823709ca39bc1af8dc2801f04546df80a91b96029404f8dc700ca01bc00e8dbd05ce004469c8e4700ae02541fa800f228a01fc6e484e51cde03146e1812b18ba1f02095c09f1b8e01fc6e484e50c51003e08a8dbf0152372c04f8dc700ca01bc04a800f08a639bc062845118ba370a007d161013e371c2728dc900fe003c22a868b0255003e0088d3900ae01bc72380a5003a36f4173809f1b8e13946e4807f2336443c13380c3022a36fc04a81311b8605b43bd83e30fc60d6c1cd83b1046e36dc007817102e905b62a6806f003a36f41738e47002234e402b80a5013e371c2728dc900fe1f24426888d04ce02a46e58dd30e32454c16084e91b9e030c08a8dbf1dc61c346e686df0ac215aca96413180de00746de82e71c8e004469c8057013e371c2728dc909d2373c77588170152372c6e98719222d04560548dcb014a01bc00e8dbd002234e4133805700fa0e52055c03308e65752054c09f1b8e004469c806f003a36f41338e4701521a2c8398dc5006602ac7da88668157027c6e384e101521a2c22983e71ed202ac6e48dd3012a019409881151cde36fc37080a5000e412424585b7095a49cc0b68dcf034a06046db416d8aee19046f64167833636e2054c0ab1b92374c04f8dc709c202540328131022a39bc6df86e1003a36f40ed80a500de0b9c0088d3904ce001c88e87ff100e451c432884d054a1c2c1cd87130a2212b424685b702da02a2098c0ab1b9201fc095806f003a36f41738e470156372403f80111a72015c052809f1b8e099c34590731b8a00cc874412b814a01bc00e8dbd05ce004469c82671c8e015c83c41159b86138404a81a7035606746da8dcf1b7203742bb86411ee618b2055c09f1b8e3634345801d013e371c0378dd30156370c0528dbd05ce004469c82671c8e1f042a691cb1b6a15b42bb8dcd1b9e06ac6e8848123e902ae04f8dc707fa13840528065002234e4037801d1b7a099c72380951cde36fc4088d8d0d1604ac88e825d1b8a444401987a903da11dc6e6856d2a7236d40d48dce814b027c6e380a51ba6135cb1040a5812a027c6e380651ba6135c6e484c900de00746de82e71c8e004469c8267014a04c46e18e6f11021f02052c09f1b8e001c04a95f5028615dc5188dce813f001c04a81150156029404f854d2bea050a08ac01d1b7a582c0088d3900de099c1738e4701a304546e8409f81a2134c26c8dc9013e373a068c06f003a36f417380111a72099c723960b07c9027e04f8dcb09c6004469c80d108c2581c9e2850e81a301bc00e8dbd05ce004469c82671c8e493c6e940a580de00746de801101a1027e037801d1b7a004469c806dab62374a00ec06f1ba6027c6e5801d2b42371a00ec0a51ba601bc04f8dcb0e320bfc6df82e31c8e0c140088d391ba21c9c140847f14ae01b41238dbb1b1a0072036c03104e60b0c8db806c813f029417f8dbf1ba601bc72380111a7237441408717035e36ec0b3809f0dbe1b8440d8dc922ba4d6c1f98dc4835f01bc0528dd31ba21c5c0088d3905020bfc6df8063000e078400e81c72942371423c81af2a2a3634529868d1b8d071e0088d390502374c72382471b1a371c9cb846d103e568a0d7c0111a72391c9ad8dc507e61ec440f95c6803b078403780111a720a0405282ff1b7e374c0618063000e3724370801d07e63714029802907ea0fec6e386f508da1a3452a824718a504aea8a935a814b018c04a812b1b9644ac6e481af014a371a0d7c12b1b96018c04a91fa814b004469c959b1ba20fb40378e47002234e46e981af014904ae031806f060a02546e880c502560a84ae68dc68257004469c8dd108fe01bc38d828109d6391c1828007012a071c6e384e909ca113c6e987271b9e372452b82490486050c095826e838f573403741af90be1ecca83409f85ca027a037cdc100de3742095c1a91b69049e25b8510820b363426240d589d611cc257909b07d6575437b87a9109e122a053c47d0c660da4aea40a180ca0312037c0111a7201bc34580a11b7a09a405381271b8d029e17d80111a7208ec38840a1ab2a01be03780111a7201946e3846d126a01bc032806300c248f4991806f00ca018c0088d391b8e11b46de8061121e36d2037c0111a720a0c6e980111a720254050806f1b7a) (q (ReplayFast.packedGroup 6 0x34e400382db00de026c6e28547057d026e02983f50052075484b82390aea1a2c2cf406f801600346da819b1b723a440d48dcf002234e4239847d00de3712038c00b001a36d40cd8db91d2206a46e780c7002234e489180711b8a572c23e8dc700df491c6e64005801e37041e5800d1b6a002c06380b7002234e402b888f228a43a48c987a922c200142a68071047210ec34581ea80d700346da800b018e004469c807d00f6028c6df8db72382440a007c00d1b6a002c06380111a7203ac6dc819b20a100260068db5001603ac6dc819b01de372c06380b7002234e402b888f21d21ea4001803300e22a6c6e284670a9a13bc6e34001801a36d400580c7002234e46e181a7000236f411a86a8800300346da80111a72002c0008dc101d636e40078dc3018e438c6dd803100d643bc0348009239901ae0088d3921c6004e6dd827b1ba1000600780111a720004139826700de36ec0f08dbc8003002c06380111a7200346da8dc3034e00043548dbc8003003c0068db51b86069c0088d3900ae002c0638001111e1ea40098dc500d600ac0188dbb012b078400580b50162004469c800704b21a2c014941b07ea37246e391131ba101ae0068db51b86069c0088d3900ae002c063800121d1004e0088d39006601aa000c00f1b8600346da807d000200246df80131b76078c03791cd00d501be00580b5002234e412d826704a236f2035c00b018e00440348d388027370c0088d39001200346da81a70016031c1b08094801f370c0078dbd002601ac6e2800700fa36fc0f4807f1b92002c05894a11b7600241ad800d1b6a069c06380111a7201bc6e0809582524404a74406f801a002c00880eb02b101ae009800900020d6c0068db5034e002c06380111a7201bc6e080ef1b9611cc78f806a80df004c03d8db700120d6c0068db5034e002c003809500de3a446dc81290fba212409d406f86b600346da8ef1002234e43d4827d0155004e1ad800d1b6a069c00580c7002234e402b9145224e004c0068db50016031c0088d3900ae001c04a8dcb1d2203bc6dc8dc1209a57e41e3405d83c2397a009c0111a7200346da835b1449003e006822d06f90036007813d001a003c00580111a72004c6de823f0eca01ba009c00b001a03ac007801100ba004c42a800b001a03bc6e5800f0a9a004469c8467099a582c223406f80262154005800d01de372c007854d016a004469c823f21c61a2c6dd803100de1eec2b98dc72a0a3a22037c00b002234e4006823f0d1603bc6e580eb001e153412d845900bb058c2b68dc68027002c00680ef1b96003c06380111a721ea40098dbd047e1d9402e8dcd0ada158c6e390db08ce01bc21a881480df002c00680ef1b9603ac6dc800f00ba37342b48dcf0c6e004c6de87eb018e586c0e5405d801e002c0088d39001a004c6de823f0eca1ea40778dcb018e02c4003847d03fe448c6dd8dc521c607841b98e5e80271ea40088d3904d6002c00680ef1b96003c06380111a72499c6e6856d1b8e119c038400d801e00346e3856d1b9a370402e8dbd05ce004469c82670016031c037847d1b96004c09687f10d162332037c00f001a371c2bb8dcf0ada37340088d391b8201746de81c10fde21c40098dcb099e18cc0c64013801e00346e385771b9e15b46e68dc1001603b46dc819f0c6a0de2006cdc100ba36f417380111a72099c007854d00de1ea442a9111001a582c11c80130889003603787a91b8201746de82e7001e15340088d3908d63734b058569001a373a037c0111a72370402e8dbd04ce002c06380ac80bb3704007800b018e02d405880111a72001c09e806f1b8e15b42b9857b0aee373486d87bb1b9e096412d844d1ba600a46e884dd00561c5c053805c80df003c09e8dc10016031c05a80111a7201bc3d494e91b760784128825b015901be42a800f027a37042a6806f1b9e5764008800b016a003434584b4801b136442a800b018e004469c8057088e1124233800d1d220a8c447406f801e153400580b50022001c2b885790466436c74895cb04b213343458446801f002c06380b1002234e4003809502860d6cafa800f1b8e01bc6e0809b1b7a0dd41bd83731b860ba413e95e90f521ebc3d890a5039220cc40f839706160c3c04f8dbb03c2397c6e283850d6a374204fc2c105d20d6c00580b7016a004469c809505860f0c6df961b03d20adc6dc839b03a256a41e2409b801e371cb05806f1b820b9c0088d3904ce003c6e38007012a050cafa800b018e0342037c00f1b8e001c04a81432bea0d6c00580c7002234e40778dcb08ce01bc6e183751b7a09ac03887a92222582c29b406f801e371c0038095028657d41ad806f1b7a582c00580c7002234e417980eb1b7206740778dcb08ce04446e8406f801603ac6dc819d001e371c0088d3901de372c2338007012a050cafa835b018e015c11f868b070a58046e28dc92c061ea48ae8dd3214a57ec3fe400f800e02540a195f5001602dc0088d39001e0534277806f01e21224af9406f800e02540a1800b018e02dc05880111a7203bc8b18dc110223da48f482e90cca1d9c04d8dbc801f002c008800f00bb3a440b1400f801e374a00ec5930b322efa007cdcd003a003c6e0401d8022002c0758162801f004469c847d0016031c13e80710f62207c71d400b802234e4037809f1b8e) (ReplayFast.packedGroup 6 0xe2c84345478bca45bc8c690ca86cf1f8c92e837c803f0d9c1db84d10a4e0ee42d285470a8614e400f8207097615422b4c367076e134429383b90ad24bb42d28f4f0a8e081c2a181c7003e12ec29c85518c36154417081e9054e51f4146456986ce0edc26883b90a8e149c2198453095d1596a6d94de8ac752fc5de455387060e04a2482728aa30c4c18c80c48a8f16947a784ff079230e47bc45398a4e368c1b1857e8a6f50a430281cd0c95144e73f8bfc89cb16142c083fd09ca428227fd4290c0a4b0227ed1fd039a193227dc3bf0f0913e63a4874316a113c69da875516d913be6698d0487930464582419983320f22164c74b05910afe35682be89db1d3499a44d988ca55b2268c4972ab9133e06694f080fb01f4a9244cd8e7250aa21ec43d1ee505be0d1816e8997133447241138c62044a11cc37504710b5616a90cc89930a24a6744c18cc6549a25ac66729f512c60f394dc895f1694a90448f85fa4f4a246c7650d4d122e12f920a8913018ca4a44598ef6289a21ac76d0869113e3b086208897147ca8d444781c6185a222c05f2909110e1a093fc887b350c9cc44358e8648c21eac61f07a910ce19f934888131b1c96b43f3986230fc2f78c3a87d71f0485e84c287cb2c845f343cb809e433a1e4c0cb2ac50f1e17d8ecc878b0684a7e404d809a0fdc25d842a824f137c09343c38b86424a1d8c735246d029e05391eb08d6118c22e8d8e814f029c1d8847708de365a1d8d00d08fa362a053c0a7201d0eb6399873b03810e760908f4e87371b2c3aa843b0ca608c434c43998c3a1e221cbc51524ee02a21cac24d03e50e16328867486e316bc1b843799b2a4d6c3e94377836e060a1b8cf5b0a3e0a942a1436f88aa409a1b5c04d24910da63298d5c86571afc1188f7a814f029c81043118a42328c932430f9c7e1444322430d8e7a0cf419f817f28b1056e32790dd02b50bfe213842d009a130a17bc1fd1be90bd6604926115d90bce5778b2b07163032178c2f11a5e1c0469942f18df21bec69642dba73e3042167cd311a6e1bdc69a42cd80f2015c89b42cb8eca160a164c6570e021a5a15fc653252652948ca40a58df60292040c0811baa375a15ec5211eb61684302829f07ee4d6c323857e855f1df491942a58c8a41d432442a3845a251a13ac331069d09ce1c08383060608ba137c26f04ea09cc2c59297156d09d613793f504e90a8630c931c850304f486f80f327d250ea13dc333119d09d63188aba84e72ad4137c5970c62167455d8591252e2afa0bac1fd112620949a5867682e305c40ba42698a42126ca98854880231974009810b1f2e078c02582d50021099e3af957e810302046ea8e7d05923a3a131cf3f04ee35ca130c02f08a109761818804847f008c0138e550fce10b211ec051015d08ee02680ae847306ec18183da846f0efc5d64235873a39420e2c4e51b1a15cc2bb873f0cc60712119c29b26c107fe08092b483db165421d932d21ad07ae09085450e7a148c29293a106b1076e19a9435275107269f485a52a42147c21c939c838f54bc8c4418181fa06020e0c02f08a906be297852d20c106ae3b2824921b24f6c09e937b0e7a1cec2c0858327f213a40df844d018a4f8c17e807301e60a320c6cb230bb62c6a0c3ccd31a3d05c61368d5a8007000c91181710d8e1aec6904171a44605c469441759ab609ac12f8d6082e319bc91193b882db01bc363934482cf009c4a082bc8277126c37841318cd6004a096c023002e0892095c3170e4904a62108548822b0cd408e83588227044c3a387e117a1044e3a387450e921d0c3a0893f19ee33545ad8cfd02262c0c09e85a9071e2a04124905b2636160c9ce837d0c1a11349f4807301e6058476b828c82271d0c3a28cfd0e922d6c3a38cd501da093c088c335100216a41da954307c103ce027804502bd03b619a939c81d70ed49fc40d58bc22702068c4e71d9100160028e0d1bf20b0c70240c78bce33a2056ccf319a2340a055d06729e61912054c7350e7a0e02053d1eb08e63662052c6ad0ca63e02051c7fb29de1bb204fd57f2a7e031202ec06300b9026e29087431aa615242c484071711025628f952a80e30a6c1d0406f8d8e19f2036c1bf0c5901ae15786f280673e5c20c802b805219ac15a801389361bca008c091016a038c85c82b8801f28342f09328801b12fc40484c480171cec399837e80131bdc32b82ca800f084c8ac4005800a3e541638f44800b0b241628f3c80073abc759921318c100060068db500224acc000800b01d657646e0400180160004af8800d1b6a0044a324001801602c40088d39000e00040028dbd0006096c004836f06ee09f413b8dc11b76078402e80f31b89002612d80111a7243940094003801a36d4001816700163a4400180710f6621d4000800f0012370406380111a72374438d847f114e573a001c001000a36f400780091b8200346da800b018e004469c805721d200ac0018033006244846e28dbb06b60252007c00700fa01ec6df8ee11b6d00160068db5079600146dd81d7001e1ea48888365046d003e0028dbb002234e401883cb0016031c0344005801e37041e58001001a36d400580111a7201ac002819b1b723a4403887a90f66444443a806f00da371a037c00b001a36d40cd8db91d2206a46e781a11b6e0f2c05b80b10022))) (q (ReplayFast.packedGroup 6 0x3b7c17483b91aae00b497683e505b6096c76f82c100fa3b1c2f4814b02a23bdc2dc8e731c7a17e406483611bce446c16f8eca819301e4066830b103e407a03ec19d039500b66ab83b9076e007c0c192ed04b63b641608d5501a600b4171807d05be379c8db8f4080fb0b8c76c8d5501a6548c765402d876e060c76c8d5501a60b0401683db05be3b7c76582e92a45015e2d49542805b060c1ed8ed91bce355476f827d019a00b417494ea802b16a400a813d0332355c00f8448802b01f400a85a901fe55cc74a8e3f0c62007c2a682c10b0a423427084ff00ae0b4416e82d903460b8c1898315034a032486e84c5061d069611a8ff0819305942dc81c50ade07640d283c51d7237746a680c909e506963eb87df228e223414e84b32001068e2d4858509c23a54062407d802a16a407f95731d2a192471f8631003e15341db82a90b0a423427f80570fc2123a02bcfcf1f8a068c74b40158b5203fcab98e950c9238fc0b28631003e15341db805705521614846807d09c213fc81a8eb11f4a06941e28fa70fba1f7c87b888d03ba0d6c3f083e106063dfc00a927f20723fbc3808600855304f40d0c7e107b901f674a801f0a9a0ee4a56858509c23e940e281a11d7206942de84d50966220c443910f00fa35340a88d571c660aa4836939d1bba0c0c3c941a18a9a3a542c284e11f4a071417282c103420f143eb87df213a1fdc44684b305ae34f403e80cd1b5638a40a8804100ee0b7c734825b21f615ba16bc4d7208507167d78e93034706942b440578b5203fc3248631003e15341dc82c1038a23f416b82df0882068c02b82350ade0f9c7d785691d2515be7ae8e830ad316f426a87a107890f9e2a681d9053a203489383c51d7216f46ab946707c908d67d38f571d620764abe83c480af153409e81450296355c02b8d9f1f4e3d5c13e80d30469015e17481a307ce015c06985691cd23ebc7ae81d921f115a603d85bd09aa4dda220d0011fe23e640d285bd09aa17ec4428887224e01f41e28d8302963a7a0e2c5a901fe55cc74a86491c7e0594318801f0a9a0b040e29001034a110474f8585211a0f1427f87df1fe22234259c5bd09aa17ea220ce11028a052c72b8d8304fa25aa0e2c39f0b5203fc324801f0a9a0ee416084b3019a355ca3381c508820aa40a2814b07ce0f9413e85bd12d6063c734444185d20f143ee881f25da096c18542a985523ae21f3cdab055316f41f241c58b52355c06682e903460c1407f95731d2a192471f807b02ca007c2a683b9076e0b042b48137029615bc0e284df225615d43b282a907ce4bb416d83e516f2096c185881b102e450c8ae8f411b5636642fc94ff08810aa62d48d571d2a0ee41548eee8aeb16a46ab8e95003e0ee4952873d0a52404c154c2a905c24bb41a3c207042200a20e2c5a901fe19240a581371aae05942bd8573068e1cec20081c48adf40d46cf82db07ca09f42fc82cc868f0ee41db873f068e4bb486d9097051915a62d48d5701fe55cc74a8e3f003e15341dc8585211a13fc75882db07ca34f42fc903489ff44ac85782a90ddd05be0c7816e89e701ec2de84d526ee34f402b8d4c896738a46ab946705b61dfc71641cb81ae0c2ca8181ca887f10fc4dc40ff8c82183430881990b5203fa0e3d0b52af503fe00f83b91aae071c0ae816100be010c0748125004a03fc06283ed08930ee40da43ed8ed243d425941c78772355c00f813d036b4adc2e983e4833316a400f83b9076e0b0428f8f5b06e2070c08c8611088e0664030813d0af253642d183c907963c3c17091f906264bb20ccc5a90386111c83383710c823d6c8fe861102323c9c28f854d02c243742d1825b033239cc7638eed1bce066c06581c70aea41cc34585691d9e06d41b28edf0ade13ca0e3c07f0a9a12bc77483dd05b6134c76f83611c3e0f0458941998b52070c7ad83711e4e1904833816121ba096c2d180e9088e183430885e50232147c2a681991be2377471083c50fba1f7c40f885f038e12bc70d83dd05b6134c1f684491c224f7c91790571c16477c6fe41c784b615342ba90730d1615a46fe81b50dfa15bc70841998b52070c86e825b1eb6168c02f906706e2190430881191e4e147c318854d038e15d4839868b0ad206640d584fe83330f143ee912721ee1fbc0cc8f051bbe1bf4788856f85c60f822b4d0db087209241a341c78b4616a41b886411e4e18c42a684af07ba13fc1e287df224e217c3f781991e423c4478d81c707da4f9c22482db27be1aec79444ff87ba3a7c73c82db0316265421fc3bf13010c360648f40838f135c795401f803e16a41db801f28520d8c302829f0a4e160427f86450b0a1d941fe906902bd007e21f8533076e0c343b48f250a4e0ee49638f4f038e007c1dc85db0ac510fe18687691e4a0ee421f85d9256d10fe1dc8f25061a1da4963430d8ad215b42bb83b9191215dc293856f0b92186c1db843f07160e3c2ee88fb130225242d28f4f027a150c0d58119023e0c342a945778a4e15bc2e4861b23123c941db843f0772247c2b685a51e9e150c08c811f07ee4b1c014830d027a10cc2a9456f876e15bc8fe856d0b4a354a2b4cf251dba15a400745718fc60b822b7c527076e0d8c2c085a50ad906d60d381b4803f3c941dc92b7003e4bb22b6d31f2ab114e614f86050a7115ae30293168aa3) (q (ReplayFast.packedGroup 6 0x242c47d86a90d4e3dda354c69f122e10ec2ca806500c20d9475586a78b5e178448c469f817602e4032806300c224b448b869f0b4e246c35387570eb21d741f18923121610eca478e9b06be3a1a353c92d20a61a7e49694930ee91a7637b871c8d3344e448a469192b21ce43fc468b8ca61ab433a46858d0a1a2c69186cb18ad1a2e35f86b318a11a1652c8a8f0d622a5226cc4d91b5252348114673859e402a323c41102d913668c584d91b3518ee20f91a28c7303940ab95770a9518de9ac92888c6b19840f086828c470f64311443188624eea319c3a524b918a64cc8ca90bc22812310c8110e45180e3e78d27259234ca1fec3fd276e486462786d315190ff61fe8c612a162a621fed21524321b1452c422780be01140f0828700ee0ff405a80b722e2089c34e860307ea4fa42d184508c2f117cab44603808a17ea300d01b204e116c81e45fb8d0224ea2fccadd146a0e3c5d545f3a7962f742c68bcc86e70dcc09e857b1111089e0f08045050e0ff403b80b5044e45c22e7c5570b3d171639f81818b7e139ca0b40f9a0b215ec0c040d781f2035c8f745bd943e28042fb89f48b073c34706818b1db513e63b48583229e1cf42d140d98e8e13e2067c0cf01b237c22dcd04f0a91168e9b1946a8b3f2c7c5ee838d147516663b385848b2f060c0864585866a0e022bfc51d178115ee39f852f8a5e14b40144579964a2fec1c68a408aef25244c0838d136d100e20194348aeb1e2c31745718b1e1664537456f8362074a113c1e1230247fc1dc82268ad309dc4b045539e5a3c743498f068203040491941b38c9e06cc32245418a82423a2a8d2332af61a1a078c07503a203c22a3c50d0e5113fe05980b50c1200f43c744f39a9e36c226bc66b055a1bba26ac7ad0ddd133e6888d148967417c115837e875f06dc1d790c6891f02d40618e0e891343cc68644498cd219ac1e44441a5461ef49b0443f894e1f4a06dc0db211906a60cf81a91cf5016602c805b1d190ff603b80b504a10fb61b28ea287cf178c2ef89bc87bf149c2c0418fa5fa17842ef89da81ef2b3c5698ad522a22b4201ac035019a0b1407b818f0e0d0b3e17882ce878b141c1b3c72b09860384177430b8e6e1cec35142ef898645ec25f42eb8c123f1a174c5d314010a9615289da85cb1ac43298ec085bf0ab4335944a85af1d8c304878c85531d8c7e542a58baa280211ac0750519080624d83ee83bb098435541d7aa561ce442041cb868248020e4c2ad0cd607ca0e2d425252106d628f8f4f0b4a12bc1e483f50a850666072835c83231fdc100401f8ba626aa00ac015003e26b2069c31b0e4902761f082fd0e5101f627083de8083094c79182fb05c1005600a858907720edc16080410896070c2d3819901a6245404e807c81a706641db801f002a162402081b501a6066400a85890082070c793844b076e4fbc04e40d381a60e2c1dc801f0b4e06420dac5a703863d6c793844b0a3e26dc5f38c11125a05a404e82a5165a4f7c2a3409d9f7e02749f441a78d921b4c5d141a594821b1c51a419981a60edc1dc801f002a162402085a703861cec39983fb1ef206640d1c9b7033b175c5f3419987160644793844b0a3e015c09e81c90aa506461f280ff8bae260206dd40d229d034e1dc801f15ca03262eb8970813b0fd42574049965e0e345254041802a3c9400f8041278e2f9a020c5d70ba6269a01dc9b7005b17845e64015876e16a402b8015007600b4020813d0ed2018c03280bb0b060f8439e91a48083015c2d480150c8a193c01d860d03a200b40648049027a1da40af87d10082160c049c0a906060ec2020c13d1e4a0d6c1db801f0306010400d83fd07ea113420086ed097e01dc1b3809304b6091418982e104261ca40018f891df23aec8ea8fb0808304f41db809d01e60104a06824f06fa123c2b840c9827a1da40e885a90896070c7bc84af07ea031404ed3e907d901261db93ef0772027424783e10fc60c0c9ce8341009248cc170409d827a0ee4a2793db196612240249233078e0b82016c5a9003e0ee41db82c11aae0f94016807d02d24be203ecb130aa22b6a034c43f132900b61dc85a91aae4bb412d83b700ae0054327801f03060b0477a802d05be0b6416982110426379c76c8ed5019e133c40d881922ba45547a081911aaa3b940a88f5b2ad500b62d483b700ae068400f81831dbe005477a83b91aae4bb432781d10c8a18341608ecb005a3b5416884891db20a3476780db05d205440eb90f91c7900b62d483b7003e015c0c18ecb03423b7c00a8ef50c9e0b0417781d9005a379c16e8ed901b643e4a918e3d02a23552016c5a9076e015c0d0801f03063b7c76583b9002a355c77a92ed04b60f94327854d019e00dc2e992b71eb605440a28d551ce601a41b081a7221500561db801f00ae16a41dc8199002a355c0da85a9027a00b479c816102ba464402188cb06820492016c13d0bd23a542c2946709c23b5a00ac01503320edc00f8057030616a43188ed9005a01f41758efa80fb04f4739835b0a9a0ee4160807d1aaa034c064809d019a035c6f38ec705be0544765911b1c790326064830a81a709fc77c40c99036207489387f12a9645b471e81511d8d01f609e806701a6548ca5e815f1d9617a4919852b263500b62d483b700ae005431881a1073e0edc00f81831db2) (ReplayFast.packedGroup 6 0x69c0d248478616211a42dcb9b0d8e2f1242bc42b038515ce39c857326850f2e1e5854886170924185939c908f211c42b885b0a0a1c8a42dc2490ece520a42cc4850fa5215e42a86c70fdd20a6290882890ab2fa4427c5dd135d2076124876710622072426c1bf0189207640c881c909703f40c24847a782211a424c11b0051211e5fc86cd174521163b38249106220640ed48338bc2174c4fc4831868251a2414cca32495208629781da903f2fdc6ce8bfc903b1ef4a2e481b826a00a240cc2150229205e58c838d1469203e4d185e317311fc60ff8afc8a5314a43dd4417882e1fc44e046ff97561fbc3e28b19071a28d437f880d8b5e07aa405c5a103850f7e30283de8bd7121414f43f387e617ac2fb8c32900f0a6c45a43a3877e415441b90cb0bca0e8c0b292029007352c15e47ff82423e0a3fecc2f0bc2272a1b9c373137908de58c823716dd0e1e89283868fd30a6c45b46dd8c261b723ecc7b306b11aa635e8c4a84eb1e2c3c486a904e91afe33183ef0ebe1afa3e7c6ff0f9e268c2ee85d717422e7c169cf83023e0b4a3e7c9a30f9e1bfc3f487d90fe714846a994c10c124b023f8c5d513751f3e3e787ef8fd2268a3f5c12110f51fa62ee8ba08fcf04a401447e59306175c59a47df8fbe178c2ee8c168fbf270c2ed89ba8fb70c4c18c80c48fb3268c2eb8b9e8faf539c32547d5816a42023e8c78f036200f23e2c7c517551f3e2d786fe8f9318543c647c787ae3dca3e2cb1907162b723e1cb070fa5077639c873d03b91b2636486af14a50dce4e4858f137d008601083728b7300842dc44f9804213e207cc02101f115ee010857a8a5f008429745a38042168a224c021089118de0108636836b00840da43cb80420f2a1e3c021078d0d1e0108346879300841e4428180420a023dfc021262107ae01081ea835f00840d740d18042034211fc021047d07fe01081fe8f7b00848f647bb80424eaa0d5c0210355076e01081da813f008404f47b9804244aa3d9c0211cbd1ec601094a08f5f00849f047a380424f8a3d0c0210fa91e7e01094f88f3b0084a4f479b804252c23ccc02128351e5e010942e8f2b00849f8479380424eb23bfc02127d11dbe01093a0868b00841a2475580423132398c0210fcd1c6e01091e4863b008418e471980421e4a38bc0210f711c5601087e48e23008483040c580420312014c02100511c3e010904e8dff1bfc5cd470d8c121fe2385c6092982326c2e5470986021e2a383c78f0f121cd439987630b92386437747058c123f2c1ed878f0e6a1d8c3778e1929811c0e329875127611bfe2f089a282eb14ec0ba417382e6172a37ecc2d0bc2272237ac6f50bc217644e146f5984a17744de43e78dd60f9c60946eb8bc2177c4dd46e1866a098236fc3b915491b7601085070c2a4ac236dc5e113891b6639b873b06721e2c85f86ee8daf0bbc36b809081bf141c98b864f0922037c92482ef0daf006c84946cb8cc651ca35fc7c128e5035606a8c230bae26f206ac5d301a91ab60fa83588d530c0493d84f729d909d637882750ddd1a7e392869f0e451a9e01087230e4a399c37687e50e661e2a34fc0210ec63a043f287888d33008c9c544f78e6a06043c444178bc6175c60a4011882e1cd400844178936197437983ab10a1105620c8421005500ce010803308423e5a1f4c8b90b8d0046010865d07d200421f6c49b002653d42e543e98026108c15a83a90af50f8e616841518a10f6e3998fca80570084215885102fa00aa194c73f012f008404b42d38042148430485af29823f2c3e98645240a1ccc1bc82b50ddd0b1e0e88c36853b008410493a10cd215ea13ac669295d02ee3048648810710642a14037806e0b1c0ec808323060a7205cc657250102c61f4841680cb0a6c9624063a0ba3b0a030c6b31d85017e39e8548804302ec05c80b100c6017c010892b122e0ca41f68293064e084c49086c300c23694489890b07c60f6c169406187da0ca401080b10176018c02f8293064e084c49081f500c2241c032892d257e09d4a4493431245018619484f7042e24840fa806100be1a640ac8cdd2112245c010892b0b5216cc2d7891b125a24643a394aa8d33048448c85e111f513de01080bb0162018c02f828d07720c9a13ac0211256241c031806100be49544488899112e0e2c82a882911c2242c951837d0b120ef40af926b021e24bc13a86988653008405d80b100c6017c47f83291ac50fb6031805f052205c447f43db80c60184196c36106be3a32169c06300c202f61f68f7080431a7c3b680bb0172018448b80bd12461aec169890b257e241c1da891507b6008449783bf1d461a7c48b80bd12461db416992bf120e242c1da8915004224bc1df80b901760f6c35d806306ca3dc2010c2d30d3e1db495f8907076a02e405d83db00421e2a169c0bd1246008448b869f017602e4031806100be0e0c1be83b1225e5224196833d120e0f841c788ff0f1213dc49386ef29da0c6c169828c89ef019432b84f7291612bc48e85d3123113de2f2891b09ee165439886090a3a247205ec06500c61a92010c0bd00c6008439986a726ce248a353d51d122e0194030805f0d4e246c2d481611d2a17a445e46a7922e1a7c35d873300c601842ca86a70ec60df449793ef077a43843808927074a1bba353c91708761a7c2ca806500c6)))) (q (q (ReplayFast.packedGroup 6 0x1d9c3678683041e0cd410f857b0fbe1b3406a47df80421f7c36982ca8fbf00844ad85e114d51b3e3ef86d30d9e008457b838f0fbd22de6ce8a970f0521b60b190dd0c9d1f7e01082cb0d9a291a35ec147076115c632f866102450fce1f9876d22ce295c35e8c5487e71b4c36686bb15250f2e2b8886c85f320c438840fba8b603ea165ca350d9e2ea207dc65b084a21c2010c1a500420b2c07d813f827e516c67a82878e1e05de1e4947881f703ec391413f802e10941e5828681f70694165945b0042141c28685050fbe2c2ca2983f30e1e1dfc01488cb01f619fc17c956f018a0eec09f81770792043217cc1a500420b2c3ef850707e6516ca298b0b0e1e00a417c9478870f175c2f18c7a85f3141415c850d01fa22dc99f83ba85730ae417c872481f72c2ca2d945300521dfc38786830f961ccc1dd886928f203ec07e838691972c2ca2d945300521dfc282850d0d0216e439980fb070222de43483ba8fbf008428381a5059622243ef88b70bc6293435e8c1a916f252c35e89c48797516c34087390e660f2a444d45b0ece24248ac865b00a622da165c723034a00841659357262622244658724919b0f9c35d8c6c919714140d2821907e63c6414587bf11961a040e3873091971cec39987a1027e0e0a444c7250e4606941658317063e1a24010931328aa011c1f981c70a0a0314398c1390ff90b2e01093130e620694484865b05960fd48c047fd839e05623efc6d30d76255c2f18a5e8e630f9c36986bb18da255a319c37d0c573c8c3774141828209ca2f8d34f04a50f3e09c83cf06f912f69e9837c841b083409a87a0803b00745e9858f17850fce5858335042e41dc34183590cbe048ca40404f8ed251b2010c04f0fbe008435d89b10bba2faa185c3f50d010b2e34085f10d050abe9bf90d2841b1cec10642878d121a0c21287a0841b1ccc44441b180521e84080c41b0d0101ee344841b0e61013e3b681a5061618ec2da804f0836108c3bf820d161600a409a84bd00f6057c0ae8075050e48741d8810c80f712f403d907d0e56069402784230836083425e863b0efe1e6c92b8101096e17344f0407b8eda069402784230c76106c106830b0b6a2c2c014813502c201ec39582af28a101ee10681a5097a084c3b6830b0c7616d4027842308362c2c014813502c2435401093bd1a9255043bf879b24ae04046108713096e17a41aa85cd032e06c4a2882cb0ffa12dc2e6876d184216d41f98ef7204a38a481a8fcf200201ec26980cd1c0d0b2e35d9041059615be9928bea897b06940278423083608345858029026a1db4185863b0b6a00843418733289e20c42b782890f9618ec395876d184216d425e863305c237dc31586bb154918ae56585d9158515be14a8161055f0c7c2b7420d834a013c20d84230efe008418593bd0eda18ec2da862b0cfe0abc09a81390e2200a42a8820d0c6a23343b685b502c61f5486183551ac622f451a42af8efe18ac45d82af022e1c42157c8bb0c760abc67a88d102c2222c46548d18faa094c1be83b727a518ae34187310e721ccc31548cda1ba232e83e872a9177057c0cc815c91130e0c1c086352821013e3b6830b034a18ec2da86890d021cec399804f25324dc43d08831026a091411381610702057c86a81b110030d54263404f8042069434087330e761ce402787a10c5704d4139404f86160694344876d0c7616d410e8045009e03cc0b181390faa430c315463ba8b6107c31d86810cc20f22185c1a506161fb62d2809486170694010813d0616036c340841b08461fb458588bb09f11fb63bf87ed0349036e32f80da86170694010876d0616106c211877f11122c2c9ce8029048a200429588bb11ae06fc460c3550e4522ee839872291130694185841b08461dfc01087eda82618d49ce430b827a1da401081a50eda1a2434087390e76197c185939d07020914142940711ae06fc315c72706ab142c28180c486170694340873b0d12079c01094128597301435d8bac80430b2c3b681a51212456418580530cb61d9c45d80530cb61d9c72a84290b6a0fd4894822706aa00840af4573816e03040e9430b834a24248ac805308361d9c32d82cb0d460934014877f0eda107c2da822727aa15ec444815e85971d9c0d2865b12124564029813d0596516c28f85a50fda1e5c3bf862b037e2002165c13d06161db40d28573121245640298e55085222e4246844d25c6093c16588d72886234c00a82209177516c45bc6a3049a21c22b9c90922b2014c20d877f0cb61d9c5348cb300ba15cc1c147c98ec60f643e441a5916e069445648b7834a1b1c3578ba4916b177c4ea48ad97ea1aec5d148ab8f7e432406248a9a18232ca453c87505dd226668385d91969223e013801b044912262448cec8d93480c27388808d531ceca7b86ee8813102436484090d522942446d27b0de1222e0ae8161008641ba443c1592aee1522442cd4729c2480a440c5212a6121d6059938090e7148439f48718e1e1e8a437c14d070521b6530859314c921ae09c837c90d30f341e780c490931c54391412382462122433c86310cb15142a184190791218e291870f079210842a5485d8cce2172316c62d10bf06e42e6485d8e7219941e48544847712fc11d84c2908f30d42c78c26834b211c0d242ff85fe543a42bc44b10ad069ea8c8544834b) (q (ReplayFast.packedGroup 6 0x86c42283090bd620344a185eb101a036440f8bc90826252a2f5c21b01b21dc446c90550bd62ca2422c98f209520e61da80d910722ff4467880d108a2d1c5bf8b68919f2cbc4228121043626b46a384071712302a41cc5950b36412c4068ca0900f34642ec8cc68bd72fb45ec84fb16f505963b686ff03ba096c10d8961076a24b440385eb02ca250c184cf9f11b622c43a192750df2307c2898aa3271a0c249c9829b1ca1059610d8f9f11b624b440f88cf1792174c5f2942902ca20e22f5c92d076a086c5fe88e7108a17ac5b44807925a0ed42cd88e717921d0c37c88df16e22a9c75a880691cf24b45e745eb962e2a842e9829b16b617ac856481f84363e7c46c90550e86207a422c21b0e921dc446d88cf181520e641c916f108a2514467c83911264c34481484591ce2e0229ad5570ba2175c50741dd8ebe14d4467897b04ce09240ee8844930f16542cd8fcb13be175c649497b8a6a0cd43af824906fe0f44115883112f627844e684d110320924422876f220e00a24bdc535024221ec10488190e1e2112467c535066a09249ce4535876a14d23dbc5d10bba27e229ac7b70ebe25ec4c7880d0a6a3f2c46785e10ba6262a467cb3f0bae261a29acfcb04361d2449e8997066624fc3b888db0caa2e2429a88ce931f20349e5497b8f6e25ec2b687cf209604844d68d47080e241c4ab955f169617744c4498586b2260e39e93a712b525ee825875f0ada086c3a4877111b6224c09089ad1a8e101c2908af909a2256c43986510cea2152499c9331a1125ae4c785d716a91ede3af87b712c30e742b6495b8672048c094879492af2d7c2ee8990929b3ec491d8f88928f251c5df494b927e086c7d58b89112220dca188902928f17844d44945933e17845c14943932217845a1493f936617845e445358a6a15fe2bf8bbe927b239c5e2481f8a26207a495c243125524d666b85dd13e524ce2ee8a10926326742ee8b8c925f1d7c2bd492d82423d6a487c90f0bc631e2495c2ab03e5240e4818bce9247248c2ec85e1140d248e65585dd13cd22d64918c6d116924a649489e90bbe275a494c5e10bc631ba493c92713d6177465749278bb2178450546af8d5e2de2244cccf091124960bd85cc832738d40c98de91d7d1fa632b84870fd1245648a89248da71d14369492598d62792491cc6d13cd248686e8688923f23ec95b491d923a27bc2ef89dc923b17842f18c729237260448cc5e1163923a64748b410bba261a48bc5dd0bb6253248ac5e12601240e5538b7100e22f22476c38d145d23962f18970919b03cc11448ad915a2cec2f18986915b17842ef89848d8f2edc2f189ae8d6b240cab88a6484371b1c456821b0d6a2ea210dc8ad04362e92456c6cd0d8e1aec10d8c008fd30ccc3f446c780421b1c47246d38e8e1d245a646c78d8e23b4456945b0da6085ca298b0b0f2a048c1ac46d38d761b4c10d8a428d8f1aec10d86c7119a22d44f346c78d761b1c36988ed04364c4c44c891528be2c2c0d8833b0f3524564818a4e915b1b1c10d88ac86e318141b849058baa176c67748ed91da1aec10d8aeb0d76086c010838b164d086e10d88ed804223923c6c5250e21184630889d90baa27fa308c5e30bae31f21d7c609075d086e36986cd0436291c3638bf92966184231bc65b0eca147c2d0844b0386107431b43af875e1e32308c6cd04361db401082f284a318441b8421b84a200844828007043632c242dce3922be362c2388d968e4f169428f808309c30f247a7425190b62414484915928b6109412884e1041e0a1a270c0211962516c484842516160a1a226c5e30bae2cf2128c90504a2216ca2d8909084a2cdc32d91a900424564476890884a3241421e885b1212109432d946122b200841dd8217041e11343878251122a2ed2128c0c3283a094439384e10d4924569ae862d0b8d24365558bf717d22f545bb8785231a01c2485caab17ee0a6c5bb490590b62414486890a921f27e42ea89d2921b1b1c36987ff101a4c4c52e85d514f5242e3638854920f263c2ee8b5c920b0084363925e91ff1d0c3c1485b90b6456447f80210eda4adc10b88170da628e2226d159041e2424029865b0eca113439f852b0f65240e2f085d912a523fe42d915911fe085c3b68021120317842bb48ff8042178493848fd871625c247dc5d9258d23b639290e30e4642f435248e98bc24cc20bcc52f02f21732468c5950b36325a42dc8d110b6239e2f089ae91cb1db437f48df978a166c5d148d787162ba23f8c7bd0fe1234601088898eda1b1c37f46e58f7a1a8a34fc3b507b91136372844d0f290c660f0825281ab0fcc3b187c90b5e027a010c02101aa1a7c44442cb863201d414a41a587b256ea06ac02101aa06943b19354820f041c1c040d591a2035436682ca91a31a7c01046db8db61a0a027c52b009d232e3df87248db7198439d941287e70f5c74040d585961b4c523402180421b3435a83f301aa069436d841f26ae306c36686b50bc6271236dc1a501aa0fcc01086b50d9a18ec4848c1b0bb61a246208219041616bc387854287e70fcc01086cd0d6a232c61443f38042232c35a86cd0db50086465802107e5232e06a9357034922261f986b50d9a2e921f9cba90d76300206ac02107e6035444481a48fbf1794a7140d5804203541f946cf82a6191206ac1a50cb6) (ReplayFast.packedGroup 6 0x1fb64198ca50bae2792163c7c904ce1f1c3c982c701891f9629089bf07ee17323d1ca5b0bc6254a36bc9530bae29e228ac33d09a21dfa226ce5b0f7a1e8a0fcc7450e8e2f5a0ebc51503f2075c4c8844d1286175c3ff8b568a2b07e40eb8956889b075c90b42bd8c0a0a7c29389ba83af0af40eb86d703f21db43cd89190aed0af60eb81f90eda20f20ebc6d70a2a07e40eb87490ffe11320ebc1f90dae14540eb87ed057a202a0ebc5150dae16bc0fc876d03ae26042f1856285a716bc16987f28daf07e428a86d7123616bc3ff892d0242152c203896b0fca233c5a485d713111b5e92f851503f21db436b8803107b4adc2f089809007202c4c085e30bae52fc4018b208daf14540fc876d163e1d1c36b876d0b5e275c4c0478da1aa0244284864e8a2b07e43b6878d0a2a23a43a4883c8d5b26342eb8b528b3b467c4208119023e1e8228ac1f90eda24fc28a859d166114560fc88e9127e1e340fc821b073a048428a86bb120e4e4c34286ac927f07e4480c76d107b265c963478d83f206322cec39d166514563a3876d0b3e026c369405f80be0d620fcc1f90b3a1e343a48515127d1e3628a8bbb0bc626ca2f5c5eb0bb21784504474982421e320fcc51517ee20f42ce8aaf0e9224040fc893e923f37d45ff41f982420e742d7880d17b2152c5228ba7080e07e4481c59502d9240628a930691af3d6c2bf483d8772167628a92168ad7467c20f8cf1043a16e228ac5150eda16741ce894511ae15ac2b6838d107a240428a859d073a251446b856b0ada0e3441e809b0bc226d44b189951362268c14d859b088115ae4a2851512c216741ce856b0ad920f651c87e10136240c41e897a91af0ed42ce401f8bc2007a2cec9610a2a086c2ce838b12e217842eb8ae116421f16401880a8b3b16743f6856c8daf1b5c95b41c38b4a070a36bcb7f0f8915ae2d488230a0e15ac98b81d10dae12422cec8d70e921db42d2851f0a86101c2ce48d78eda247a2ced2c711ae1f142ce8b8892c3145457c8961125a4bea4e0c38d146d26ee97092ae928b005428a492f8bc617544d5431d863a1ca2468c65b125d21b619d83390d0e106c2118028908f33b42eb8a0483af23b40eb952b1396107c86f8521108e152a1b9c76d13be16541b94847938a4b42299c8d1108d14963df87288a2b1db44a28515138214941c68533137615da299c749128a145429989c10a4a0ed49e5809b04361dc447083b91142251c4e185e110da268a292c5af024215147c9873d0a4a1c441ac49c193821db41c592b713a717844b849c1938232c24e5ccf110c654aa4e0c9450a2a16bc476896187162394a5f48ed883e54ac9b7886290db26d405c89b08a6721b428a85330f360e344de486d8a662514090880d0afd18e6a2d82868aff16bc2a589d30c7221b2299c945071625c498985e3297d14562998515127914ce28a89d90e92086c299857f11d9256e2f0899491db19541c68749177e2f2c51c809b178e1bdc0f68b9a8a6714544ec8749043614cc2bfc8ed0caa15fc4a345338a2a1d2410d88ed043625144ec8515077214ca476c8db27961dc2299c655112622c433a8407076a14cc4b093912a1d15fe3a4851704f617844ad4533912614cc4e045198a3215fa28ac9d9128a1d2410d876d0b5e04842a2854b0a2a101c4768333139620342bc48ed876a203447649d98e921db44ec838b11ae4adc5bf8adc93b3235c1c58ae312e225142d7876d13af1f1446784071b2a175c59049d38b5e15140b1815f0a4a073c0a149cb8caa43f24a2c56d139604844e989448f371e6c10b894b8e761a0a4a2c9cb0eda1bfc09088551296233c203894493a726b446e8af88f1b107c2b886bb0f1a15224e5c76d0716322496349c5a2d243548b583f0938725845e58441178d1bae080871100f514ce29989151f5a1baa4e0cbc51f522eba4dfc521225a480a4dec9491377178451c499f883a1e524ced33d145207e454e49999302178c58d42bd857a11324cbc5dd1301263e37c8c1f24ea35449d1871c92f72a9c5e58bc704662dc24b0cb7105362a9a12cc2fb04b1256e1da8994889b1134a6b494b935217745e949459a8e26b2486c70f0556441a473c6f71ec915c64208571233d1a1639e895a81b7196c06d440988121a12278c74709e1237e27390a8875f1cdc1d745418a0e131a1fcc3f90a8115a601885688203197c08046bb8a464e9a0f6c6bb03d908fe00c823e919f1654aaf439f866a504a05cc751017106860d0839e910b407481484611b6121167f58d8708c23f7a364c881094a03046d086c881370ee404d481d86260a3a1d7c73d075e53021d1d1af00a210ba0b2c0c11109026ea59881d076a059404d880d26264bea06cc42b0a95026e2b68165087a04841ce8af92096086c06c877111b6224c04d890707461eee39e85250a461dbc1ac43a38a924e9c3dd409b843603643b888db1126236442288cf135a0e8c04d8b7a919f144c486484584362ff429a852109a2351c3ddc95b080e51ec1ac416582ca1eec41ccbcb0bc226d23ddc80d136a17745f74665996e178450941dd8cca4b6a0b2c1dd02ca0cd43b3824906fe0e0c0dd87bb076a21ec8c8881f828e0a323ddc8190ece092441883350f7a1dbc01786aa8613149c3dd416583ba1db437f8165061117ae65685dd13d10c261da883904b6))) (q (ReplayFast.packedGroup 6 0x431437f86630c620f741dc89ed099e059c4c88117023a00a425a82430d960a348b5814702a205547cb84c710961e4c06b80570be5133e05692fa8953085c3e540ad901a01c61da83dd077212a40fa83570412085c10a8af9015a01c486284fb13da18a429a89e1099e13442168fe08a6b27b449386f51132104c47444fb8e1e4e3a038c0ad03ae003c1dc84a9042e02b41da820903ae2be410a835703ea16e4203872700e220ec41f889511ee14d4498893516c634ac27d8d0a80e3075c4db85dd159a2e3c68f8b6100e2345a29ac6030cf911960eb9338830f2e4414d8ace815b2be42548351042a085c1dc83b5030e02b423280af0a2710b4399816688cb119437a44899f2e202485c446593da27c41ee8471101205e67cb89e0815b0ed41dc84a904122be40c38215042e0d5c0fa86bb0e1e16e43b78545080e11942d8870f0a8a0f7400185a502f2189480380ad0a6905e624d87f902f250b445344658b1216c4357418786a2085410490c50a52198c376849b13c218943e083b5042e1bfc1a8821504120d5c0fa83dd0b721c3c20384b70a8a1cfc2c487410a2611940c3853502da1222232cffb1fd2119480345138a2605b46ec49dd8b722732436c42b29b61e6450344a9895228341ac873b10da277450683590952260c5058737076a075c1ee89ed0eea19ca508c4c7098a571407487b89417075c862800e93bb12a4506835913061cec50586ec8117125402a808b13ba283e062942505292836090856c9417126c4f04a099bb219ca3bbc1d7001d1b2e9a3832701de131a254c4a913fe0d6439b87770b622732254c6cb13e5059625494c502ca4942365c9ff06b20cec19c873b0e6e1cf41da83b90dda28244e685490f32011c12c87c10d9528264ff83590e7a3d1c4e649ff824227324f8cd8d13e2100437649fb805e42649c249d79a0a174c66640ad815a01fc8a88488928b402c7f6846d1b11201e6628cbf0e0233322b7cfed1ffe119c6c444cf8ade17642678d1113ae201a347ccc5128a2e122b7c56f197a4a3a346c68f0d1a3daa238c9ff13f63f5c2388fe493ff3fac4ff8ffc8217085c08546f38cd2059e0b386f2940f19a437646af8d5e144c6ec867d20ba2d9a4c6c07502c518063008bde8c2f03a44dd4601963e0efc5b9456f9996330466344ef80ea07440b0407f8ade13ba02cd03700b23ca475d90271f123f44715807f09a6066c173898c88df1804993846f2032118c80846018c02185c80b8465201d11be237845d204526266c28fe908ce3fea06bcedf1e223a7c7db898901ad19ce0018672882316d46108625030e4002207c411081e32e2474c8e91eaa2244457897a91d323a466149ed80d21784501480385d2329c2eb89ec803f007c4014a058b5214e2301cea10c05280e75a8bce84b30a5412c8290940314bca6f440f881e104c64544118822104c63846af8a261abc6ec49ff88b63f7a4fdc46508be3f6a4fccff91b06119c7f349f7960e22024f9c1d71db9276e2eb8c7e866f0cdc3ca816713b527c62298d8d018622324f7d5150cc6380c1f740a38f32028a4f5c025138927a605f80b3064d279e6c184611fcd279605f89d493bb02fc19382949287250c65c49db8e761bcc3ca49d989a200a24ebc6fb1a1d275615b86ee938b1284a6f46e3a7764d3437146f389321bca4afcc470b91179e31493930bd515be2b78cfd0bce338a277c56f1a25061e669818709de179c67548579a36176466444819f1209947e8447f9f9a09947c3447b8b42202c1fa885683172a042eb895e819f28542eb8cf8806f35546c18da71a8235bc6af8d59019e062c01b4475938a11fc240847508f6363a4ddd409230a463c4b5416f9fa23be47d890031cd605bc715447393aa26ec23084731fc927567ed8d7b08ce3f5a294c6630a5100066f18d3b08c2378400089d5031638da294cf3b0a5200a24eace4108c2390a4e7c66323510b0e6b08d79058635c24e2c47f138a11dc2378da8938b364c23e9018938712fc6c684d888ff11fc4e1847108e636b24e1cda708f240f24dfc0b705dd25d680d940912ea36b24ddcd7d08b6360242dca1b0bae33fa20bc85b082d269e6d8826b1f1526969048995812e1bba23fd01b202e11fc6c8499180a210b24c6c0cb220926264c4836506be3a7a4c4ce011edd260650d85e1198925de80d8dad281211cc7b4903c92eb11cc408903c861b36b41868e2a92af00bc84c8260886310c47aa485b98b2255a26cc85b09b1226635b86c3113125ae8c2917892cb25843618cdf19f217dc695496199ce34042fb8d36818f1be437b8ce2815b031c0564957a51a318a4a2c29b15890ba62f082e89287178450a40ad99b634742fb80ac818f334406380ac91d332ec8a88cc6882f486c62f43df8ed216a409e83de870f105c4748945070e255c4a1932b0bae27724abcc750bae273a49fc93f233d253e28386dd0c9524164828c7b0ba232124a2c5d50bc6280c4f8932b13f50e1e1c389d49287320460a932b18f524fe20f8f9325a2012c2dc8cf1012202dc07184ab217524b65e885d7135124663e4876307e6027a483c9070bc617544b4490792ca175c55e48e98e8e044c2eb85d5139d21064978bb30bae269241ec83d12ee174c4ba483d8bc22bea419c9510ba6253a16bc3d105ad200e4d385d717811fce4dc85e1179d) (q (ReplayFast.packedGroup 6 0x15c3b5819b0e4a01cc1dc83b5062e02841ac873d0d51035e28384c71e6a0bba050c353022e05540a88649012e1714376408b808601e4704807f00ae0ed402389ed0dfe0f7403e81332626109a03ecf690e45015e03f83b50772010c02380791c1227b437f83dd00ae16a4045842700fa01d426789f108e2141439283170e361ee4378407d884e1bfc09984750e4a01f428683170141022e2d48507262e1834292407f876a010c02380791c120ee44f79313099d01e602386f50086022c3ba873700f20d640cd83b50086022c3ba873700f20d641dc80d7270608548628d67008e3c944f6877907ba096c3928317063e0a148bf810d020a4ef421683f709a2130c2d58355128a065c09b81790d1a01fa0bccfe908da361209bcfeb1f36361c7098f7109b60bb41664105820a04ca086c427026649cc39140d78086022c3ba873700f20d641da87332ade42cc3774079876a0ee404590c5008e3c944f680430ef20f741a4825b06ae04740a98155297609641488091004e075411f87ad0c4201e40c886f48117011c3bb83b50772010c023817901ae27b437f820307ba27bc4f8819f041208541a880f508e2202426284990052066c04585b5026e14ac9f5810d0faa1e720cfc3590e760ce419d81670dda00a424a807313ca1efc26a828c82f31e6c0238777008e0ed40cf83b922d604741a9820301ea05e20cfc357040a067c5858258833f08141da83b9008e27b408e811706a60f7437f877713e203d4045819f0b6908161da83b9008e0d5c4f6811d022e0d4c10183dd13de0a440eb824313b21fc42084203808e27320cfc097156604ce0c88844808f203402340a38b621de2023c121008e010c051898303360d62051c0430242011c23b86bb07721eec4c1854506b21dbc9a880a3029a0dac08693652439028e0ac81330e4a0c5c18f835505dd011e09080d71e9e0ee41da819f24da536c3dd880d0a8a16c44f989ef0ed61f6439d80a30dda0814023820302b108162b98f03039a480c838420393ca050a0cfc12108ed066e83e872481af085c06b4191832235ec2368fd6832311e422f8d7c80f3361c7898f4b1f3615a40188f5900e306443d5404d8a82063a021c0431c1201c2021c6ff076a010c026821700f2080c3bc83b50086013410b807100f216cc1014079833e01341a88215042e0d5c0218071076a0ee44f880f500f2066c3bc408b81160cdc4f3419b876a01341dc804313e2085c10a8351033e03d403883570b6601e61ee89ed000601e472c40f5815e144c21340799fd611c47ef884510121174113828b1c26400c7b88fb900f203340ab814f0c7a0b9c7898ea3200e03d42ab819b239d080e0eb83dd1411067e038804d06ae082410a810b8e1e51e2026c0711c120132045cfd71af611ac7ee4051a7da0fc2026c04300e20ed41ee804d0116075c6ec867300a2035e4a58358815b10944cf4051859e3d341dc83b50692096c028880d01ae02b40aa9073200a3fb4234900a81af19cc33782cf1b1200c406b8ff70216111c8398e151fda134c2358981200a18f432190091e2a067c2b482cd0f560b8c3fb82bb0406081414c8f9c821715bc1fa8453137e10a206bcd8d26b615ba045c7cb011502b60a88528811702b402183b9076a109c04583590de62642056c0430116017e0908358809b010c1da83dd00be01340eb82cf1bb23f8433986870e76197c1ac80ad1fda51c40c740ad88c211746c481552009013602f804307720ed4085800301160d644f8804c81170ee41da873b06722754a1284d5051d01361ee89ed1fbe3fac422845d02aa400a021d0c50dfe022c0eb90c5076a010c10b8215015a133c0268309085901361dc90c50116010c05684cf042a003402183b500e243140458217015a11cc1ee81d71bb2013426f835106ae12a406b87c109a214243b782470d4912a63b28ff5140911ce0eb8802809b11c497090af0f82131c302913d0c95010e03890c5076a022c0eb8dd907ba45642548043009a11cc21383b513220c262688802809b109c9ad83f7009a26442168359002e011c39e873709f6073c0e683090f82050c0af863f131217244b0896510b6033c7f189d6861316a429b857c8087431425483b50116075c021830908e70d6439e833b29be200a184c0430952022c0eb90c507720c2408e8809098a063a184c4bf031d010e86284a90116075c1dc847322d6010c1ac830909be03a428880730a6a1e52184c1d7098e063a021c473095201c486283b50116075c1a9804302a214a426f80e9022e144418487c11006134401482430d4914a60aa864e88e701c486284a9076a022c0eb8dd907ba14a41ac833b08e6552402a8795099e14d624b880288e711cc85785370f8114a625490c5076a022c0eb83b906a6045c08e87bd099e200c2688029048607cca13828c899f075c0c743098eca0c2480944a980e204841ac873d28f1017e090805e88ef1eec2a44247848e089c06281330ff9022e1da8071218a12a4056808b06a2082410a852907de0d5c06b83ef0936007a19bc47708ba35f206bc6ff13da1f041ee842708e2539c26f8511243e03a40ac816306c6050ca72863d004a39b2045c0710cc60ee406b835906761bb42678337092a126c039808b20ce13ec0e781d1141d13eea02864a896b198c82f86ee81af12a405683b500e2) (ReplayFast.packedGroup 6 0x7d407a8021101a25e49c98c86814f066c02c80f5066a048443d87630412206416640598336016407a8113014e085610488d301da04f4122822727a6056445481fe80b34f2c0cd802101ea029c08989cd003a0dcc985836b090a0d5c3188215041201f411f8243050a1cd414594df0b8e1cac09a89390bd20162142c2430e6a171ca6f860b026a0df40ac815f0c860272121c8311401044e0cd8113003a029c227835301da089c142813d06ae0564157872a82271f3c0cd87630eda044c4c38c208227066c07a80a700420aec0fa89cd04861d1c3a281130ba63262121c2430fd90aee15489cc814f029c0cd887b01ea0aec3b488a903d6090412281ff8ed20cd440c88d3027a510c2d181ff005210042c342bb81ea029c0cd8021139a0aec1b9c37727920f9c2cd85d706e50dde21a8929070e4cbc3b842bb85760f9c2cd859513be178c63342bb833621ec08b8819014e0cd407a836b090a537c39a873905750dae4948915116a49a448e40a78336029c22789cd06a7183c2d493dc86a326ec3e740a783360cd443d8763014e0cee1c181470521029e0cd887b022e206419a801d29761d8c1d183f30eda09044fd87cf014e1f24abf80c4814f1c9414485b5014e0abc740837502c10cde1bb837c81eb066c07a8215003a08fc19b89950dde1ccc4184337803a03d41da83099d8a1c9211fc2850e4907ae19a8383234208fa07ac19b10f60cd41da81eb003a2064090811706120cdc07a850713c103d6394934701ea131a0b3c09702ce00a219bc1eb076a00740cd833510f62064090811706120cdc013866b06764194376433b8dda52bc19d4337876a066c43d8819022e0cdc4ca433b939a0ce6367864a866f417c85f9423103e0df2184c09705761cd4a9884a1093e00a412081f305660c041be814702721efc1464301a57a510c2e441eb803a066c19a876307e61e2c3c483d903d6082410a872301421c5c1aa94db06ae27720f5c01d033621ec3b1878b07e60ed419a88190242045c4ca80a120be53b493d8027273a07ac2984233846609d4394873328461bba176c5070a060a8437787330f1654ec3c442a19d6e42fc05f829d8c4e1e3a119c27520ca398a0f5c707093e187c3df8235018900fe44888af133624144fe86110466241a00ec01d007e16240f5423f866a0dfc43d83b52322048a017c4d10cda3eea00ec3b5003e066c00e823f279600fa00ec2a103360cd41738763007e162400e8209048221ec9ce838306fe048c0a281bb064e03bc05b864f0c4e1e2200ec19b007e16243b1821710320cd41738021005246bc0178301053a4e741c1837f003a06ec176430183361d8c19a803f0b12085c40c8029005e46bc173887b0f160f64176801d03fe547a176c7890c2603143e780751375085e19a8117042e0d62173c76307ae45da150c19b007e16243b682a905423082171c3010ddd0aee2bd824127ae07ca14ec589044e25ac3e74217826a20c4113815e8247207c1c140a1812e00a47fa86ec807f066c19a803f01421d9c04d86630e7e04843dd40a1876a00fc050880d1359028614e820903ea066c01f8021066a028410b87410ee2236c44981210ffe351c203867d12662fe45fa890b0881028601f8521053a085410480a103360cd44f581230576126c42887f90dda0d8c399838307020914a2142bb90da16e2050c3b5033600fc050829d0412085415d42cd8f7616e439f90c10fb1085e2908873042e4bc4a9842bb8ec60cd4090811b042f21cc6a390c10f650286050829d042a08240cd803f066a048408dc7630e1e16e43d9813524020e041ec818281430a740cd8763007e0cd410a80a1023611dc29089eb042e10aa14ec19b0fd600fa121c7712726236c4498df519f6174c65d42058ca21bb2058c6530d2d00fe1da819b066a081401f876704924a9c991809b273a06ec33183e10d56030c370403f803e08140cd802106b6096c1a4823f086a1dc446d8893007e19945e585e1142e3b0c20989c6807f24f421a877111c2228446d8893048617842f187f30722251c5e3882f0fea194c37d8ec310a600fc8ca81ed0161090e21a877111b2415447088a104861fcc1c889471362556c41687f50ca61bec1e09111246a1a5a102c19b066a1d8c102824901364e7414cc6632aa10816102801e84b301d4062420583360aa40cd8021040a27343148927124617ac97b874525a62e244708485080e1e94415869c840b066c40c8021139a18a449192f711b6224c1028ec2848f25ec5e4424392b62dc211fc8d301da0914a2192bd1b4505960b285e10bae2b0210bc49b04121bb440c8335053a14bc09a944f29da04ea102c4070911080e2f292ee8337066c406819b003e010c0eb813725f507561d780bb1f960d640cfc73503be53020cdc56d03ae0ed40218af903361afc4e789410d09066e57c876d02420e7423b86bb0dfe1b4c82584070d0a21541ac81f502d9064639287232846009c83241799b42077ca738c3682cb259c2e98968826f18241ed870d07da4cca099cb7517e504365839532820b36343e9940d1d4a388a050c09710e5022e65f85e1143101fe17780b5111901e62f2869080af11f4235903f20e640b2023c1650ac9010e3cd804300f2382402383b9011645ac039807501ae133c02180791c120ee4023808b22d601cc03a80d700fe))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec37841cd8f9e11542da81cd226a11ba0e6c7cf184216d44bb41a38ae6422a053c3231ac62922044d097011100260048761014e18643c441a18ea608c43598de5248506361838ab0814f26b40d0800987720022023c2a50bc6276a021c18d071a0662004c04300121d7c053951503ae003c7e3875f014e54540eb86091005010e02180090ebe00740d181211a8e02b418882cd008d02b632d80ad10e5068e0e681a326710736004875f0b5e04842a287890e7209720d1c04303ad067e54185dd12a9010e02180088333245c3d14009877200240cc819f0346119426886850eed068e00483af033e075c4018009033204844c14199833227cc0cfc6d90011066600483af108105e60b48a7e81eb237449f4009801203d42b641058c6a0952004c121001103d60828009003a03d430480bb02f21c140eb87ff067205240aa85070dfe10247b48427081e221475385cf202105e600480f50176041400e819902f102ee05d819f1f9505e636083230c1205240a981550dfe05e461b813709a23da40eb89910b3e221427993e504fa29220ccc7ff01eb00241ab81990012048498980f5099d0666004812108e6002408e811702420074191899529a23cbc06c4105801204141ab82bb0242007a082c009024204142674183817607540ef81af2981041600483570f9503862e8895081b320cc2eb85e114c500261ac80d9001215b400e812d01c2041414e85211a8e4d44a6f4105820a2102070c01d025a03844d6852129be126c091c1d715e9038600e810501c227ca082c01d070d0386191812d247e03846b18045134903862bb85dd0dad02be8e9924902c500261ac80d9001203843bb865d015e25641f840e180120d64107801d0e923e4c0708401108214843e9841107ea1c8c39280ef110d038632e86ef2ade0ada004c0d906b207d400e80e10e9204141e081a31a7e215c5588c0316fa0024604410583ae34fc4f040e1908203641ac801d01c216d4a2288bb06c610442028d6c81c3210406c8105003a0d6491f80e102460f9c5d54123871a0632070c01d07da252206cc359003a0364096888f0246060c28381991f96038461b41998a0e0f8c06f82e30b5e0bfa0c1c35901b2048c00e888f025a2104304870508020abca6f4123803a223c91f8323024610a47c1813703ae29246b1916b250a0d7428484c6824721047c184cf07b6182409686ed093e3f2c39a94c1039a05fc0598e0e81b30d6406c9313003a15fc21a884081b300741ac923f064611040c181230202358c8b5819906ba02d405980b70a1203641b94123830600742bf8123086b18240d783db1ada171a091c1d70245060e00e857f0cba1fec21a857f10061feca668323247e111c7be8d63097606641ae80b3030615dc2cf8817071a378c21d8b26888f15fc1c688ac8883007422081d71491110600e857f0cba1fec2148435826e35b2214c01d0afe007a1e5c3cb150e29d42c58a6c88230d8c2e685cb0c3e53921fac5e90e450fc632e88f90ff60fc424f83f488034ba425243f5816a143ca1943f19d6e274415b43ed8bba28fa1f3cb2d18062f74195c43b06550a763928723283a465c077941f05390f8e98980f4878329b42f0895c87471b449e74391825a2692070c1cd01c10e1e47a8d4685431edc4234009860e0022119c72922fe3b142638053132902be107865d11f208cc05782a086ef3e4c447423384660bb437794331d6d09763af8f7304ba1a8a021c4b5098100760218da50039010e021891300390dce3c984c286d74a1c63241a58ec606921a9c78b07b22302171d09309564c6406187d0848700bc343401d8486007401d801d0ffe2bd2121c01d1006203412142cd8242261215dc117023a075430481530f42192c34384b72a620abe0b987cd0b950a163c984908487007499c423f88461a1a053c709014d085e33580a0842b2b142e98ac8841313643e740c1aa6212949ba80c11b4217220ffc7330e6a0b8c18041eb993e32fc21d8c2c83371e843414191881e0f8a0c3d3d328861f5c1f040a7814e1e2a0bcc60902f2172439a8fca82cb061c69340478a42011c6a3412395622cb46018bbd16fa14645f38c090ea61fa2089c67b1d42194c69640f58d4e09d40c887330ddd038639a94c081af1bbc3788669094500761dc801c815f127437640a7900a1e2200ec79b0039026e0028164805f46bc8df401d803a00bc04d843d00861d9c12494a6805f0ed4053839d005d016618f82ee805f029c07a819b01da0904122802f042a21ec08b81fe805f066c19a80f500b2029c0768241005e20643b4801d089e188c80980af048a0d5425f40a7814e20340cd80a700b20074090887b04121aec40c83350e1e1dbc09a92010e46142c90e815905161c92053c01d00b2066c3b680a70b12308441181d11032024406b40a7803a01640cd8819014e038406b831f0a8d038604880e10a8d036661b84aa814f066c40c805901ea008419a801d014e10d43b885e711b617ac4f0862903ea22c432a887b022e276412081eb0e6a1ccca9886e903e5029e3b685b51032008419a8763042e029c46d88930bd627843148f5509a20e640fa802910f60904091838306fe06ec3df40a78ee23f0c3a38cd90bb2326202cc059073a029c0cd80590b12206409085450a460362053c0a7086a066c02c812110f6) (q (ReplayFast.packedGroup 6 0x1a1c39c8842835f0f246a341a382fa1f920cfd2f515dd06363b69436830704f42d4815e82d70e3c54e416389ee1bb20adcc950b1e5002072d5331aa636541fb86c881c325cc1c7819881b704f42d480da81bb55dc072815c816709341ca932327b202b609c87e280bf037402f40a78a0e0ce2050d41d0e51017e3b6805f0ae2027a02fc043031e010c02387ff1db9010e97d805f0e7a007409094790085027e00e85770bc2026a02fc05f25f5026e51c838d163902260e79573037a056a01ac18d149100be1da802f087a00d201fc50b047500d600e8009006a0e7419a813d0ec6029a01ac02f087a0ee400e8035081202240048763006a007404d803f05520c440fa8c21001e248c3a285e68137026c004802f007e00d400e8089025a1d8c19a83f301421c941ab80452186058a04dc009007e00d400e80890ec60aa418885b4811300243b18335007e0e649c283f3034a02240568fc9013e026a056c0090ec60cd401f887b01120e649c28383028e02ca050c2170e0e1bb42df873e811300243b1803f10f63f2c8e8403f805e00d401f808900121d8c19a80ac8113002448c80090ec60cd4abf9385003a0fcc18c8383111e04b42d7814f0a621f3c9429097011213641768274807f002401783f3066a06943b1801d10f6060c1c18149007e0282059c351013f00243b18335006a21ec090823c807f00241f98335034a1d8c04f403580120fcc3b1801d006a0c64418803f00120cd43b1821f041e064a01fc03f00120cd40178763015b00741f981a501430b343c4403f806a0d5c0048335005e1d8c1f981a5013e002419a8763005e55fc0d2801d07e600d418c883102fe087c10780a110de00fc30493190e1500fe0048763066a00741f98035063202b4418803f0ec620c405940ad801203540174035806a0024506887a806b002443d812107e6007401a825303060aec4e8403580120cd443d802f0ec60e0c0a48918805f0ee401a802f001203b409e87e1049a0cd400e80ad02d6089c112811d00a603cc0ac8573253a03843e7416b80120cd401a802f01da09340ee81df10f5038626c8561087102b60048335006a00bc3f0839d14d2149c4f0402f877200bc0048763003a02b4113816b23fe04740d181c102bd02b600e802f033e223c0048763106200d407080ad06460aa435a8d63099a11120d1c03500121d8c01780e1015a07320cfc009066a00d42668a6882d7002401a802f01c20cd40d78a68815b00740908311015a351a070c3b9005e0d5c01780e1044e00243b18e810f1208e40af81590c7e068a070c0e106ae00ba070c009066a00d43b1883101c20074017816b111e14c41918445033d05ae32d803f0d0103860048335005e00d43b188310d461ce433387b30a9100be01a800910f6045408b802f01c2093441040e180120ee443d8117022a1d8c19a837f01c20cd43de81db03e614ba070c22b055e0a9204dc35101d20b8a017c00910f604844f08035001221ec0908335022a045c1dc80e102d6099c127905f003a0c8c0d287630f7a031401787cf07fa098404d861708dd026e0aa84d91012026a0b5c009006a045443d81170ec61b92070c76314d2196c12182af09660e5446840a784e6149c0534035806a00243b1801d066a04f41398527073a029e3f089e0806b002400e8035075e038401a8009066a1d8c43d81210772060c0e982a904121344053823d02d645ac5084209801200d40c182a913fe21ea0e9c009006a060c43d8121039b0aa42da418390f604843b18183038308e43c54183866a00742c282730d325042070c03500120cd40d28763003a03844648319043e161406181350f221c443d085750a5a1cfa070c00901bb21ec08a81170335029e12581de806b00d405380090ec60cd41c18121028e05243c480dd053a1f3a053c0090ec60cd41c18035028e052408e812106fe0f5c418835b003a0d241dc832301c2060c0e0820f1d6e358c1e580a1014e086c4a641c1806a047400487631062066a070c01d00120ee41918763066a0e0c01a81470242067a01ac009003a21ec1dc803501c21b0444781c10552074c02981cc83a710b40e641c1803a00241dc887b01c2223c01a83230ec620c42988387008a067e6b180d881c3002419a887b0ec620c4107821f01c2064e3d0857a81c3002419a8763106221ec01a803f016721ec10f820f003a1e842fd403f8cfe00ba01ac009077221ec3b18335003a00d443983110cfe351a01ac009066a00741dc832310f606943b1883102fe00d4022804b00a6358c2a5886f0b5e070407087ce806b007417c86c100120cd443d83b906ee0c8c3b1837f07ae3adc0fa81a5106205fc1c1834912760e1c0f383e3050a1e2446f85ed0166189c04881d309c60bbc104854b006a101c76e803f0cfa067c853819304ca160a104c14f0a7e0822142c763282a16bc47a8789015e0a121f1c00910f60be400e83b90721038600080e112a50f6e2d78e3e85f30074004887b07720ddc3b182f8875f23247404387803a49921b9c76307b21e2a17fc79306e61c6432740359fa239ac7d88ef9006a38aa171c46f0f9d0b3605983210f5d02ce059935e855f3f1c2df83ee854b1d8ca768e80853b08f44dd416b8f9e26ec0b584750f9d00261da8008831b0634606425d991633e42438d2683bf045c08e802883ab) (ReplayFast.packedGroup 6 0x50042c981f90ee2236c44980e10082236443c905502360bd47d58407034a4ae42768701033506963b183b7135a14842688d951a8e06bc86d8149067e0e0a08dc11b0ec60fcc1a9404183f201243b68bf12802164c0d2804103190696010877111b6224c3b682f50caa17747a84041804207e4024876d17e250042c980e10ee2236443c90550082046e95c87850bde0ef426b8941072e0f240948029026a513c319404180920384a1e8763034a046c20c93bd08421dfc10d81d505c20714014804110610716011866b03920ca40e284c90a7e22f210dcf23055a20c4014411b876e046a0d2c049004207e43b68bf12802164ca1e877111b6224c0fa81a5080e01ba0d2c049076e038408dc269135903662ed8216809301242b6408d8ee2236c4498df50c8e2ee2024c0d3209607e4010877111b6224c0248af9011a0cfc120820703920a3c148821b06263eac20382dd14210236010804915f20edc82581f90ee2236482a808d00aa26b426881af080e2e2408d8bed1816301c06c8bfe82372564399839f07320914418408d80422be41db904b03f21dc446d889303ea26b426881af080e19f2024d04b03f200843b18049067e090410381c907060a440a3814f0a9639ac7af8407069a2e2457640498f9e1d8c04682cb00860154387886500920edc08d80290d7610641b9815513861b543c440498092145417381a501890156039805482370d0409a8119034a165a046d04b004207e43b888db112607d41088af9011a0edc08d408d8ec60084024851510e60b9c0d28651018a19e404684072aaa06ba08dc3af0682046408d439588060fba1c3c5df042d099e464838284771d0c97941ab8ed216a409e905b0b02183c0d5421b8042412c9e1839511b102de133801f016e086c26883cd25fd086e18982490ece20c41a3828d00e61ef41f140b7803e0e1c33780f10f2602dc10d833d092608ea10dc3e127b2086a1c3c0bf079e04e41be83b10602007a133c249070e099c3e380f18f2603143ed808d01e10c361e7813906fa4f4c0b0421b861a007a0bbc5af010609243b3883110ba0d1c0bb83e307b20cf410d88630e7d0f661f093d302720f621f1c0c324f90f66124932302c20f5e039877e82ef09248ba93d9067e05da1e8c76710620bfe1db83d0855f09241c382af07ae16bc15482670f8e020c25582fe87af54d4124876710620f464d683cb8a42134421983c90fcd0ebe1a384d11359023e57c85af0086084410382490ece20c433783470e1e4b8c1c24055811e047c2108054873f1c3c1cc8341026a0464a3781ca87332504014439590f2415482581f9174e302c5f68bd917fe1e142f7843b077a4e942af438787b221aa1c2c10d108102a61f080a886872f1c3fa8bbe861b554c06240d9a6f2036217cc3d124890bde39a87330a8607cc203829725890ad645e8975237a0c32024c521009103667cf88e10f4a228446d88930e86194c6fa8ec3260a4a7c37d86970d2a122c89f84ca80931874621403392821bbc15a8028801322243b68033009200bc06c92c705ee0e2c2ee800885ef1db40198049005e240406cc76d0066012401782f701b20e2c0eb81371642175c00440d98eda00cc024802f05ee075c09b80d880931db4024801d05b5032624d953280671db401980c9003a15dc17c838d0bae28f217cc03305f203241668033003d0b3600e839d01ff04842bf40c980662c8407f838b019103fe01980d981fe2c8203cc83d071e0362019c2f70cde01e40eb8385059a00ae29083b710a200ac1a1817d023e20240194385876a32c2166c76d003a4adc47d801d0eda4adc0eb807905ee352c16683b70b1e3e7c46d85e111fa0e1c54f409f84ca37ba03cc2f703ae126c03c82692a66101c2c48f9f11b6224c1c2895880f31db404f81d70ef60bdc3b692b70bb24b1c6a582cd0b1e27b403c4387912617844b78175229101e603c88ea86ef37fc3498e1c80571aec2908d47025200aa1a8c5070936130c16e87288687148420a90b8840b126c1348407040a19d217cc6ad0bba17444c542f785f20bdc00e833993822c6a17cc76d05ee00742f1857685ef52fc2f19270834f49b4a5c41638e72058a031c2412739010e07286c725f6210417b8af90b5e36542038521034e010c1ef802101ca043421592e317622e645dc859500c63f0a17bcaf900860bdc2f18841055226e217bc04305ee1fac97d411191a6044418180ec85ef010c17b83b725f621042f185af07be21046ca84070e8625c44b189a9101e07f448142f781ca4bec14e884085db11ec25742e3974a2b7417b8aa4855f1d8c1248298801325c400489b880870abc0218cb0855f0abc3b6801d11ca158a166cae307162c7a15dd30508b64652157c38b13310a963298895113e4ab46fa429d8b5e27dc7c141ed8df607b2088c2390221068632981a08437199c10d404f804a013a142c01d073d09ce00e943884c3153427840838a46020a121d491005d08e6a3f802e84571dec45b40f98e7a03e2112c3872495086e1a1892a842f4bac5de420981fa13f20f6c74703d9077637d8f6483a74ecc91440fb8a42365421980fa839b181c24f87d283832f645ed8bd71762239c5ce419b94860e3c57540e595f24bec2d7819b0f960394420419ba5f6070442087cb0335068e9b58542833710940d1819a8383))) (q (ReplayFast.packedGroup 6 0x1cf405887c90f120b9c30980c503a22632058c5af0a9651e4a43801d0cde062c43380c70006090413493d903ea078c1de80f7034a0a4c8b580b1059e38bc7d982c51fa906967c18f5b010a4ecc1ed418b9f06521c0234175823e0f243bf8241067502b61038241121a02b20b6c20705bd05ae09a83370395057e6d2801315e9056e224895881e70dac69840e398ee10ec646406f80de0a42070cb8b1602515c67f40b18e7252e40f186ee815b090488393d9015a0ec2037c14f06f901060b58a20802719bc020801300de02c41ef801e816319bc020801300de15b2031c33f00c501be0378f170e4e0cfc126939c80df147c2d2813d0ed2010c079822480d70ed4283801d0fd616bc3ff812d0466037a009c15f00d601bc07093cb003a26f4010877111b6224c020801f002617844b192df1ed9004e010877111b6224c00e80410cde2a9c92193951eda2f1c5e484070cc63e5c85c801301c6439c43d40139f2e0b5400940af889a1ef4059406f80d6038419a876d005e00740af8041004219bc3f583b5024207d403785af0ffe51e443388bb0a961cd439c801903c204e420380af06fe0fac1de93f923224d0c1ae8d6307224c4c33e818b1122225c82a88e111fe08ac7cf84170b2a29ca037c15f00d604843f581f5076a0384010806f01621dc49c988db135a224c102891e816316246a989ac80df01ac0af8041003a19bc3f5812d03a901ae03580b12802056c02080210e8e1dc446d8893192a19bca1e84130bc207dc03740b180d6010401093cb02ea07e43b888db112621dc17180b1034a2baa058c16d082602c20bac1b300d6057c0ba82c7003d05d6124817513a62b820bac04100424f2c9e188db10ee224c05881c1082605d455241c1847600849e5876700822a9c0fe939305322f22058c0b10cf906ce035856c834b0da4570416d978e4e24553412995ce176457040b1838219d2035c0410cde05b411180b100d605b4a008747004250f42ca8771008204a40cd876d17e2236c449866f270e17740fb41298082057c4d68129259e0eea0b6c0b102be01040e481318b5e0354283886710464c5c0d981d105de139c068862f1f060eec0a28c68816304c4a00874702be0104010943d0b2a05b406380b10876066a0b6c77111b62094449876d17e207140b68677080e26b42ee872f1a8e4cec4b8413184b601040af81c90b5e219c12080c7026209a40fa81e3045a0692108c5af10ce090419f87630f920b9c1c18793042108b611687cf0b2a24b2116c5f5045a24b20d2c08308aa07e4020802106b61dc47c48fb111b6418c4499111034a19f43d4840702160ad2134c28f0522086c03a8545010a4f62098c2410b5e01040108f8305a63654203821b03ea078c33e81311122225c449889b11c223149e185f5045a2f5c5ce8bdb17b21a742318653232908b62ca8ba90fea2e9210dc28f0522051c03a808506f908462d781450c9d07268258021042207e43b888db104a224c10d8677039237d4397810f069e2baa10dc041043607f46448ae68437258c2ee8aa88423057c3b38249106207564d681298a420f2c09492e308660f22094c521079604a419e844c839337d433e8beb080e351c2e88be2838b19bc4ce415f82be4bea0e0c72d03fa0d3429e8aa682bf01043378af90b5e057c00e87eb024223d42a5418d8c9e4efc324415f95f216bc33780410086069c6ca884081c31db4017823a80830ee402040dd8ece1dfc1bf8381049a206a05bc22d274902368e9835d01d2131a03ec0dd02bd010600a807d28021d1c0208021011a50f42ca877111b621dc05b80c7192a104c28b853d0bc205b41a68970818f1d9c2d7885d0d46093443340b7a87a16543a3876d042e191c0fa8042811b01f43b68bf12806008403e94010e8e1db45f885930ee2236c4498041011a093405b8017004a04642dc840710e23eac33182f4816f010403e876d17e20bfca20408d80fa1db45f8944107a2010203ec0410ece0924418807d091a0d1c070407d80fa01041248767011a02dc046808f855e05da046c08f25f501f62b68af9008209241e8406ba626010a020c015011a066ca00804100d607e4010876d0cde50f403e85950876409c2d78c9516fe104c17a9011084e0d4400f408d81a601ae0fc8041004201aca00943d0b2a1dc446d8893011a066c329843b1ea202c42f08c94816316bc041836e811b010c0fa808c80d701ac0fc8021018e4f2c0c693c311b62384449887711421e940e081f5016207240e28bdb1796145c2f0853d069a25f20e4c67108262f3c5e382bb179507165c486750d16194400f895917fd02c65d48bad174a1bec05882a3253507060d281c1082601ba0e0cbcf06862f2a0d2cba924aa2e920c6c04100d6031c08dc2a9003d031e063805584220152063c04101e216bc041845500420a1c3bf8241040e0b7c1478291060a042c203811b018e16544678ea917fd031e5ec8fab112623145ed80c72535046e5d48ba5082e52a4345410b8a861af42a540f18b5e020c3b187c90f12184c07882e7009208443bf406b8086081c10892fb008607d40fc8041004216bc387810b050e150c08c84070f320fec33e8897112623844628771101e165408d806b0381046e33783848083005402040e1a73a0f5c1484049848a2072020c049031a0084024876d17e2) (q (ReplayFast.packedGroup 6 0xb2039c0db009e06d409e85a90aa2060c0398029061613e20d8c063036a16a40d885512a2d06c603981b0812b168404a418b9d3a0eea01dc18b0075069e64f85e113e9064671194cd08aa0ffc2e3403b9b4a00ea089d4cd1ed2044a0c5c0f702ce514c585863881ef002c07b8da5128503de0b3800b01ee2fea0bbc6b703b902be6308ad319ce34bc5ca8d33087602ba0b3c56d001605dc0b38be883032c2ca2f81b082f329041c78ae882ef15b40af81678c762be20afc00b109d044e9de84be82231d9c9aa8767121245649a98053296d03be3a68781294a4caa06ec65d28c102be14d8fa2814f0eb49de868080271d74009404d809a094a04bca91151629445448a71205629ea026c699045d011620d84230efd004e7ba8628801f18a4005c18b02be04440c583b90016057c0c58da5001e004c022804d0cde00bc1ab809711ea50540c7409786ae0ed40358507111e4a14263808d00961cc404e80dc809b013401a8323076a0d5c04b818f0ffe011a04bc0c7270619bc447928507fa3e547298fbd0a761a3a026c66f111e04b43b383350cc61cfc1f7804d0302063c3ff85af20ca1912026c49b018e14c2022cda50316004c0058335005e0ed443d87eb022a045c05788211005002e0c583b9012e062c1ab809703163694017800f002619bc00581a70e4a45fc337800f1b4a062c017815f012e04b41da800b0026069c02280a7018602fc44781f50e4a46449ec94791006537c24284a50a82101c0898891115e260437187b5100e2e5c2f08c82808b07842f8400b83160ed404b815f1b4a00bc007801301de011402680bf0e4a46440059424809b00bc1da80ef02b61cd4a3c81670096014c02641678cde0e420adc335288e05da022c013001e36940c58097076a03bc33783231492358c022839081df19bc8ff88c90c56014c39c87330a92200c0ad818e812f36940c5802f001e004c33781150772025c0d380a7016a03bc524807702e103be12585f0814f1c949818722812f062c43d8117077204543f583b502be3694017800f002619bc0d98735012e070405389c503fe537c24f849b03be0df421782b3028a04e40a480c50c92193c204819101de1c5c01a8fbc814f212c0b38027056605e4053888d0e4a507425140a7814e4ecc190872482f31b0401a83231e5e3b6c4ae81791465059e0b390bf28460adc1be80bf018605143178725091d07060c5811510f6045c4ca40978316045443d8117012e003c31541b390f6045c08a83b5066a00bc0d9837f070604e43f189948367025c31541a78d8200d4191818c834b09947e9419d849e0dd49b6418d859e3f520c5cda5002626dc0098da5005a004c6d2818b031a0b4c0ce418d834e3694009800f031606340d2897e831b004c6d289b7005a06340d3818b002636944db866f0b5e0edc989810d0339069e009800f1b4a26dc95c8c0d005a062c6d2800f0026069c04f8c03018e06520d3cda5001e004c524418d831a004c0078da5136e062c0d2d313032b178c10b418d8026003c6d281fb0cde088c191803507fa3d120c5c00f1b4a2fc40098da511a9061637c8fa082ef0cd41338584813f1b143a586fb054a231c38f8271013d05ce7a2827d1ac2474c0a7815502ae37e40028e851c921034780416d8bb22e6a05bc3bd016d05864af89e082b721443fc83630372431c1c04119867e05b2085c607092605ca07bc5ad21a1021632995110fbe4a5202bd4870552200a007c01300ae003c042800f290e004c070c5e1136d02c60fe8dda810b521c5e6400f9b4a015c009800e80eb1d8c17c405782be16bc00e805701aa01d443388230032090403181310636081c056828d02a251e203ac15f290e004c2d7866f00ea0edc086804680eb004c0af805700ea090433794870b5e021408f811907921c3c2a1879902b501d633782ed01aa062c03a85af0a420ec409c8145031901d6337818b00ea03542d780b10a8501d617680d50b5e01d40a881470c92193c1be81bf0a0a03dc31740b18cde00740d39487051a4b0c18f830d018a4b54023405782be004c02b80b101e201542d780830efe219c0b680630482081c337948702ee0b3c0018455205a411414880ad28f205d40a382f71d7a155467240b18026057c02b94870b5e19bc042811f023203841e4870f0162150c3cc810b02b7011c12285af0a8604343e18925067a181c8d780c506f613ba085c5af290e19bc1498075028e0df402380f7821a1f0c303886881c3009c103926d1afe05d2058c66f0e1e150c3cc8047021a1f0c49286070fb502167c1804680af057c00980b102c2084433780c7290e16bc43382410162020c08c801d000609a40fa81e303ce015c149807522d605440a3810b06fa101c1de867d01ee224441b808501c2140432740e1877a21a43778185059e12ac0708efd0b7640ea042d48702b60b3c7968e2f032a26da02bc5af10ce09043379487018e09a40f381f50006018c058830513d20a2c02b81d3010a0c9c9ec80c3284a150c31782cf080e411c908896080af0c1433780030b5e056c6ca82cf080e41149088db300ae31820b0c01302be521c058801d0cde16bc0238521021a365458387c302c2069c492860704360a54122825882c3047c2d7801d021a36543e1833d0856069c30391af04360dec14483c702c102c62d794790e6a) (ReplayFast.packedGroup 6 0x13e47a9414803f001c1dc8007003a004c360800b0646007c0278055023a01148ff8d6302aa12042998bfa80ab0074027888f00160c8c01783b50c52015402b928508aa22ec031814b06ba03a432740639ac626ec5284057911e002c1919285008a358c0a7808d06ba0df405a818680ab002c1da8629003a013c447812d06461b0479191ff1192089c18c804b00a61cc40618bfb02fe489c000853302dd00060008643098e2452027c00b003a2aac19186c106b621ec08a800f008a3cbc7918005013245ac3c682c304ee05ca022c9550bc2299a00fc007066a048400e87eb111e04b41da8323002600bc0058455003e1ffc2d79479282a1cd439c87d900ba022402981e306fe056c9fc80c300ee18bc3778d63012d007e00381210fd60ed400e8323002600bc005801f0e6a15142a480532ba229046b18157029e015200fc00700161fac00e83110541004e0059487002500064d780011745005650a8b9119f209740b281691da5001e0038015290e013c02b808b070e002c00a9487000e02a432d801f0d02456410e8cf50ece01142bd85d300f1015e0058015290e001c054801f0b5e03ec4e580790baa085a027c00b002a521c00380a900ae16a409e80db1e2e013c2a8807d00c5015e0038015290e02b404580570042038202bc057000e0054a4380ad0116007c03987630f9255fc1f980c503a2253c1c3407380ae0054a4380070bf2023c056808b00ea007c95c83b700e60e1c2fc808b0b1a4c642f28f8d10fe238c7cf80e080e70054a438007070e00540e89487000e4ae42c680750ea2002c054850700e64c5c2f28f8d10fa228499582f50cba50cc06887fa80e700540e7801f290e001c283809d257201d43a8814d289e0df479186ef05ea4cac451887f0ab201e4085831c80af001c00a9487015a022c03a85f9011e002c054801f00e6024c67a80b725721d8c02b8386816f145c05b80e0815b002c00a9487000e02a409f801e815305e45fd40938d121a0410e820c802b00542b6408fa8022f7200ac015000e36945f8863b01b1016e02d8054811732545e64079a5762f9a03ac19b180501ce0cf8c0c80c722ec343405b8faa053412984bc80531dfc014405788360114211802880ab0564443822727f20df2020c7390cbe0102014c029026a20c4a08838080831da43bf814100510056003800b02f20102003c01f002a001a026c0930151001e00f80d3000d01066d2800b11aa342a003c25b003e0b040208213000e013402b802101ca07e42ce93cb00c61dc446d88e111b222c445087a520aa046c039807500aa2f645eb86f705921b9c02d898e80eb007c020821301ca167441c4073803e010410980e50b3a1fca02ac01f0082001c02b81f90042084c072859d27961dc447088a100c601545e38ba50bc2071202ac0550a2e178405b89a280c7007c02082130f95015e0268057290e303202bc01f009a521c02080070426018c03981a700ae521c03c8d310ea233341678c65162203cc69a89d70a2e1adc32b819100ea196203cd48705e2521c37e808b0d6e10ec03c808f0d0d01e622c83ad00f1023e22c93bd0d6e10ec03ccf5315e230245e6834b0cae145c32c407586963d4a039c063009a521c020818f0cba25644014063803e0134a438041042616bc0d980630346109420e86390efe0904a2682ab054e01cc05694790182011a039c7630f120dfc1c182d10c2608d428d4063823219749378638809b01342b64055973602e45e4404d803e0104109859d01c901060988041001624f2024c517016d010600f803b011e007c01d85af10ce081c120833f01060154005948717aa2e8c5fc80f100920a445fe80ad28f205d40a3873306fa07cc1de82ab0602033c5fa8595253d00ee005815f17d100b6083873e803f002c0b3802d003e16a401d81790502456436d403b8076059c00f813d0b5200b40218063119a06ac039403b82ce007c03181b503560f7c2d4800b009e1fb406d81b0803f00ec016801f02ce002c0bc80e521be4baca0080210eda17e408885950bbe066c22a8c95087616bc813401f803e002c016803b02f204440b380410ec60fcc06a83bb05ae013403a4041805a00ec00f800b02f204440cd94010eda17e42ca81670a0e008495c81831f3e4c649f988d90bca503c64a401f805a00ec020819f28021d1c010876d0bf2165495088e10f4a007c97584f50e420c1c2f18948803f062c016803b033e50043a3876d0bf216549508041001605e401092b90c76325403c801f0cb603dc37c895905e903de47087a526fa26f201dc167007603dc585931301ca08640e440f781ee04c600586c681ef002c01d8167135e04c407b403b807600b40b381c10086086410581c98c724bea0e0c03b005a00840b393570366062c0e0801fa7964f0c47088a10bc2007c69f89b5134607164d88947017226ca0e0cbcb179e2f1c5cd8bbf03da1cb405b41b38b5e23b205bc7470b2a4a8446c887911c22284010843b253e1bec2ae80b70d3500ee005802d17aa2e8c2ca89af0076178c5db403b801626bc01d80f78bc22f1201dc02d0042002c5ea81670b5e031c0418bf508aa409c21d8ba2805b00ec0b380f7290e00b20cad197283a18ba016c9b7005a06520c1c1d1039e0bbc394941d283e477c38d837d026a05341dd864523b64cfa016c9b70c76)))) (q (q (ReplayFast.packedGroup 6 0xdca6892ed0d3e0ed40059369015215dc03b8d830062205417d80230772469c8cb90c3011a3cc2018c0311f3207647db93ff00e2526a03bd2ed007600dca68869f076a002c03b93ff0772288203bc2fb01ce204a01bd4d1007601dc976869f076a025c871881505f602a401182770772469c8cb83212606430c04680e7006d025e01d807725da1a7c1da8097247e02a413b82710141025e01d807725da1a7c1da8099014209c404b80a9a5da00ec7a480a91bb2017c2bc4097a9a200ec03b92ed0d3e0ed411380971b0502a67a480091bb1028601d92ed0d3e0ed46bb8fb7044e376402f809d801215e204cc27d05063f4204bcdd92a2a075a03bc09900ee09f413b80971e85026683f924080ef026483f825504ae006405a8076813335dc1388d5f012f41fc91f403ba10a00ea02ec74500b9024e3168624811f16ac42f942c811b0ed40bf408b89360efc34886f10bca0a5c865918d0741022600092b7003a026a03ec9b70002178495b4079800215e202ec7530e962db2002c9f900ba001203ac001256d01ce000925e80d7138c4264063865a02f202ec47d08d63f9202bc05715ba017470487ee80bb000458c838b1755015e00080571631016e0908ce080af2ea436f80571742000400e88171756016c2d8816c80b7000400e8817175628d48428bad0e9e41fc5d286fb0d722eb400e8a3500024df446190550f060ed411b40578002007440b8bab0b4e268c2f080ff173501560008cb0809f0004976404d84da0a0c6b240498776010e1a283b280430084391402d877607941d94021805a137c022865d1efa1f2c0219071009a1434ab3956f0a42480c3dc81ad02f601241288649061216b4a8a8020809b01147be87cb09be41c4021865d2ace455c287920301d201340f087b101fa040c0ac404d800201147be83f709be19743e590712ace1484021920300924284352802d009a028c3b5404d808a3df426f865d0f9641c4ab385210086480c024875b009a082c10792ec809b011432e8f7d2ace0fdc27040498e7e425c08487b0808b4b949ad8c5a8087010c3cf87248087137c7be90710c164dfa020c58b026500b6016878f09ce3df4391872520e2187c3cf402da55200b201dc02f25d900b69ba878e804300043b5401f8002075a00ac1e304520074904400f932617842ee800f168a2d845ac8b39093604dc2908d4b0ff22d3c2f2801516ca10ec00f8b6b06a20f1200fcb6516da0afc376865d16c50056007820116b1003e2eb8992801728ac52540078c7e528a002cd7d08c63602000c001000e0cd4002939b11a603b41268f2503be0ed4017800f06b1001600087690a9a001c19a801d06920d6c00283b900160a1413988d301da0e7409e866103d20ed402f8fbb1e4a436c0178215009a50840cb9169010204bc3ee88350725002e19a801d06b2083c10f80410b4500160008007003a002c142827311a603b40f483b510f60ee47928aab005e03aca1090e708120012000c01f0ece000432d8007066a45644848053041e15ec987802f14d21ecc1fc8443005a0ed4007c22703390006003801f0002045c08e87bd0ece3494003801f0ece00040908335047a003a000c007003a007c000930f005e0cd41da83b900421d9c1bf94210e49003e003801d003e00049878117023a076c3de8121001e1d9c19a81df0af603e41ca84032a1e00541dc888e802b0cd400583b500860ee425980148043002c003801d003e000498783b9066a0d640968767076a00bc12795d1044e0174025819d0b3204e440089150622243a000c0070002004e489802e8003007c0038335000229a4009865b066a083c1da80b28027001c00f87670002004c19a81df235e0d5c3444013803e1d9c0038775005e001c19a800106b2087c107801f0cb61d9c009844312ae4d0a009c01f0ece0004003833506b2196c1da820f044e067401687d90d01000600383b90016001c00e800102420114191801f066a004c01093228027045c08e87bd0ece0cd412689570d410006003800b0002090c11c86288003001c19a83b5003e1d9c000932306fe04e41f080c30ece1b843524001800e004c01d8335003a0ee41ac812d076a007c3b395d1044e417c02e804b033a166400e83b9066a0d6409683b5001e1cc40bf800b0646223c1fe8bfb0a6605bc0a680010dc22044274864a8077001c19a801d07720d6400f803b018e013a01dc007003a0ee419a8359003e1d9c188800b054100860a38d62803f00840038357000e007c01d8da500be1fac0c7403b800e007c01081170dd50086003801f066a0d6401d802100920cd41ac801d117604d43754021800e0cd400f803b00424c4c1ac8049841e087c0e440299ed2028422b40218076007c003833506b2083c10f863925f6007c00383350076369400e80a7005e16241ac820f043e18e41dc83b502021bac01487350e661d0402a938300ae00843b888db1162091c2f089470fe626d44d180491361015e191803507820b3c0c683a3015d015669f862b02d500ee02a8007003e3694017803b066a0d641da801d117604e41b180570e6a058202bc007066a0d6400e88bb026a087c017803b041e064c4f04055800e007c6d2802f0b6a00ee19a8359043e083c1da801d0e1e3e4c2a2805b026a1c4200fc00b127a007c003801d0fd604841dc803b00d6) (q (ReplayFast.packedGroup 6 0xcac5ef401f803e382401b808f84b6013a01bc01f04b60d240478097000200dc02f821f041e18e448d408f9c12007a021c0430b8d012e12d8001218a1dd43bc953d01261cd4399872321221a049ad808e803f007c12d80011646177402c4025809600941c48001132d00961a4825b1c120092025c25b0095024e04c826d04be024c7b040999f1609e4141827f1e6635a483e8f6680d7414c0354093934e3e2c83e81a48123028c046ce090ad9021e0098913009d01f63b6807480f722042b5400980020022026c073009a2c3203bd3b504c233aa038c203014901be4e5808301ea107c08f8d9500e101ae010856c806f000401b406580020ce202dc00101350166000857680a7000416d405180022c82026c0012599012e0009368809301dc587404580020f9201fc6b70905005e79285b3290e193c324805120de222c00b81bd028500f60268d8704d63dc201ccba106562f4a017c6530df623bc47888f31126227c3d2868b232a116c38e402d805a007c584402d8eda00049634025947e0004a698b22803f007c3bc40218b62016a00fc5b10ad9001e175800700423e0c304878f05523f2c39a94c11c3206dc3f08e310b8e53343999283005e30dc3bd85b7007e00f40bf8e770606005c01280450f9e007c01684b924a500b631883bb0dde0b040eb92e5180612b498c8003126e154c0d4802d11064554024808d0816021c01c8e5c80930ddc7174045807e13fc00386091f961cd42e38733186e00440938680807f182401080070f1e0aa47e58735298206dc3f08e310b8e30dc1e987b901d20562016c5ff0bfa10dc26e902c804318247e5873529821e3c0db83a71b41001e30480212a2600b43c480bb0e6a001a016c6091f961cd42e394c1005a19143ce83d30f1d00b60a98021800251dc7e58735298238647e586090e664a0c0178f830dde075c03e401f896e3e1200ac6f900c9004600a9313003e00442e386070c16232c010801500220a7c989801f0b8e0004391863d0a1a01441ae892080234aa4008401f8a4222e2008d313004200449ba92e50c950056008801f002a16bc98985b32681005600a80210c91005600a802d0c2a04ac01f87170e5500fe00a802d0c2600fa016c02d002a011402580491616004498980d30572007401081b9037e06f41dd83b30e76014c3404049802a2c2c00880d3057200b4025801d0042514ca2d864f23b206e40df804880a7071c0ae404b8c7a1c8a01fc6150f7d005601f8015009500fe01f87248097012c0168913032a1c92025c02d0042013c0178195008a1cac0de863d111501168ec8722805b169c0169313008d00fe2d38723122218f48ec877305b2465a016c011003d008601086430e45008601086410e4500860008011262e1914010802d03ae011a010c379004100b639186430ef1008602283e8803700042b14011a626004200ac3b9009d00463fd87cb0042471c47c400d876e0ed401f800d0446004400a84a70b8e1cd40574015807e005400d872b22fe130a00dc03f076e0ed400680150036014c110919d2626140c0168911009d00b602585270b8201b4016404ba12e02a4049401b80f612fa00ac03f076e0ed400682230022437c1e18059005a0244391400d807e0ed41db800d093604ec00880150036328c056400d81420034ade803f076e0ed4035801b0786124c02c806f1052089402580530a8215b202cc1e30571003605083b700d600fc1da801b078a0164281809d0a42328c0068829013212c404987970eb6048a056c09d250a12fa050c03f076e0ed4035801b094e10fc02c809da50a01ee8a684c480d701ac973818080d70edc01f820b057208642978101007e08641a2818102fa17341d98493037e232a01fc03f002200fc035817d00f501ae01f86830d121ce42e68043a6b61c8a01fc03f027601ac1da84a7092e0f0c021872301220ecc39b80ae81231c54392406b807e0274050850b017e05ec048806b0b95028601f813b0086027428383b506aa028405680af8eea013a056c3b50e6a171ca1680a98eb6013a050d3af0eae013a04ec3b706cd010e1db8043013a04ac1ea835500b30164395409d80860edc01f83c50e4a0c7c18b82ef06aa140c0bd80910b964624036409182f64c544924043807e0ed42498497094e170c0488019008606fc3df87290a0e12dc1aa83d3285a070c2b6406f894e1cdc1d981bf0f0e1efc394850700de50b2048c723096e4c4c24b80908133187c09588aa812306bc2b6406f8ace4b742b6403f876e00fc24d82b90562024404c931300dd026630f88c080df1c8c1db803f0936125c04882b9056207c473a84930a1612dc1aa936705720ac40f881ef0046006473a806f0e4902461da84a680df56f438a861b076a1cfc1908091024a150c051806f0ed502466a3856c807f0eac2e68521007e130c283856c807f0edc1d583a5007e024417780190a0e140c2e687390e6a172c4ac878b21fe02fc910403f875617342908735075200fa04bc00115b2000404b8993000217841668b44812f00045b085dd1325023606580cd1e1901de3b6803a80e34b4404892d9001900ee00082f2804f27d421d89c88037009c00d8228806f1db404e403187720c8a005c77925da0ee401d803729a24bb434f83b5001600c48718fb7293202d47cc8a21058a452c70840318076) (ReplayFast.packedGroup 6 0x175c01080170d6201cc2fb802f00b200761da801c805700ac010405b8042010c2eb802b006d003e1db800e8007000c816404f80b2178c02d404d80e6011c00380430bc60132007c00f077201242f1801a801f003c016c029006d003e0308073262601cc003802100020f740348087005a003c02a807513c6121403d400f8116003a016c02100e61f140c88007002e0204027802724463faa010c0210bc20122002c3dd00d20012013c0730c7601b40038713010e005c018802d1a7e0154013805d022640b202ec657000e0a7c1ef848500ba22cc7c84027810e195c00b803100da01cc013829f0c0a149c2d484e5090a4a54275846308ce19340a58dae804f009c043402d9a7e01aa013c07d0bc2009a014c5d700910096003802500520234a3f85af00d90096012802922e60edc4a786dd062a1f42014d47f011e017a012c007004a4c4c014957f0f1609d41d280d68053001c0b1873300521bb2012c02d0049023e003892e811b4c5c36e80de801300245584077801201da013c009004d022600485bc810f00246014081801203ca007c009001d01f600481ea80f3002407140478012011a03ac0090ce501ce0048af480db0024401406b80120b3a034c0091bb1019e0048ce680cb00245c3406380122bfa030c00916f9017e0048bbc80b7002464740598012287202bc00912d901560048c0880a30024596404f801234da026c0091921012e0048b10809300244db404580122682021c009143d01060048ac6807b00244bf4039801227d201ac0091325007e0048b1100720122004c001001100762d78034801701e400e804c8013075c00580090eda1974020804301ca007c01e85df0111007e105801f0c71010e020800b001206cc0048d3f006e1db42e98088808315b400480dd15f1002e02a801d0eda002c04485e100b1002e00e800b0012017c107821f0e9218e40cc403d8eda006c00e8064801300243b68073003a01e2017c02f252500e637c8aec806b00d44334037807200dc7048044806b0edc01a80de80732f842ee89aa806f00740058a3c806b19ac011801909ae00cc1dd40318d6e1b3460140178122005a00fc219003d00b6018856d000e004c016856d0eae001c17480318eae004c03a402d8ba60142014c5af0156150a012c7250f1621243c440218ada00847048bcc804301f400e805a803f08fc072401780021bfa005c25b000200a4a688025007a1a7c1da8021003e0e341dc800b0e7a1cdca4e951500d6005a005c0250772096c01480010016095400f838d0042534401e869f076a54548628017981a30446ec8b7d1562385c604400b804a0ee412d80010052534401e83b5005a007c1c681e106b2048401883611bb2280c5518f250c0200d40408149028a002c00b8040806b00941dc802904b6000487380b5218a095a018c02903c200dc01283b9007a000412d869f005a008400f838d006200e46f990e7016a095c862803504c500e601283b9003e0e3455889630bba38245544037804a0ee4090803d000200a412d869f005a534400f838d02a205548b58147001600dc04083611be600c201bcab1002e00da018c02d04b6000401494d11f1e09c479b402d804a008412d8030804b023c0128043005a00e4014825b000216c40058d5715c6164456e40439c12023a01cc01f004a0e345788039004a0084577803d15e6096c000802915d6027c0828ae880731d648298038807b096c0434039804a04a201bc26f155100a6010801f005209b4132825f06be00e40218037007a41f47dc4037804200a4136825f003e0d7c01c804304b6000402580370ef9012e014826d003e012c010825f06be00e40218d6304b60d74025802904da358c074847f04ca007c1b28e990376008412f835f0072010c118838d000237ec0a78f2500ae3f4460184630eca12347e08fd90889012e010803904b60c8a021c25b1e5e05c47a582fd064900e600f802906ca0d7c118802504b60ee40278aeb12263c94704907f15e62b8c01685b10ab62b82014c02900ce00e2014c01f004a096c00080291ad6010c02789131e4a38245798ae3005a17bc7c586250096018c0a3814f1f12354c2c58ae080974b2c03640438052007c00080130086012c0098029003e0e340008e31076a3c941ee8dd91ee1012e00980291ad60004768804b0296051c78383b51c9a0f740c480691ee1012e0098029003e0004021c69f00c500a601c8029003e0e3401093d1181900a601080250052008412d804300623cba021c9130042096c7928e0900ae0d74368887517b6303c5f785ef012500e66ad8d630042096c16c832280532bbc3688adc80430084014825b00720484021801f071a2bd2021c00111ad00e600f838d00422f3400f838d01c100860148021011900de009869e8053007c1c680250052244c5784029803e0094014838d00022ba45788add15e64314792874f15d62b8c118865308760e6c0d0889d114a2a7444987a705ca2b7c01b8ae10b620edc08983dd15b60ccc1df827b06da153c7f3403788260182014c01f071a009412d800100522bc48628f2515d654f457180a706562b72014c01f00520e340088af48053004c008801f04b60004862877500423c94a9e83b90e6a1ccc02580290d0200dc021803917d5010e2f293250bde2efc2ef8bb11a7e010a01bcbad180a))) (q (ReplayFast.packedGroup 4 0x1cc001804706e2000c0398047001e00440278087009a1bec0c88013002e01e400b80312059004e0018073001e00440278021008e005c0188087009a1bec3a585e3007213d40bb90b7118e1794430889f017201540e68f7d080e00fc2c4830e801f003c0018021008e0a74039400f876a003c2f18048801f006c001c00f010e008403980170056000c0098025000e3c9c01b85d700ae011401c803d00b21d4428e8331004e00c4058800a8007008400b808700e6000c04a85a110161f140058407006e175c021803526260162001c0732626005c043805d00161ac40338003006e175c0218089005d000e0338021002e021c02e800b0d6200ac00780730a420644030805500d6000c21d808100820194042845b00290186290806080cf01740158021002e003c043807300b2019c2eb843b006e14840c8800300c303243fc849b0c7a01fa001c06b0005017631d80208057008431d802100e600ac02dc7c5005900d6358807300e200ba015c00b001e021c039802b0026009400380370bae015c01c8059007a14740fe8703065e3a7401a402b8042005c043800b0d62003c039802b00aa016c00687ff032201ac001843b0102019c0208063005e07f42f288590861016e01b85d70086022407780388057002c043805b005600dc2eb8039006e) (q (ReplayFast.packedGroup 3 0x114425b848500ee0824002920302a217944118053030a00ea004c001004201cc2d780c900590006001802100e6000433180110032008c0194001804201cc000800d003900061da8021000218ec00540018076015403980490bae00dc0038021002e003c36180010096018c00f874d0012101c2d78d948013195433a8d751122121482a88bf0fa500061db80730092175c01b8001004201542d78f831b2a043c2038009104e0cbc02840118b5e219a007c02100e6016c00780030eca0084039880b0a3e112c2d08f5b008e0af414f84a10cc64f543aa810c801f0084039880b0b42000c20f841d008e18dc29c40038042) (ReplayFast.packedGroup 1 0x91000201242f1805e8003002402a80010042005c007800300e616bc03780830016195401480370a42001caa987ff1f063654a9980110866)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41004 : (runProg 6 (evenMask 217) (s41004,get4 s41004 0) p41004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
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
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h69 h76 h78 h94 h96 h100 h116 h119
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s41004 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z7791,(R u1 Z4 1)⟩,⟨Z885,(R Z5034 u78 78),Z885,Z885⟩,⟨(R u65 Z1701 65),(R (R Z5644 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2426,Z6976,Z2426,Z2426⟩⟩,⟨⟨Z247,Z3729,Z247,Z247⟩,⟨Z989,Z5171,Z989,Z989⟩,⟨Z1838,Z5731,Z1838,Z1838⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7209,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z4177,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),Z5395,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,Z5835,Z2058,Z2058⟩,⟨Z2836,(R Z7409 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R (R (R Z4953 u32 32) u78 78) u96 96),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R Z1390 u92 92),Z5545,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2238,Z6851,Z2238,Z2238⟩,⟨(R (R Z3232 u61 61) u64 64),Z7620,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3551,Z7823,(R u65 Z27 65)⟩,⟨Z911,(R (R Z5060 u32 32) u96 96),Z911,Z911⟩,⟨Z1756,(R Z5663 u100 100),Z1756,Z1756⟩,⟨Z2444,Z7023,Z2444,Z2444⟩⟩,⟨⟨(R u7 Z306 7),Z3789,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1047,Z5221,Z1047,Z1047⟩,⟨Z1914,Z5760,Z1914,Z1914⟩,⟨(R (R Z2660 u116 116) u119 119),Z7262,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4446 u32 32) u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1229 u96 96),(R (R Z5435 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2115 121),Z5854,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7475,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4977 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5591 u32 32) u96 96) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2269,Z6871,Z2269,Z2269⟩,⟨Z3326,Z7667,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3606,(R Z7849 u116 116),(R u65 Z62 65)⟩,⟨Z945,(R (R Z5121 u32 32) u96 96),Z945,Z945⟩,⟨Z1787,(R Z5688 u100 100),Z1787,Z1787⟩,⟨Z2489,Z7074,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z331 71),Z3825,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1076,Z5269,Z1076,Z1076⟩,⟨(R Z1973 u118 118),Z5782,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2677,Z7299,Z2677,Z2677⟩⟩,⟨⟨Z535,(R Z4904 u78 78),Z535,Z535⟩,⟨(R u121 Z1277 121),Z5466,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z6727,Z2171,Z2171⟩,⟨Z3018,Z7516,Z3018,Z3018⟩⟩,⟨⟨Z758,(R (R Z4994 u78 78) u100 100),Z758,Z758⟩,⟨Z1568,(R (R Z5609 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2334,Z6890,Z2334,Z2334⟩,⟨Z3384,(R Z7716 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3654,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,Z5148,Z973,Z973⟩,⟨Z1822,(R Z5705 u100 100),Z1822,Z1822⟩,⟨(R u121 Z2542 121),Z7158,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3862,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1125 u118 118),(R (R Z5342 u32 32) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2010 71),Z5809,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2735,Z7367,Z2735,Z2735⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4921 u78 78),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1347 28),Z5492,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2217,(R Z6804 u116 116),Z2217,Z2217⟩,⟨(R u121 Z3056 121),(R Z7564 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5013 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1603 u96 96),(R (R Z5625 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6924,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3441,(R Z7775 u119 119),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,(R Z7795 u119 119),(R u1 Z12 1)⟩,⟨Z892,(R Z5038 u78 78),Z892,Z892⟩,⟨Z1715,(R (R Z5648 u32 32) u96 96),Z1715,Z1715⟩,⟨Z2430,Z6986,Z2430,Z2430⟩⟩,⟨⟨Z272,Z3755,Z272,Z272⟩,⟨Z1002,Z5178,Z1002,Z1002⟩,⟨Z1893,Z5736,Z1893,Z1893⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7221,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z4286,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1198,Z5401,Z1198,Z1198⟩,⟨Z2071,Z5839,Z2071,Z2071⟩,⟨Z2847,Z7428,Z2847,Z2847⟩⟩,⟨⟨Z653,(R Z4957 u78 78),Z653,Z653⟩,⟨(R u28 Z1396 28),Z5559,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2242,(R Z6855 u119 119),Z2242,Z2242⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z7628 u116 116),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3570,(R Z7830 u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨Z915,(R (R Z5075 u32 32) u96 96),Z915,Z915⟩,⟨(R Z1760 u100 100),(R Z5667 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2450,Z7031,Z2450,Z2450⟩⟩,⟨⟨(R u7 Z314 7),Z3795,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1053,(R (R Z5240 u32 32) u96 96),Z1053,Z1053⟩,⟨(R Z1922 u69 69),Z5768,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2664 u116 116) u119 119),Z7272,(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4457 u32 32) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1233 u96 96),(R (R Z5439 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2123 121),Z5860,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),(R Z7484 u116 116),(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4982 u32 32) u78 78) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u94 Z1478 94),(R (R (R Z5595 u32 32) u96 96) u100 100),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u76 Z2275 76),(R Z6876 u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3351,Z7675,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3611,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z952,(R (R Z5125 u32 32) u96 96),Z952,Z952⟩,⟨Z1791,(R Z5692 u100 100),Z1791,Z1791⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7093 u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z3829,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,Z5290,Z1088,Z1088⟩,⟨Z1977,Z5786,Z1977,Z1977⟩,⟨Z2681,Z7314,Z2681,Z2681⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z4908 u32 32) u78 78) u96 96),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1288,Z5473,Z1288,Z1288⟩,⟨(R (R Z2187 u110 110) u122 122),Z6757,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3022 57),Z7535,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5000 u78 78) u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1578 u32 32),(R (R Z5613 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6895,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3390,(R Z7721 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3666,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z977,Z5152,Z977,Z977⟩,⟨Z1826,Z5710,Z1826,Z1826⟩,⟨(R u121 Z2550 121),Z7167,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3875,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),(R (R Z5346 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z5815,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7379,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z609,(R Z4929 u78 78),Z609,Z609⟩,⟨(R u28 Z1351 28),Z5505,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2222,Z6815,Z2222,Z2222⟩,⟨(R u121 Z3060 121),(R Z7586 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5017 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R (R Z5632 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2403,Z6933,Z2403,Z2403⟩,⟨Z3447,Z7779,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R Z7801 u116 116),(R u1 Z16 1)⟩,⟨Z902,(R Z5043 u78 78),Z902,Z902⟩,⟨Z1724,(R (R Z5652 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2434,Z7005,Z2434,Z2434⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3775,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5182,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1898,Z5752,Z1898,Z1898⟩,⟨Z2623,Z7232,Z2623,Z2623⟩⟩,⟨⟨(R Z461 u12 12),Z4330,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1208 u32 32),Z5417,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2079 u100 100),Z5844,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2851,Z7457,Z2851,Z2851⟩⟩,⟨⟨(R u46 Z661 46),(R Z4962 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),Z5575,(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨Z2247,Z6859,Z2247,Z2247⟩,⟨(R (R Z3263 u119 119) u125 125),Z7637,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3583,(R Z7835 u116 116),(R u1 Z38 1)⟩,⟨Z926,Z5108,Z926,Z926⟩,⟨(R Z1764 u100 100),(R Z5672 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2454,Z7047,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z319 71),Z3803,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1060,(R (R Z5245 u32 32) u96 96),Z1060,Z1060⟩,⟨Z1928,Z5772,Z1928,Z1928⟩,⟨Z2669,Z7279,Z2669,Z2669⟩⟩,⟨⟨Z519,(R Z4485 u100 100),Z519,Z519⟩,⟨(R u57 Z1242 57),(R Z5444 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,Z5868,Z2131,Z2131⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7495,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4986 u32 32) u78 78) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1487,(R (R Z5599 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u76 Z2284 76),(R Z6881 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3357,(R Z7683 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3627,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z964,(R Z5132 u100 100),Z964,Z964⟩,⟨(R Z1813 u100 100),(R Z5696 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2507,Z7122,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z339 7),Z3837,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u94 Z1104 94),Z5305,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1987 7),Z5793,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2685,(R Z7330 u116 116),Z2685,Z2685⟩⟩,⟨⟨(R u76 Z583 76),(R Z4913 u78 78),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u94 Z1319 94),Z5480,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2194,Z6764,Z2194,Z2194⟩,⟨(R u57 Z3032 57),Z7546,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z802 76),(R Z5005 u78 78),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1592,(R (R Z5617 u32 32) u96 96),Z1592,Z1592⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6899 u116 116),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3417,(R Z7728 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3691,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u28 Z981 28),Z5159,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1830,Z5715,Z1830,Z1830⟩,⟨Z2570,Z7182,Z2570,Z2570⟩⟩,⟨⟨Z386,Z3883,Z386,Z386⟩,⟨(R u7 Z1145 7),(R (R Z5350 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,Z5819,Z2035,Z2035⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R Z7386 u116 116),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z621,(R (R (R Z4939 u32 32) u78 78) u96 96),Z621,Z621⟩,⟨Z1379,(R (R Z5511 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2228,(R Z6827 u116 116),Z2228,Z2228⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7603 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5021 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1675 1),(R (R Z5636 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2409,Z6942,Z2409,Z2409⟩,⟨Z3472,Z7783,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R Z7810 u116 116),(R u65 Z22 65)⟩,⟨Z906,(R Z5049 u78 78),Z906,Z906⟩,⟨Z1743,(R Z5657 u100 100),Z1743,Z1743⟩,⟨Z2439,Z7016,Z2439,Z2439⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3783,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1030,Z5190,Z1030,Z1030⟩,⟨Z1903,Z5756,Z1903,Z1903⟩,⟨Z2637,(R Z7246 u116 116),Z2637,Z2637⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4430 u32 32) u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1220,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1220,Z1220⟩,⟨(R u57 Z2089 57),Z5849,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2888,Z7468,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z707 7),(R Z4971 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R (R Z5587 u32 32) u96 96) u100 100),(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨Z2254,Z6865,Z2254,Z2254⟩,⟨Z3320,Z7656,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R Z7839 u119 119),(R u1 Z42 1)⟩,⟨Z940,(R (R Z5117 u32 32) u96 96),Z940,Z940⟩,⟨Z1771,(R Z5678 u100 100),Z1771,Z1771⟩,⟨(R u46 Z2469 46),Z7061,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u71 Z327 71),Z3821,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1072 u69 69),(R Z5253 u100 100),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1954,Z5777,Z1954,Z1954⟩,⟨Z2673,Z7287,Z2673,Z2673⟩⟩,⟨⟨(R u76 Z525 76),Z4586,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1270 121),(R Z5452 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,Z6713,Z2151,Z2151⟩,⟨(R u121 Z2961 121),Z7506,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4990 u32 32) u78 78) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5603 u32 32) u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u46 Z2299 46),Z6886,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3375,(R Z7703 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3645,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R Z5136 u100 100),Z969,Z969⟩,⟨Z1817,(R Z5701 u100 100),Z1817,Z1817⟩,⟨(R u57 Z2521 57),(R Z7143 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z343 7),Z3858,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u94 Z1113 94),Z5325,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1995 7),Z5797,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2690,Z7349,Z2690,Z2690⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4917 u78 78),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5486,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2210,Z6789,Z2210,Z2210⟩,⟨(R u121 Z3046 121),Z7554,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5009 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1598,(R (R Z5621 u32 32) u96 96),Z1598,Z1598⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6906,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3425,Z7770,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3716,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z985 28),Z5165,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1834,Z5726,Z1834,Z1834⟩,⟨(R Z2584 u58 58),Z7198,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4058 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),Z5366,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,Z5826,Z2052,Z2052⟩,⟨Z2827,(R Z7393 u116 116),Z2827,Z2827⟩⟩,⟨⟨Z638,(R Z4945 u78 78),Z638,Z638⟩,⟨Z1386,(R (R Z5516 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2234,(R Z6837 u116 116),Z2234,Z2234⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z7615,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z877,(R Z5030 u78 78),Z877,Z877⟩,⟨(R u65 Z1694 65),(R (R Z5640 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2415,(R Z6957 u116 116),Z2415,Z2415⟩,⟨Z3491,Z7787,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R Z7792 u116 116),(R u1 Z5 1)⟩,⟨Z888,(R Z5035 u78 78),Z888,Z888⟩,⟨(R u65 Z1703 65),(R (R Z5645 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2427,Z6978,Z2427,Z2427⟩⟩,⟨⟨Z268,Z3752,Z268,Z268⟩,⟨(R u28 Z990 28),Z5172,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1839,Z5732,Z1839,Z1839⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7211,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z4179,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),Z5396,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,Z5836,Z2059,Z2059⟩,⟨Z2837,Z7417,Z2837,Z2837⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R (R Z4954 u78 78) u100 100),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R Z1391 u92 92),Z5547,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2239,Z6852,Z2239,Z2239⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7621 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R Z7825 u116 116),(R u65 Z31 65)⟩,⟨Z912,Z5066,Z912,Z912⟩,⟨Z1757,(R Z5664 u100 100),Z1757,Z1757⟩,⟨Z2446,Z7024,Z2446,Z2446⟩⟩,⟨⟨(R u7 Z308 7),Z3791,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1048,(R (R Z5222 u32 32) u96 96),Z1048,Z1048⟩,⟨(R Z1919 u69 69),Z5761,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2661 u116 116) u119 119),(R Z7263 u116 116),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩⟩,⟨⟨Z486,(R (R Z4450 u32 32) u96 96),Z486,Z486⟩,⟨(R Z1230 u96 96),(R (R Z5436 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2117 121),Z5855,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),Z7476,(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z4979 u32 32) u78 78) u96 96) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5592 u32 32) u96 96) u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2271,(R Z6872 u116 116),Z2271,Z2271⟩,⟨Z3328,(R Z7672 u119 119),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3608,(R Z7850 u119 119),(R u65 Z63 65)⟩,⟨Z947,(R (R Z5122 u32 32) u96 96),Z947,Z947⟩,⟨Z1788,(R Z5689 u100 100),Z1788,Z1788⟩,⟨Z2498,Z7075,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z332 71),Z3826,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1077,Z5272,Z1077,Z1077⟩,⟨(R (R Z1974 u110 110) u118 118),Z5783,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2678,Z7300,Z2678,Z2678⟩⟩,⟨⟨Z545,(R Z4905 u78 78),Z545,Z545⟩,⟨(R u121 Z1279 121),Z5469,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6732,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z3019 57),Z7518,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z762,(R (R Z4995 u78 78) u100 100),Z762,Z762⟩,⟨(R Z1574 u32 32),(R (R Z5610 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2336,Z6892,Z2336,Z2336⟩,⟨Z3385,Z7718,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3661,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,Z5149,Z974,Z974⟩,⟨Z1823,(R Z5706 u100 100),Z1823,Z1823⟩,⟨(R u121 Z2544 121),Z7159,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3863,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,(R (R Z5343 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z5810,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7371,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R (R Z4924 u32 32) u78 78) u96 96),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1348 28),Z5497,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨Z2219,Z6807,Z2219,Z2219⟩,⟨(R u121 Z3057 121),Z7572,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5014 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1604 u96 96),(R (R Z5627 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6925,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3443,Z7776,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3519,(R (R Z7796 u116 116) u119 119),(R u1 Z13 1)⟩,⟨Z894,(R Z5039 u78 78),Z894,Z894⟩,⟨Z1717,(R (R Z5649 u32 32) u96 96),Z1717,Z1717⟩,⟨Z2431,Z6988,Z2431,Z2431⟩⟩,⟨⟨Z286,Z3756,Z286,Z286⟩,⟨Z1008,Z5179,Z1008,Z1008⟩,⟨Z1894,Z5741,Z1894,Z1894⟩,⟨Z2613,Z7223,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4318 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1203 u32 32),Z5402,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2072,Z5841,Z2072,Z2072⟩,⟨Z2848,Z7438,Z2848,Z2848⟩⟩,⟨⟨Z654,(R Z4958 u78 78),Z654,Z654⟩,⟨(R u28 Z1398 28),Z5564,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2243,Z6856,Z2243,Z2243⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z7630 u116 116),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3579,(R Z7831 u119 119),Z35⟩,⟨Z916,(R (R Z5089 u32 32) u96 96),Z916,Z916⟩,⟨(R Z1761 u100 100),(R Z5668 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2451,(R Z7032 u116 116),Z2451,Z2451⟩⟩,⟨⟨(R u7 Z315 7),Z3799,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,(R (R Z5241 u32 32) u96 96),Z1054,Z1054⟩,⟨(R Z1923 u69 69),Z5769,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2665 u119 119),Z7274,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4458 u32 32) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1234 u96 96),(R (R Z5440 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2125 121),Z5862,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7485 u119 119),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4983 u32 32) u78 78) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u94 Z1481 94),(R (R (R Z5596 u32 32) u96 96) u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u76 Z2278 76),Z6878,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3352,(R Z7676 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3612,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z954,(R (R Z5126 u32 32) u96 96),Z954,Z954⟩,⟨Z1803,(R Z5693 u100 100),Z1803,Z1803⟩,⟨(R (R Z2504 u110 110) u128 128),Z7101,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z3830,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5293,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z5787,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2682,Z7316,Z2682,Z2682⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4909 u78 78) u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1290 28),Z5474,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6758,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z3029 57),(R Z7537 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5001 u78 78) u100 100),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1579,(R (R Z5614 u32 32) u96 96),Z1579,Z1579⟩,⟨(R (R Z2345 u110 110) u125 125),Z6896,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3412,(R Z7722 u119 119),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3670,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u28 Z978 28),Z5154,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1827,Z5711,Z1827,Z1827⟩,⟨(R u121 Z2551 121),(R Z7168 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3880,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),(R (R Z5347 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z5816,Z2030,Z2030⟩,⟨Z2764,Z7383,Z2764,Z2764⟩⟩,⟨⟨Z611,(R Z4931 u78 78),Z611,Z611⟩,⟨Z1358,Z5506,Z1358,Z1358⟩,⟨Z2223,(R Z6816 u116 116),Z2223,Z2223⟩,⟨Z3069,Z7598,Z3069,Z3069⟩⟩,⟨⟨(R u65 Z851 65),(R Z5018 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),(R (R Z5633 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2404,Z6938,Z2404,Z2404⟩,⟨Z3469,(R Z7780 u116 116),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3527,Z7803,(R u1 Z17 1)⟩,⟨Z903,(R Z5044 u78 78),Z903,Z903⟩,⟨Z1726,(R Z5653 u100 100),Z1726,Z1726⟩,⟨Z2435,(R Z7007 u116 116),Z2435,Z2435⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3776,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5184,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1899,Z5753,Z1899,Z1899⟩,⟨Z2632,Z7234,Z2632,Z2632⟩⟩,⟨⟨(R Z462 u12 12),Z4342,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1209,(R (R Z5418 u32 32) u96 96),Z1209,Z1209⟩,⟨(R Z2081 u100 100),Z5846,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2878,(R Z7459 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z663,(R Z4964 u78 78),Z663,Z663⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),Z5576,(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨Z2248,(R Z6861 u116 116),Z2248,Z2248⟩,⟨Z3317,Z7639,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R Z7836 u119 119),(R u1 Z39 1)⟩,⟨Z932,Z5113,Z932,Z932⟩,⟨Z1765,(R Z5673 u100 100),Z1765,Z1765⟩,⟨Z2459,Z7049,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z320 71),Z3805,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1062,(R (R Z5246 u32 32) u96 96),Z1062,Z1062⟩,⟨Z1931,Z5773,Z1931,Z1931⟩,⟨Z2670,Z7280,Z2670,Z2670⟩⟩,⟨⟨(R u76 Z520 76),(R Z4487 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u57 Z1248 57),(R Z5445 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z5869,Z2136,Z2136⟩,⟨(R u121 Z2955 121),Z7498,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4987 u32 32) u78 78) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1499 u125 125),(R (R Z5600 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u76 Z2287 76),(R (R Z6883 u116 116) u119 119),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3359,(R (R Z7687 u116 116) u119 119),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z966,(R Z5133 u100 100),Z966,Z966⟩,⟨(R Z1814 u100 100),(R Z5698 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2509 57),(R Z7126 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3839,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u94 Z1107 94),Z5310,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1990 7),Z5794,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2686,Z7337,Z2686,Z2686⟩⟩,⟨⟨(R u76 Z585 76),(R Z4914 u78 78),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u94 Z1320 94),Z5481,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2196,Z6773,Z2196,Z2196⟩,⟨(R u57 Z3033 57),(R Z7551 u119 119),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5006 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1594,(R (R Z5618 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6900 u119 119),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3418,(R Z7730 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3694,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z982,Z5161,Z982,Z982⟩,⟨Z1831,Z5716,Z1831,Z1831⟩,⟨Z2576,Z7184,Z2576,Z2576⟩⟩,⟨⟨Z387,Z3884,Z387,Z387⟩,⟨(R u7 Z1146 7),(R (R Z5351 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2038,Z5820,Z2038,Z2038⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7387 u119 119),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z623,(R Z4941 u78 78),Z623,Z623⟩,⟨Z1381,(R (R Z5512 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2230,Z6830,Z2230,Z2230⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7606,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z859,(R Z5023 u78 78),Z859,Z859⟩,⟨Z1680,(R (R Z5637 u32 32) u96 96),Z1680,Z1680⟩,⟨Z2411,Z6950,Z2411,Z2411⟩,⟨Z3473,Z7784,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R Z7813 u116 116),(R u65 Z23 65)⟩,⟨Z908,(R Z5052 u78 78),Z908,Z908⟩,⟨Z1744,(R Z5658 u100 100),Z1744,Z1744⟩,⟨Z2440,Z7018,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z302 7),Z3784,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1032,Z5191,Z1032,Z1032⟩,⟨Z1905,Z5757,Z1905,Z1905⟩,⟨Z2638,Z7258,Z2638,Z2638⟩⟩,⟨⟨Z476,(R (R Z4434 u32 32) u96 96),Z476,Z476⟩,⟨Z1221,(R (R Z5432 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u57 Z2091 57),Z5850,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2897,Z7470,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z710 7),(R Z4972 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1447,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1447,Z1447⟩,⟨Z2256,(R Z6867 u116 116),Z2256,Z2256⟩,⟨Z3321,(R Z7658 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R (R Z7842 u116 116) u119 119),(R u1 Z43 1)⟩,⟨Z941,(R (R Z5118 u32 32) u96 96),Z941,Z941⟩,⟨Z1773,(R Z5680 u100 100),Z1773,Z1773⟩,⟨Z2472,Z7062,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z328 71),Z3822,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1073 u69 69),(R Z5256 u100 100),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1957,Z5779,Z1957,Z1957⟩,⟨Z2674,(R Z7288 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u76 Z526 76),Z4594,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u121 Z1271 121),Z5454,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2154 46),Z6715,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2962 121),Z7508,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4991 u78 78) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R Z5604 u32 32) u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96)⟩,⟨(R u46 Z2304 46),Z6887,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3376,Z7706,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3647,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z970,Z5141,Z970,Z970⟩,⟨Z1819,(R Z5702 u100 100),Z1819,Z1819⟩,⟨(R u121 Z2535 121),Z7146,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3859,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1114,(R (R Z5327 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z5799,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2691,(R Z7351 u116 116),Z2691,Z2691⟩⟩,⟨⟨(R u76 Z594 76),(R Z4918 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1341,Z5487,Z1341,Z1341⟩,⟨Z2212,Z6793,Z2212,Z2212⟩,⟨(R u121 Z3047 121),(R Z7555 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5010 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1600 u96 96),(R (R Z5622 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6911,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3427,Z7771,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3718,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z986,Z5166,Z986,Z986⟩,⟨Z1835,Z5727,Z1835,Z1835⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7200 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4070 u32 32) u78 78) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),Z5374,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2053,Z5828,Z2053,Z2053⟩,⟨Z2830,(R Z7394 u119 119),Z2830,Z2830⟩⟩,⟨⟨Z641,(R Z4946 u78 78),Z641,Z641⟩,⟨Z1387,(R (R Z5517 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2235,Z6848,Z2235,Z2235⟩,⟨Z3211,(R Z7616 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z879,(R Z5031 u78 78),Z879,Z879⟩,⟨(R u65 Z1695 65),(R (R Z5641 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2423,Z6965,Z2423,Z2423⟩,⟨Z3495,Z7788,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R Z7793 u119 119),(R u1 Z6 1)⟩,⟨Z890,(R Z5036 u78 78),Z890,Z890⟩,⟨(R u65 Z1704 65),(R (R Z5646 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2428,(R Z6980 u116 116),Z2428,Z2428⟩⟩,⟨⟨Z269,Z3753,Z269,Z269⟩,⟨Z997,Z5173,Z997,Z997⟩,⟨Z1871,Z5733,Z1871,Z1871⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7213 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4201 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,Z5397,Z1182,Z1182⟩,⟨Z2064,Z5837,Z2064,Z2064⟩,⟨Z2839,Z7419,Z2839,Z2839⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z4955 u78 78),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R Z1392 u92 92),Z5549,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2240,Z6853,Z2240,Z2240⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7622 u119 119),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,Z7827,(R u65 Z32 65)⟩,⟨Z913,Z5067,Z913,Z913⟩,⟨Z1758,(R Z5665 u100 100),Z1758,Z1758⟩,⟨Z2448,(R Z7025 u116 116),Z2448,Z2448⟩⟩,⟨⟨(R u7 Z309 7),Z3792,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,(R (R (R Z5235 u32 32) u96 96) u100 100),Z1049,Z1049⟩,⟨(R Z1920 u69 69),Z5762,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2662 u116 116) u119 119),Z7266,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4451 u32 32) u96 96),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1231,(R (R Z5437 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u121 Z2119 121),Z5857,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R Z7477 u116 116),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4980 u32 32) u78 78) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u94 Z1475 94),(R (R (R Z5593 u32 32) u96 96) u100 100),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u76 Z2272 76),(R Z6873 u119 119),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3335,Z7673,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3609,(R (R Z7851 u116 116) u119 119),(R u65 Z64 65)⟩,⟨Z948,(R (R Z5123 u32 32) u96 96),Z948,Z948⟩,⟨Z1789,(R Z5690 u100 100),Z1789,Z1789⟩,⟨(R (R Z2501 u110 110) u128 128),Z7076,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3827,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1079,Z5275,Z1079,Z1079⟩,⟨(R (R Z1975 u110 110) u118 118),Z5784,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2679,Z7301,Z2679,Z2679⟩⟩,⟨⟨(R u76 Z573 76),(R Z4906 u78 78),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1280 121),Z5471,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6733,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z3020 57),(R Z7520 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z773,(R (R Z4997 u78 78) u100 100),Z773,Z773⟩,⟨(R Z1575 u32 32),(R (R Z5611 u32 32) u96 96),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨Z2339,Z6893,Z2339,Z2339⟩,⟨Z3386,Z7719,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3663,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z975 28),Z5150,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1824,(R Z5707 u100 100),Z1824,Z1824⟩,⟨(R u121 Z2547 121),Z7160,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3866,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),(R (R Z5344 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z5812,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7373,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z599,(R Z4926 u78 78),Z599,Z599⟩,⟨(R u28 Z1349 28),Z5501,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2220,Z6809,Z2220,Z2220⟩,⟨(R u121 Z3058 121),Z7582,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5015 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1605,(R (R Z5628 u32 32) u96 96),Z1605,Z1605⟩,⟨Z2401,Z6926,Z2401,Z2401⟩,⟨Z3445,Z7777,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,Z7798,(R u1 Z14 1)⟩,⟨Z897,(R Z5040 u78 78),Z897,Z897⟩,⟨Z1720,(R (R Z5650 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2432,(R Z6990 u116 116),Z2432,Z2432⟩⟩,⟨⟨Z289,Z3757,Z289,Z289⟩,⟨(R Z1017 u92 92),Z5180,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1895,Z5745,Z1895,Z1895⟩,⟨Z2619,(R Z7225 u116 116),Z2619,Z2619⟩⟩,⟨⟨Z436,(R (R Z4319 u32 32) u96 96),Z436,Z436⟩,⟨Z1205,Z5406,Z1205,Z1205⟩,⟨Z2076,Z5842,Z2076,Z2076⟩,⟨Z2849,(R Z7442 u116 116),Z2849,Z2849⟩⟩,⟨⟨(R u46 Z656 46),(R Z4959 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u28 Z1403 28),Z5566,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2244,Z6857,Z2244,Z2244⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7631 u119 119),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3581,(R (R Z7832 u116 116) u119 119),(R u1 Z36 1)⟩,⟨Z917,(R Z5090 u100 100),Z917,Z917⟩,⟨(R Z1762 u100 100),(R Z5670 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2452,(R Z7033 u119 119),Z2452,Z2452⟩⟩,⟨⟨(R u7 Z316 7),Z3800,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1056,(R (R Z5242 u32 32) u96 96),Z1056,Z1056⟩,⟨Z1924,Z5770,Z1924,Z1924⟩,⟨Z2667,Z7275,Z2667,Z2667⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4462 u32 32) u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1235,(R (R Z5441 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z5864,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2945 57),(R (R Z7488 u116 116) u119 119),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4984 u32 32) u78 78) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1484,(R (R (R Z5597 u32 32) u96 96) u100 100),Z1484,Z1484⟩,⟨Z2280,(R Z6879 u116 116),Z2280,Z2280⟩,⟨Z3353,(R Z7677 u119 119),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,(R Z5127 u100 100),Z958,Z958⟩,⟨Z1805,(R Z5694 u100 100),Z1805,Z1805⟩,⟨(R Z2505 u128 128),(R Z7105 u116 116),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z3833,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5296,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z5788,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2683,Z7326,Z2683,Z2683⟩⟩,⟨⟨(R u76 Z579 76),(R Z4910 u78 78),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1302 28),Z5476,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2189,Z6760,Z2189,Z2189⟩,⟨(R u57 Z3030 57),(R Z7538 u119 119),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z5002 u78 78),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1590,(R (R Z5615 u32 32) u96 96),Z1590,Z1590⟩,⟨(R (R Z2346 u110 110) u125 125),Z6897,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3413,(R Z7725 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z164,Z3689,Z164,Z164⟩,⟨(R u28 Z979 28),Z5155,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1828,Z5712,Z1828,Z1828⟩,⟨Z2556,(R (R Z7172 u116 116) u119 119),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z369 71),Z3881,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),(R (R Z5348 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2032,Z5817,Z2032,Z2032⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z7384,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z615,(R Z4935 u78 78),Z615,Z615⟩,⟨Z1367,Z5508,Z1367,Z1367⟩,⟨Z2224,Z6823,Z2224,Z2224⟩,⟨Z3071,Z7599,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z853 65),(R Z5019 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),(R (R Z5634 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2406,Z6939,Z2406,Z2406⟩,⟨Z3470,(R Z7781 u119 119),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,Z7804,(R u1 Z18 1)⟩,⟨Z904,(R Z5045 u78 78),Z904,Z904⟩,⟨Z1729,(R Z5655 u100 100),Z1729,Z1729⟩,⟨Z2437,(R Z7008 u119 119),Z2437,Z2437⟩⟩,⟨⟨(R Z296 u69 69),Z3778,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5185,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1900,Z5754,Z1900,Z1900⟩,⟨Z2634,Z7242,Z2634,Z2634⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4370 u32 32) u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1212,Z5427,Z1212,Z1212⟩,⟨Z2083,Z5847,Z2083,Z2083⟩,⟨Z2884,(R Z7460 u119 119),Z2884,Z2884⟩⟩,⟨⟨(R u46 Z667 46),(R (R (R Z4966 u32 32) u78 78) u96 96),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5584,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2250,Z6863,Z2250,Z2250⟩,⟨Z3318,(R Z7641 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3586,Z7837,(R u1 Z40 1)⟩,⟨Z935,(R (R (R Z5115 u32 32) u96 96) u100 100),Z935,Z935⟩,⟨Z1768,(R Z5674 u100 100),Z1768,Z1768⟩,⟨Z2461,Z7055,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z321 71),Z3806,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1067,(R Z5248 u100 100),Z1067,Z1067⟩,⟨Z1937,Z5774,Z1937,Z1937⟩,⟨Z2671,(R Z7281 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u76 Z522 76),(R Z4494 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1265 121),(R Z5446 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2141 46),Z5871,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2956 121),(R Z7499 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4988 u32 32) u78 78) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5601 u32 32) u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R Z2289 u100 100),Z6884,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3372,Z7699,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z87,Z3642,Z87,Z87⟩,⟨Z967,(R Z5134 u100 100),Z967,Z967⟩,⟨(R Z1815 u100 100),(R Z5699 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z2512 57),Z7139,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3840,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1108,Z5312,Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z5795,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2687,Z7339,Z2687,Z2687⟩⟩,⟨⟨(R u76 Z587 76),(R Z4915 u78 78),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1322,Z5482,Z1322,Z1322⟩,⟨Z2198,Z6775,Z2198,Z2198⟩,⟨(R u57 Z3034 57),Z7552,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z811,(R Z5007 u78 78),Z811,Z811⟩,⟨Z1595,(R (R Z5619 u32 32) u96 96),Z1595,Z1595⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6903,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3422,(R (R Z7732 u116 116) u119 119),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3696,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z983,Z5163,Z983,Z983⟩,⟨Z1832,Z5717,Z1832,Z1832⟩,⟨(R (R Z2581 u54 54) u58 58),Z7185,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z389 1),Z3885,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R Z5356 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,Z5821,Z2042,Z2042⟩,⟨(R (R Z2771 u119 119) u125 125),Z7388,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨Z625,(R Z4942 u78 78),Z625,Z625⟩,⟨Z1384,(R (R Z5514 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2232,Z6833,Z2232,Z2232⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z7612,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z864,(R Z5027 u78 78),Z864,Z864⟩,⟨(R u65 Z1689 65),(R (R Z5638 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2412,Z6953,Z2412,Z2412⟩,⟨Z3488,(R Z7785 u116 116),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3548,(R Z7815 u116 116),(R u65 Z25 65)⟩,⟨Z909,(R Z5054 u78 78),Z909,Z909⟩,⟨Z1746,(R Z5660 u100 100),Z1746,Z1746⟩,⟨Z2441,(R Z7020 u116 116),Z2441,Z2441⟩⟩,⟨⟨(R u7 Z304 7),Z3786,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1044,(R (R Z5195 u32 32) u96 96),Z1044,Z1044⟩,⟨Z1909,Z5758,Z1909,Z1909⟩,⟨Z2655,Z7259,Z2655,Z2655⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4438 u32 32) u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1224,(R (R Z5433 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u57 Z2095 57),Z5851,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7472 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4973 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1461,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1461,Z1461⟩,⟨Z2259,Z6869,Z2259,Z2259⟩,⟨Z3322,(R Z7659 u119 119),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,(R Z7844 u116 116),(R u1 Z44 1)⟩,⟨Z942,(R (R Z5119 u32 32) u96 96),Z942,Z942⟩,⟨Z1777,(R Z5682 u100 100),Z1777,Z1777⟩,⟨Z2485,Z7064,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z329 71),Z3823,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1074 u69 69),Z5260,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1963,Z5780,Z1963,Z1963⟩,⟨Z2675,(R (R Z7292 u116 116) u119 119),Z2675,Z2675⟩⟩,⟨⟨(R u76 Z529 76),Z4619,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u121 Z1274 121),Z5456,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2160 u58 58),Z6716,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2963 121),(R Z7510 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4992 u78 78) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1553,(R (R Z5606 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2310,Z6888,Z2310,Z2310⟩,⟨Z3378,(R Z7710 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3649,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,Z5142,Z971,Z971⟩,⟨Z1820,(R Z5703 u100 100),Z1820,Z1820⟩,⟨(R u121 Z2538 121),(R Z7150 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3860,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 Z1116 94),(R (R (R Z5340 u32 32) u96 96) u100 100),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1997 7),Z5800,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2692,Z7364,Z2692,Z2692⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4919 u78 78),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1343 28),Z5488,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2213,Z6800,Z2213,Z2213⟩,⟨(R u121 Z3048 121),Z7561,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z828 1),(R Z5011 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1601 u96 96),(R (R Z5623 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6913,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3428,Z7772,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3721,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z987 28),Z5167,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1836,Z5729,Z1836,Z1836⟩,⟨(R (R Z2586 u54 54) u58 58),Z7203,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4114 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),Z5383,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2054,Z5831,Z2054,Z2054⟩,⟨Z2831,(R (R Z7397 u116 116) u119 119),Z2831,Z2831⟩⟩,⟨⟨Z644,(R Z4949 u78 78),Z644,Z644⟩,⟨(R Z1388 u92 92),(R (R Z5519 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2236,Z6849,Z2236,Z2236⟩,⟨Z3228,Z7618,Z3228,Z3228⟩⟩,⟨⟨Z882,(R Z5032 u78 78),Z882,Z882⟩,⟨(R u65 Z1698 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2424,Z6967,Z2424,Z2424⟩,⟨Z3498,(R Z7789 u116 116),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3506,(R Z7794 u116 116),(R u1 Z7 1)⟩,⟨Z891,(R Z5037 u78 78),Z891,Z891⟩,⟨Z1712,(R (R Z5647 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2429,Z6983,Z2429,Z2429⟩⟩,⟨⟨Z270,Z3754,Z270,Z270⟩,⟨Z999,Z5176,Z999,Z999⟩,⟨Z1879,Z5734,Z1879,Z1879⟩,⟨(R (R Z2611 u118 118) u122 122),Z7220,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4262 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1195,Z5398,Z1195,Z1195⟩,⟨Z2070,Z5838,Z2070,Z2070⟩,⟨Z2842,(R Z7421 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R Z651 u69 69),(R Z4956 u78 78),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1393,Z5557,Z1393,Z1393⟩,⟨Z2241,(R Z6854 u116 116),Z2241,Z2241⟩,⟨Z3256,(R Z7625 u116 116),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,(R Z7828 u116 116),(R u65 Z33 65)⟩,⟨Z914,Z5071,Z914,Z914⟩,⟨(R Z1759 u100 100),(R Z5666 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2449,(R Z7026 u119 119),Z2449,Z2449⟩⟩,⟨⟨(R u7 Z310 7),Z3793,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1050,(R (R Z5237 u32 32) u96 96),Z1050,Z1050⟩,⟨(R Z1921 u69 69),Z5766,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R Z2663 u116 116),(R Z7270 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z493,(R (R Z4454 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1232 u96 96),(R (R Z5438 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2121 121),Z5858,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z2927 u116 116) u118 118) u119 119),(R Z7478 u119 119),(R (R (R Z2927 u116 116) u118 118) u119 119),(R (R (R Z2927 u116 116) u118 118) u119 119)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4981 u32 32) u78 78) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u94 Z1476 94),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2274,Z6874,Z2274,Z2274⟩,⟨Z3339,Z7674,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3610,(R (R Z7852 u116 116) u119 119),(R u65 Z65 65)⟩,⟨Z950,(R (R Z5124 u32 32) u96 96),Z950,Z950⟩,⟨Z1790,(R Z5691 u100 100),Z1790,Z1790⟩,⟨(R Z2502 u110 110),Z7089,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z334,Z3828,Z334,Z334⟩,⟨Z1082,Z5283,Z1082,Z1082⟩,⟨(R (R Z1976 u110 110) u118 118),Z5785,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2680,Z7303,Z2680,Z2680⟩⟩,⟨⟨(R u76 Z574 76),(R Z4907 u78 78),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1282,Z5472,Z1282,Z1282⟩,⟨(R Z2186 u122 122),Z6742,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3021 57),Z7533,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z4999 u78 78) u100 100),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R Z1577 u32 32),(R (R Z5612 u32 32) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6894,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3388,Z7720,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,⟨Z976,Z5151,Z976,Z976⟩,⟨Z1825,Z5708,Z1825,Z1825⟩,⟨(R u121 Z2548 121),(R Z7162 u119 119),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3868,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),(R (R Z5345 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z5814,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7377,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z602,(R Z4927 u78 78),Z602,Z602⟩,⟨(R u28 Z1350 28),Z5502,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2221,Z6812,Z2221,Z2221⟩,⟨(R u121 Z3059 121),Z7585,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5016 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,(R (R Z5630 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2402,Z6928,Z2402,Z2402⟩,⟨Z3446,Z7778,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3522,Z7799,(R u1 Z15 1)⟩,⟨Z899,(R Z5041 u78 78),Z899,Z899⟩,⟨Z1723,(R (R Z5651 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2433,Z7003,Z2433,Z2433⟩⟩,⟨⟨Z292,Z3763,Z292,Z292⟩,⟨(R (R Z1018 u92 92) u116 116),Z5181,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1897,Z5750,Z1897,Z1897⟩,⟨Z2620,Z7227,Z2620,Z2620⟩⟩,⟨⟨Z440,(R Z4322 u100 100),Z440,Z440⟩,⟨(R Z1207 u32 32),Z5415,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2078 u100 100),Z5843,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2850,Z7455,Z2850,Z2850⟩⟩,⟨⟨Z657,(R Z4960 u78 78),Z657,Z657⟩,⟨(R u28 Z1409 28),Z5570,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2245,Z6858,Z2245,Z2245⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z7634,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3582,Z7833,(R u1 Z37 1)⟩,⟨Z924,(R (R Z5102 u32 32) u96 96),Z924,Z924⟩,⟨Z1763,(R Z5671 u100 100),Z1763,Z1763⟩,⟨Z2453,(R (R Z7036 u116 116) u119 119),Z2453,Z2453⟩⟩,⟨⟨(R u7 Z317 7),Z3801,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1058,(R (R Z5243 u32 32) u96 96),Z1058,Z1058⟩,⟨Z1925,Z5771,Z1925,Z1925⟩,⟨Z2668,Z7278,Z2668,Z2668⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4466 u32 32) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u57 Z1239 57),(R (R Z5442 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z5866,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2946 57),Z7490,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4985 u32 32) u78 78) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1485,(R (R Z5598 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u76 Z2281 76),(R Z6880 u119 119),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3355,Z7682,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z961,(R Z5128 u100 100),Z961,Z961⟩,⟨Z1808,(R Z5695 u100 100),Z1808,Z1808⟩,⟨(R (R Z2506 u110 110) u128 128),Z7112,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z3835,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1103,Z5301,Z1103,Z1103⟩,⟨(R u7 Z1986 7),Z5790,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2684,Z7328,Z2684,Z2684⟩⟩,⟨⟨(R u76 Z581 76),(R Z4911 u78 78),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5479,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2193,(R Z6762 u116 116),Z2193,Z2193⟩,⟨(R u57 Z3031 57),Z7540,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z791 76),(R Z5003 u78 78),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1591,(R (R Z5616 u32 32) u96 96),Z1591,Z1591⟩,⟨(R Z2347 u125 125),Z6898,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3415,Z7727,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3690,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z980,Z5158,Z980,Z980⟩,⟨Z1829,Z5713,Z1829,Z1829⟩,⟨Z2560,Z7179,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z370 71),Z3882,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),(R (R Z5349 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2033,Z5818,Z2033,Z2033⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z7385,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z620,(R Z4937 u78 78),Z620,Z620⟩,⟨Z1378,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1378,Z1378⟩,⟨Z2226,Z6825,Z2226,Z2226⟩,⟨(R u28 Z3091 28),Z7601,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5020 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1674 1),(R (R Z5635 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2407,Z6940,Z2407,Z2407⟩,⟨Z3471,Z7782,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,Z7808,(R u65 Z21 65)⟩,⟨Z905,(R Z5048 u78 78),Z905,Z905⟩,⟨Z1734,(R Z5656 u100 100),Z1734,Z1734⟩,⟨Z2438,Z7010,Z2438,Z2438⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3780,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨Z1023,Z5187,Z1023,Z1023⟩,⟨Z1902,Z5755,Z1902,Z1902⟩,⟨Z2635,Z7244,Z2635,Z2635⟩⟩,⟨⟨(R u76 Z469 76),(R (R (R Z4422 u32 32) u96 96) u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1215,Z5430,Z1215,Z1215⟩,⟨(R u57 Z2086 57),Z5848,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2885,Z7462,Z2885,Z2885⟩⟩,⟨⟨Z705,(R Z4969 u78 78),Z705,Z705⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),Z5586,(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨Z2253,Z6864,Z2253,Z2253⟩,⟨Z3319,Z7654,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R Z7838 u116 116),(R u1 Z41 1)⟩,⟨Z938,(R (R Z5116 u32 32) u96 96),Z938,Z938⟩,⟨Z1770,(R Z5676 u100 100),Z1770,Z1770⟩,⟨Z2463,Z7060,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z322 71),Z3818,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1070 u69 69),(R Z5249 u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1951,Z5776,Z1951,Z1951⟩,⟨Z2672,(R Z7282 u119 119),Z2672,Z2672⟩⟩,⟨⟨(R u76 Z523 76),Z4554,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 Z1268 121),(R Z5447 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2149 46),Z5872,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2957 121),Z7503,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4989 u32 32) u78 78) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5602 u32 32) u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2295,Z6885,Z2295,Z2295⟩,⟨Z3373,Z7701,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3644,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z968,(R Z5135 u100 100),Z968,Z968⟩,⟨(R Z1816 u100 100),(R Z5700 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u57 Z2518 57),Z7141,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z342 7),Z3854,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 Z1110 94),(R (R Z5314 u32 32) u96 96),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1993 7),Z5796,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2689,Z7347,Z2689,Z2689⟩⟩,⟨⟨(R u76 Z590 76),(R Z4916 u78 78),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u94 Z1331 94),Z5484,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2207,Z6787,Z2207,Z2207⟩,⟨(R u121 Z3045 121),Z7553,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5008 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1597,(R (R Z5620 u32 32) u96 96),Z1597,Z1597⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6905,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3424,Z7769,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3708,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z984 28),Z5164,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1833,Z5723,Z1833,Z1833⟩,⟨(R (R Z2582 u54 54) u58 58),Z7196,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),Z3886,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),(R Z5360 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,Z5822,Z2047,Z2047⟩,⟨Z2826,Z7392,Z2826,Z2826⟩⟩,⟨⟨Z637,(R Z4944 u78 78),Z637,Z637⟩,⟨Z1385,(R (R Z5515 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2233,Z6835,Z2233,Z2233⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7614,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z875,(R Z5029 u78 78),Z875,Z875⟩,⟨(R u65 Z1692 65),(R (R Z5639 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2413,Z6955,Z2413,Z2413⟩,⟨Z3489,(R Z7786 u119 119),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3550,Z7819,(R u65 Z26 65)⟩,⟨Z910,(R Z5056 u78 78),Z910,Z910⟩,⟨Z1755,(R Z5661 u100 100),Z1755,Z1755⟩,⟨Z2443,Z7022,Z2443,Z2443⟩⟩,⟨⟨(R u7 Z305 7),Z3787,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1046,(R (R Z5209 u32 32) u96 96),Z1046,Z1046⟩,⟨Z1911,Z5759,Z1911,Z1911⟩,⟨Z2659,Z7261,Z2659,Z2659⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4442 u32 32) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1227,(R (R Z5434 u32 32) u96 96),Z1227,Z1227⟩,⟨(R u121 Z2112 121),Z5852,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7474,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4975 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1464,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1464,Z1464⟩,⟨(R Z2266 u12 12),Z6870,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3325,Z7661,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R (R Z7848 u116 116) u119 119),(R u1 Z45 1)⟩,⟨Z943,(R (R Z5120 u32 32) u96 96),Z943,Z943⟩,⟨Z1782,(R Z5686 u100 100),Z1782,Z1782⟩,⟨Z2487,Z7069,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z330 71),Z3824,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1075 u69 69),Z5268,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5781,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2676,Z7294,Z2676,Z2676⟩⟩,⟨⟨Z531,Z4646,Z531,Z531⟩,⟨(R u121 Z1276 121),Z5465,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2164,Z6725,Z2164,Z2164⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7513,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4993 u78 78) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1566,(R (R Z5608 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2332,Z6889,Z2332,Z2332⟩,⟨Z3382,Z7712,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3651,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z972 28),Z5143,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1821,(R Z5704 u100 100),Z1821,Z1821⟩,⟨(R u121 Z2541 121),Z7152,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3861,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1119 94),(R (R Z5341 u32 32) u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2007 71),Z5805,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2719,Z7366,Z2719,Z2719⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4920 u78 78),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1346 28),Z5490,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2214,Z6802,Z2214,Z2214⟩,⟨(R u121 Z3055 121),(R Z7562 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z830 1),(R Z5012 u78 78),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1602 u96 96),(R (R Z5624 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6919,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3430,(R Z7774 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3722,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z988 28),Z5170,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1837,Z5730,Z1837,Z1837⟩,⟨Z2596,Z7204,Z2596,Z2596⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4138 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),Z5388,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,Z5833,Z2055,Z2055⟩,⟨Z2833,Z7405,Z2833,Z2833⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z4950 u78 78),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R Z1389 u92 92),Z5543,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2237,Z6850,Z2237,Z2237⟩,⟨Z3231,Z7619,Z3231,Z3231⟩⟩,⟨⟨Z884,(R Z5033 u78 78),Z884,Z884⟩,⟨(R u65 Z1700 65),(R (R Z5643 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2425,(R Z6969 u116 116),Z2425,Z2425⟩,⟨Z3500,(R Z7790 u119 119),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41004 ok41004)
