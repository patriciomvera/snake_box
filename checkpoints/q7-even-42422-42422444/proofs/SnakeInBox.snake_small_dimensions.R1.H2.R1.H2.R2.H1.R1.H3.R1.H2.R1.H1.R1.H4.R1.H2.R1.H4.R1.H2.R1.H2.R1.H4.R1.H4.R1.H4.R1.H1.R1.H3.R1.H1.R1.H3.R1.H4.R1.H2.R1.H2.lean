import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s23670 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14630469656) (lf 90117) (lf 90117)) (node (lf 8781505959783715651750) (lf 9150611991234194735176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 7453340371076686266388) (lf 14430134419) (lf 14430134419)) (lf 1810621)) (node (node (lf 81000834017446539126980612) (lf 136347898544152) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 66524279119897) (lf 1103478675661520916) (lf 66524279119897) (lf 66524279119897)) (node (lf 1558295504352788506) (lf 765702103586127908) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457325)) (node (node (lf 14362787991) (lf 136351522422836) (lf 14362787991) (lf 14362787991)) (node (lf 55531042086981) (lf 7231790284410349322248) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911075) (lf 936856481612562500) (lf 16040911075) (lf 16040911075)) (lf 3359091)) (node (node (lf 8412526040113556504708) (lf 9150404810258172526636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8043708269824413548682) (lf 6125012663782550487052) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7584161873) (lf 819754097556504628))) (node (node (node (lf 1597603) (lf 963869282075574296) (lf 1597603) (lf 1597603)) (node (lf 12550856883) (lf 8412679184486756958292) (lf 12550856883) (lf 12550856883)) (node (lf 9002984002601856041108) (lf 7453223278585886048278) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211529)) (node (node (lf 13825851530) (lf 954857684640038940) (lf 13825851530) (lf 13825851530)) (node (lf 855787295844155546) (lf 1103500666968145956) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364418591) (lf 882796793409601574) (lf 69825364418591) (lf 69825364418591)) (lf 3506491)) (node (node (lf 85231410240267290920763402) (lf 136351925076026) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412670170696942895236) (lf 6494019600652427411464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66528037642313) (lf 1138712)) (node (node (lf 10994520702001000833034) (lf 8412535051706494795828) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8707854107422429315212) (lf 7453250294686092181516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 679987) (lf 1080963973643681803))) (node (node (node (lf 10000375941) (lf 954873077803057176) (lf 10000375941) (lf 10000375941)) (node (lf 103915996881045) (lf 8855419057754612645974) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577716439) (lf 7674728322658879438870) (lf 16577716439) (lf 16577716439)) (lf 3195157)) (node (node (lf 12013723795) (lf 1026937269984591900) (lf 12013723795) (lf 12013723795)) (node (lf 12819292335) (lf 1103492971191943216) (lf 12819292335) (lf 12819292335)) (node (lf 1777873) (lf 909820590197129258) (lf 1777873) (lf 1777873)) (lf 3244369)) (node (node (lf 6375858207) (lf 131955086458956) (lf 6375858207) (lf 6375858207)) (node (lf 126458200178882) (lf 7969903241739952013320) (lf 126458200178882) (lf 126458200178882)) (lf 130857723052202) (lf 100064886702108)) (node (node (lf 95119232770189) (lf 9150611980239078457396) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827023) (lf 7969903243938975268876) (lf 1827023) (lf 1827023)) (lf 2007221) (lf 981902375839809622))) (node (node (node (lf 13422895236) (lf 116556688949272) (lf 13422895236) (lf 13422895236)) (node (lf 101717107859607) (lf 1103472077786349576) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900403601361141784) (lf 7453232287984164061210) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3195173)) (node (node (lf 116558232961156) (lf 117659287601196) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624713411) (lf 1103512764549021776) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339044) (lf 882806689014251576) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3514795)) (node (node (lf 55528894341157) (lf 131956025983066) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270277) (lf 7453151215494289850380) (lf 14564270277) (lf 14564270277)) (lf 13503521126143398363182) (lf 14362435670)) (node (node (lf 3154468903) (lf 1035927978309894198) (lf 3154468903) (lf 3154468903)) (node (lf 132505178579145) (lf 7010501419716539875348) (lf 132505178579145) (lf 132505178579145)) (lf 16577650871) (lf 116553869918232)))) (node (node (node (node (lf 286731) (lf 16643981336) (lf 286731) (lf 286731)) (node (lf 1369155862660497424) (lf 1080973870188331080) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1531272257522516036) (lf 8191237155624174780436) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 14093884494345342271550)) (node (node (lf 112161729912970) (lf 12482723868) (lf 112161729912970) (lf 112161729912970)) (node (lf 16711622839) (lf 1103492969312894996) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867162) (lf 7453313358275015016484) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309873)) (node (node (lf 31337759301641) (lf 112162400469046) (lf 31337759301641) (lf 31337759301641)) (node (lf 125908377182403) (lf 6789077433839769534472) (lf 125908377182403) (lf 125908377182403)) (lf 16040911015) (lf 3539315)) (node (node (lf 10847144912193109417990) (lf 900814491930394668) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 42336231399437) (lf 7010456379322219577356) (lf 42336231399437) (lf 42336231399437)) (lf 132507191877809) (lf 963869285632622644))) (node (node (node (lf 1409359877) (lf 98964502642712) (lf 1409359877) (lf 1409359877)) (node (lf 12550824083) (lf 9150566961834990714964) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 7969741119849947774998) (lf 52232775720983) (lf 52232775720983)) (lf 3326217)) (node (node (lf 3288473609) (lf 1116991671687872540) (lf 3288473609) (lf 3288473609)) (node (lf 12685107381) (lf 1103478676869480486) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 972868785957175334) (lf 14967070935) (lf 14967070935)) (lf 3277119)) (node (node (lf 119857170497674) (lf 117661166649416) (lf 119857170497674) (lf 119857170497674)) (node (lf 15503794371) (lf 7231952413996934955016) (lf 15503794371) (lf 15503794371)) (lf 13282196226605860028488) (lf 102263909990424)) (node (node (lf 102816082649251) (lf 8486421107193269551156) (lf 102816082649251) (lf 102816082649251)) (node (lf 6376005711) (lf 7674638245168773726220) (lf 6376005711) (lf 6376005711)) (lf 2007251) (lf 1116994971498381370))) (node (node (node (lf 13221666949) (lf 954875276826345496) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424645268) (lf 1080981566769725526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 7969903249436533407766) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 7748434236364146507923) (lf 981902372551442460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308721) (lf 1103492971728814136) (lf 12819308721) (lf 12819308721)) (node (lf 15504023779) (lf 7453340386469849055280) (lf 15504023779) (lf 15504023779)) (lf 3424597)) (node (node (lf 2886000675) (lf 119860995244116) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 936823496263729160) (lf 44535120437257) (lf 44535120437257)) (lf 1941733) (lf 116553869918219)) (node (node (lf 103915460010125) (lf 1080962875072053300) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434573) (lf 6272568606372032331796) (lf 62127843434573) (lf 62127843434573)) (lf 8121147479) (lf 119856096591962))) (node (node (node (lf 106507) (lf 117656200593432) (lf 106507) (lf 106507)) (node (lf 135802505322647) (lf 1103492968507588616) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384969) (lf 7453277323980437848090) (lf 14564384969) (lf 14564384969)) (lf 3211559)) (node (node (lf 1237015) (lf 131952938975276) (lf 1237015) (lf 1237015)) (node (lf 1728707) (lf 134706147213416) (lf 1728707) (lf 1728707)) (node (lf 130307497681061) (lf 936849884542795832) (lf 130307497681061) (lf 130307497681061)) (lf 3457381)) (node (node (lf 10773348927598900822020) (lf 131956697071716) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14564270217) (lf 666609717644263436) (lf 14564270217) (lf 14564270217)) (lf 16175194343) (lf 16107266160)) (node (node (lf 7449468967) (lf 954865384040333370) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 8191093040436098662420) (lf 1728595) (lf 1728595)) (lf 8121032761) (lf 126450682527768)))) (node (node (node (node (lf 1204357) (lf 954857684640038936) (lf 1204357) (lf 1204357)) (node (lf 131953275027628) (lf 963882478899740748) (lf 131953275027628) (lf 131953275027628)) (node (lf 119311307530437) (lf 972858890352525332) (lf 119311307530437) (lf 119311307530437)) (lf 3162371)) (node (node (lf 647185) (lf 14630469660) (lf 647185) (lf 647185)) (node (lf 34638576050203) (lf 1103500666028621846) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 882795693897973796) (lf 14832853205) (lf 14832853205)) (lf 3473717)) (node (node (lf 48929945329673) (lf 125356540198966) (lf 48929945329673) (lf 48929945329673)) (node (lf 117111478853765) (lf 675614717875765256) (lf 117111478853765) (lf 117111478853765)) (lf 66527500755045) (lf 3506553)) (node (node (lf 127005875364007) (lf 954857687458938924) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510062301381) (lf 693631315408535564) (lf 121510062301381) (lf 121510062301381)) (lf 1085498367919390896) (lf 98965375664180))) (node (node (node (lf 2483134469) (lf 963870381587218456) (lf 2483134469) (lf 2483134469)) (node (lf 1387139475112869908) (lf 9150611997831264501844) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 12618104422856248672278) (lf 7969786155846221561878) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293453)) (node (node (lf 1543675923) (lf 981884780365135900) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 1103500667102363686) (lf 12685058221) (lf 12685058221)) (node (lf 122610177982670) (lf 7453313361573549899818) (lf 122610177982670) (lf 122610177982670)) (lf 3457347)) (node (node (lf 156132597514252) (lf 131954818023496) (lf 156132597514252) (lf 156132597514252)) (node (lf 14430101699) (lf 828737105206640648) (lf 14430101699) (lf 14430101699)) (lf 15906660523) (lf 119856096296984)) (node (node (lf 1417261) (lf 8412670159695316156468) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 7453313345080875483148) (lf 7449862223) (lf 7449862223)) (lf 2023603) (lf 963882479772155980))) (node (node (node (lf 319495) (lf 1035940071326973976) (lf 319495) (lf 319495)) (node (lf 34638441930775) (lf 9150666049822886068324) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882121) (lf 936831192845123606) (lf 66526426882121) (lf 66526426882121)) (lf 3162395)) (node (node (lf 46732801155093) (lf 1117024657037197340) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548473) (lf 1103496271069052996) (lf 1548473) (lf 1548473)) (node (lf 1892579) (lf 7969903263730184568880) (lf 1892579) (lf 1892579)) (lf 3359063)) (node (node (lf 15235063971) (lf 136353669906516) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 5682263784414951669772) (lf 57730333810761) (lf 57730333810761)) (lf 16175177933) (lf 125353654517788)) (node (node (lf 8707709976289488486540) (lf 918834387998048310) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901283135817486237712) (lf 7453160227091591118868) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7986798679) (lf 131950724497520))) (node (node (node (lf 1155211) (lf 1080989262411497496) (lf 1155211) (lf 1155211)) (node (lf 9076653869361651925142) (lf 1103463281961631756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885013) (lf 7453340374375221149722) (lf 16711885013) (lf 16711885013)) (lf 3326247)) (node (node (lf 84023517438318590189256710) (lf 109963242962996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1613893) (lf 6272523563778688778248) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260004) (lf 882809987549134910) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3228009)) (node (node (lf 99517413499013) (lf 136354877866086) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 6272568601973985820684) (lf 1663051) (lf 1663051)) (lf 132507192058031) (lf 1138814)) (node (node (lf 12819243183) (lf 8855355999663247949896) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 7453250299084138692628) (lf 6107619411) (lf 6107619411)) (lf 136905708437688) (lf 11543085080)))) (node (node (node (node (lf 1335435) (lf 1035922479140667416) (lf 1335435) (lf 1335435)) (node (lf 12282405043) (lf 9150666036628746534988) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 7674539171474529533974) (lf 119311307415701) (lf 119311307415701)) (lf 3318163)) (node (node (lf 81605370723245044590002182) (lf 16643981340) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015911276699) (lf 1103483074781839396) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832804045) (lf 7453277330577507614758) (lf 14832804045) (lf 14832804045)) (lf 3522871)) (node (node (lf 1269787) (lf 12214845494) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 6493992579054663139336) (lf 125908377182341) (lf 125908377182341)) (lf 66527500755017) (lf 3359103)) (node (node (lf 126456052433063) (lf 1035922480751755308) (lf 126456052433063) (lf 126456052433063)) (node (lf 8707854109071898132676) (lf 7969732107153134878732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974931) (lf 954863185889493046))) (node (node (node (lf 9463472261) (lf 1080963973643681816) (lf 9463472261) (lf 9463472261)) (node (lf 101716973740181) (lf 9150666041026793046100) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577667287) (lf 828744801788035094) (lf 16577667287) (lf 16577667287)) (lf 3260687)) (node (node (lf 10403094675) (lf 1117002666804314140) (lf 10403094675) (lf 10403094675)) (node (lf 11732696719070564040734) (lf 1103500667370799146) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1827025) (lf 882798992432857130) (lf 1827025) (lf 1827025)) (lf 3195211)) (node (node (lf 4228112411) (lf 117661435084876) (lf 4228112411) (lf 4228112411)) (node (lf 117661570236610) (lf 7674728314962298044424) (lf 117661570236610) (lf 117661570236610)) (lf 16040681643) (lf 94567328481308)) (node (node (lf 26941055082509) (lf 9150548929844295155764) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 7453340366678639755276) (lf 16040730831) (lf 16040730831)) (lf 1108019663920054450) (lf 963886877818667092))) (node (node (node (lf 9740205138888510980100) (lf 963886874261880856) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93696104730989123407855638) (lf 1117019159881777254) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972287513) (lf 6493992588950267789338) (lf 48933972287513) (lf 48933972287513)) (lf 3375389)) (node (node (lf 83418980840614172431630340) (lf 100067101294636) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1597507) (lf 1103496271471706186) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 972874283515314224) (lf 1859747) (lf 1859747)) (lf 3490139)) (node (node (lf 12013887651) (lf 126458199326806) (lf 12013887651) (lf 12013887651)) (node (lf 12101532535098593321028) (lf 6493920523659648335884) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 15906480301) (lf 12080734260)) (node (node (lf 3288719403) (lf 8043744286519220420662) (lf 3288719403) (lf 3288719403)) (node (lf 14027448521) (lf 7453178241490100633620) (lf 14027448521) (lf 14027448521)) (lf 16712130775) (lf 100059182235672))) (node (node (node (lf 1155085) (lf 1117019159478976536) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 134699570495500) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 7969903251635556663322) (lf 1794139) (lf 1794139)) (lf 3260715)) (node (node (lf 118209782145171) (lf 119858847760436) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042021443) (lf 7674476113383164837896) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 909831585313407038) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 810742502000967812) (lf 16644030584) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893214411) (lf 7674521151578461880332) (lf 13893214411) (lf 13893214411)) (lf 1974385) (lf 963864887586111532)) (node (node (lf 16040452267) (lf 954873080621727816) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 7453313349478921994260) (lf 14295916739) (lf 14295916739)) (lf 2007261) (lf 13422362648))))) (node (node (node (node (node (lf 155653) (lf 15301640216) (lf 155653) (lf 155653)) (node (lf 1450033) (lf 9150620998433449492552) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 7969849205141493235732) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 134156258083004)) (node (node (lf 94567463469188) (lf 11543085084) (lf 94567463469188) (lf 94567463469188)) (node (lf 1405154423445291032) (lf 1103483073708097556) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 122610379350171) (lf 7453277329477995986980) (lf 122610379350171) (lf 122610379350171)) (lf 3178801)) (node (node (lf 13745439023113) (lf 12080627764) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111478853827) (lf 7453151213295266594824) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526567) (lf 972885278631592004) (lf 131407143526567) (lf 131407143526567)) (lf 3424627)) (node (node (lf 1026919682631049348) (lf 837764097147093036) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1679437) (lf 6272586616372495335436) (lf 1679437) (lf 1679437)) (lf 7584161841) (lf 954862082686615563))) (node (node (node (lf 873787397950750852) (lf 1026919677798285336) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12282388643) (lf 8855401042256591503444) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 7969732112650693017622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227913)) (node (node (lf 1140957193) (lf 94566456066076) (lf 1140957193) (lf 1140957193)) (node (lf 846779546229620890) (lf 134701181108260) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12913148743045081579550) (lf 7674755353052736733222) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162431)) (node (node (lf 85232590831888008332066826) (lf 12483280954) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412670172895966150788) (lf 7453250292487068925960) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13282160193960349040712) (lf 94567328481304)) (node (node (lf 10994520702000933650442) (lf 819754096684089396) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707854109071898083468) (lf 7969759128750899150860) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1666396739890462770) (lf 1116992772475125814))) (node (node (node (lf 11074117765) (lf 963880277192015896) (lf 11074117765) (lf 11074117765)) (node (lf 9002857885867424759972) (lf 9150611998930776129622) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038103) (lf 7969876227838769135638) (lf 14967038103) (lf 14967038103)) (lf 3227925)) (node (node (lf 14161207443) (lf 1080980466318344220) (lf 14161207443) (lf 14161207443)) (node (lf 105015844192430) (lf 1103496269726875696) (lf 105015844192430) (lf 105015844192430)) (node (lf 122060556402896) (lf 8781559999676346351658) (lf 122060556402896) (lf 122060556402896)) (lf 3342673)) (node (node (lf 1335331) (lf 136353133035596) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 8191264170624869285896) (lf 1646665) (lf 1646665)) (lf 129757540335786) (lf 102263909990428)) (node (node (lf 97318390243469) (lf 9150620987438333214772) (lf 97318390243469) (lf 97318390243469)) (node (lf 1958095) (lf 909804097522712588) (lf 1958095) (lf 1958095)) (lf 2023543) (lf 117657073336406))) (node (node (node (lf 13422895236) (lf 1026938369496236056) (lf 13422895236) (lf 13422895236)) (node (lf 105015642841239) (lf 1103478674856214536) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384981) (lf 8191102050933888303130) (lf 14564384981) (lf 14564384981)) (lf 3227941)) (node (node (lf 116560313360530) (lf 119858310889516) (lf 116560313360530) (lf 116560313360530)) (node (lf 14161584323) (lf 134704670769240) (lf 14161584323) (lf 14161584323)) (node (lf 13134550210374361710628) (lf 7674755362948341383224) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3375461)) (node (node (lf 55528894275589) (lf 136354072559706) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490495625) (lf 7674512144379207122956) (lf 13490495625) (lf 13490495625)) (lf 13503584177088541343790) (lf 15301959780)) (node (node (lf 4228243499) (lf 1080963974583681078) (lf 4228243499) (lf 4228243499)) (node (lf 16174948557) (lf 7231862348601457147924) (lf 16174948557) (lf 16174948557)) (lf 1117028512710705334) (lf 117653515763736)))) (node (node (node (node (lf 286739) (lf 1032216) (lf 286739) (lf 286739)) (node (lf 11879702701) (lf 1117002667207360584) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522515988) (lf 882786897804951572) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1040505)) (node (node (lf 139275) (lf 13422362652) (lf 139275) (lf 139275)) (node (lf 16711622837) (lf 1103500665894404116) (lf 16711622837) (lf 16711622837)) (node (lf 999920078253801626) (lf 828752498369429540) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375413)) (node (node (lf 48929945346057) (lf 116560447045686) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111747322053) (lf 7231799291609604079624) (lf 117111747322053) (lf 117111747322053)) (lf 16577781927) (lf 3252619)) (node (node (lf 88859811120685952352403462) (lf 918828890439909420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 7231817308207136849932) (lf 44535388872717) (lf 44535388872717)) (lf 132507057660081) (lf 981883684142137396))) (node (node (node (lf 2483101701) (lf 900819985864507416) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 981901275455766612) (lf 1482805) (lf 1482805)) (node (lf 12618104422856315822162) (lf 6494019608349008805910) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3178765)) (node (node (lf 5435957257) (lf 98964502642716) (lf 5435957257) (lf 5435957257)) (node (lf 12685107373) (lf 1103489671985922086) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 7453277332776530870314) (lf 14967070927) (lf 14967070927)) (lf 3309887)) (node (node (lf 981886983751221386) (lf 119860189937736) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14430101705) (lf 7453313342881852227592) (lf 14430101705) (lf 14430101705)) (lf 16040960227) (lf 112159514787864)) (node (node (lf 12550791339) (lf 9150503893848021368884) (lf 12550791339) (lf 12550791339)) (node (lf 7449747535) (lf 7969786150348663422988) (lf 7449747535) (lf 7449747535)) (lf 2007219) (lf 102263910547514))) (node (node (node (lf 13221798021) (lf 963882476215304216) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 9150612001129799385178) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 8191264178321450680342) (lf 48934106603593) (lf 48934106603593)) (lf 3293463)) (node (node (lf 1220629) (lf 1117012562409111580) (lf 1220629) (lf 1220629)) (node (lf 1564857) (lf 134702523285560) (lf 1564857) (lf 1564857)) (node (lf 1876195) (lf 7453367408067613327408) (lf 1876195) (lf 1876195)) (lf 3473749)) (node (node (lf 11208532131) (lf 125358553464916) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 972852293282758664) (lf 57730333745221) (lf 57730333745221)) (lf 1941709) (lf 116557561364508)) (node (node (lf 6936768500368374268044) (lf 1116991672091082804) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434569) (lf 6789077440436839301140) (lf 62127843434569) (lf 62127843434569)) (lf 8121147447) (lf 1117018061242564708))) (node (node (node (lf 221195) (lf 1080983764853276696) (lf 221195) (lf 221195)) (node (lf 135801968320663) (lf 1103496267042521096) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885015) (lf 7453313352777456877594) (lf 16711885015) (lf 16711885015)) (lf 3227943)) (node (node (lf 47832447000599) (lf 136350985551916) (lf 47832447000599) (lf 47832447000599)) (node (lf 1859779) (lf 5460866824533992112136) (lf 1859779) (lf 1859779)) (node (lf 125909316706469) (lf 972878681561825336) (lf 125909316706469) (lf 125909316706469)) (lf 3506533)) (node (node (lf 99517413499043) (lf 136354743648356) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912455598217) (lf 8781316788803793485836) (lf 114912455598217) (lf 114912455598217)) (lf 16175194319) (lf 16643981323)) (node (node (lf 7449600047) (lf 9150611983537613340730) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 738671709728833556) (lf 5839167571) (lf 5839167571)) (lf 66527500640313) (lf 131948911755288)))) (node (node (node (node (lf 1335429) (lf 963864884028997656) (lf 1335429) (lf 1335429)) (node (lf 3691421747) (lf 9150566957436944203852) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 7010456384819777716246) (lf 119311307530389) (lf 119311307530389)) (lf 3195139)) (node (node (lf 385055) (lf 15301640220) (lf 385055) (lf 385055)) (node (lf 32439015923739) (lf 134700241584150) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853197) (lf 972867686445547556) (lf 14832853197) (lf 14832853197)) (lf 3506485)) (node (node (lf 48932092846101) (lf 126456051843126) (lf 48932092846101) (lf 48932092846101)) (node (lf 125907571875973) (lf 7453178234893030866952) (lf 125907571875973) (lf 125907571875973)) (lf 57731273498697) (lf 3187075)) (node (node (lf 100067236438178) (lf 8412679162496524402732) (lf 100067236438178) (lf 100067236438178)) (node (lf 114912724033677) (lf 6789140486433576091660) (lf 114912724033677) (lf 114912724033677)) (lf 132507124760752) (lf 837769595577647158))) (node (node (node (lf 4630618117) (lf 981884780365135896) (lf 4630618117) (lf 4630618117)) (node (lf 1387137825643986964) (lf 1026937271729553492) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14564384979) (lf 7231952421693516349462) (lf 14564384979) (lf 14564384979)) (lf 3162383)) (node (node (lf 1812111379) (lf 1116992771199516700) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 134701315325990) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 828755796904312874) (lf 1827037) (lf 1827037)) (lf 3408201)) (node (node (lf 1279038238836817932) (lf 136352864600136) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15503843523) (lf 7453340364479616499720) (lf 15503843523) (lf 15503843523)) (lf 15906463915) (lf 136348770959384)) (node (node (lf 26941055131685) (lf 8855392017465150701620) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 7674674273965792755724) (lf 14027448523) (lf 14027448523)) (lf 1859795) (lf 981896878281670732))) (node (node (node (lf 1122313) (lf 1080976068271767576) (lf 1122313) (lf 1122313)) (node (lf 31339772698647) (lf 1080989263351119972) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106505241) (lf 972859989864153110) (lf 48934106505241) (lf 48934106505241)) (lf 3195163)) (node (node (lf 46732801187861) (lf 131949851967516) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548465) (lf 1103500669115629636) (lf 1548465) (lf 1548465)) (node (lf 15504007363) (lf 8191264192615101841456) (lf 15504007363) (lf 15504007363)) (lf 3408215)) (node (node (lf 11476983971) (lf 14228111444) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 6051198665889813790732) (lf 48933703852041) (lf 48933703852041)) (lf 16175177901) (lf 136348770959388)) (node (node (lf 8707709974640019669132) (lf 7896161326730020814902) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716465226540187664) (lf 7969669061156398088212) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 7986798647) (lf 136348771008632))) (node (node (node (lf 1269899) (lf 1117018059967332376) (lf 1269899) (lf 1269899)) (node (lf 9076626847213796245654) (lf 1103478675124649996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762026697) (lf 8191210137324945391642) (lf 136903762026697) (lf 136903762026697)) (lf 3162411)) (node (node (lf 84023517546404981246148614) (lf 112162266251316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 42336097181763) (lf 6493884492663606050824) (lf 42336097181763) (lf 42336097181763)) (node (lf 1099004218327990436) (lf 7674755366246876266558) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3309929)) (node (node (lf 125906229502117) (lf 15436071014) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175202411205714526218) (lf 6493929530858903093260) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16040911055) (lf 810742500255236140)) (node (node (lf 16040468655) (lf 9150503904843137646664) (lf 16040468655) (lf 16040468655)) (node (lf 6107586627) (lf 7453277320681902964756) (lf 6107586627) (lf 6107586627)) (lf 1121531563521802424) (lf 12080021528)))) (node (node (node (node (lf 1597579) (lf 1080958476085461016) (lf 1597579) (lf 1597579)) (node (lf 12550840499) (lf 1080976069211586636) (lf 12550840499) (lf 12550840499)) (node (lf 121510330671253) (lf 8191048005539336503318) (lf 121510330671253) (lf 121510330671253)) (lf 3514795)) (node (node (lf 1433739) (lf 1032220) (lf 1433739) (lf 1433739)) (node (lf 105015911211163) (lf 1103489671851704356) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 7453313359374526644262) (lf 1826911) (lf 1826911)) (lf 3277113)) (node (node (lf 32437673631771) (lf 109963645616186) (lf 32437673631771) (lf 32437673631771)) (node (lf 8412670172896167502018) (lf 7453223270889304653832) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 66528037642341) (lf 3383707)) (node (node (lf 1035927981531652258) (lf 9150666019036560490540) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8117504253868195217548) (lf 738667311682322444) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974899) (lf 963870385144250422))) (node (node (node (lf 10000343173) (lf 1116992771199516696) (lf 10000343173) (lf 10000343173)) (node (lf 99517816152213) (lf 1080980467258097748) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384919) (lf 7453340372176197894166) (lf 14564384919) (lf 14564384919)) (lf 3293455)) (node (node (lf 12013707411) (lf 109959619084316) (lf 12013707411) (lf 12013707411)) (node (lf 96114251522628260181950494) (lf 134701583761450) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832836817) (lf 7674755355251759988778) (lf 14832836817) (lf 14832836817)) (lf 3342667)) (node (node (lf 6375596059) (lf 119860458373196) (lf 6375596059) (lf 6375596059)) (node (lf 126457663258818) (lf 7969876220142187741192) (lf 126457663258818) (lf 126457663258818)) (lf 15235375275) (lf 98959536390155)) (node (node (lf 1351104630041640972) (lf 963869284760207412) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695947) (lf 7453367388276404027404) (lf 1695947) (lf 1695947)) (lf 2040053) (lf 981901276328181844))) (node (node (node (lf 9740205143286557491204) (lf 1026937269984591896) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101717107957911) (lf 1117024657439916144) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865689) (lf 6789140494130157486106) (lf 66526426865689) (lf 66526426865689)) (lf 3440925)) (node (node (lf 117110136283283) (lf 102266124582956) (lf 117110136283283) (lf 117110136283283)) (node (lf 5033730115) (lf 1103500669518282826) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 7453340390867895566392) (lf 1876069) (lf 1876069)) (lf 3277151)) (node (node (lf 15235113123) (lf 131955757547606) (lf 15235113123) (lf 15235113123)) (node (lf 12101532535098123517960) (lf 6789068428839538032652) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1957999) (lf 12214951990)) (node (node (lf 3288719399) (lf 9150548930943806783542) (lf 3288719399) (lf 3288719399)) (node (lf 132505178595529) (lf 6272631656766815633428) (lf 132505178595529) (lf 132505178595529)) (lf 16712130743) (lf 102258473926680))) (node (node (node (lf 42334217805837) (lf 126452293746712) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772813337) (lf 1103464382010146836) (lf 31339772813337) (lf 31339772813337)) (node (lf 52232909840411) (lf 7453232293481722200100) (lf 52232909840411) (lf 52232909840411)) (lf 3309867)) (node (node (lf 12215050386) (lf 125356405981236) (lf 12215050386) (lf 12215050386)) (node (lf 46734412161093) (lf 5534689829625983565832) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616103) (lf 8781560010671462629438) (lf 61029942616103) (lf 61029942616103)) (lf 3309935)) (node (node (lf 1026919682631049378) (lf 7822230229749414133804) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14698520779) (lf 7969669056758351577100) (lf 14698520779) (lf 14698520779)) (lf 62129856913489) (lf 981879286095626284)) (node (node (lf 12819226791) (lf 9150548940839411433544) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 7674674278363839266836) (lf 14295916691) (lf 14295916691)) (lf 2007229) (lf 13690830872))))) (node (node (node (node (node (lf 286725) (lf 15435874328) (lf 286725) (lf 286725)) (node (lf 1369121227842879504) (lf 1035937873914544200) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1744981) (lf 7674728321559367811092) (lf 1744981) (lf 1744981)) (lf 8523604031)) (node (node (lf 112159649513604) (lf 12080021532) (lf 112159649513604) (lf 112159649513604)) (node (lf 1405189058262908952) (lf 1103486372243030036) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 122610245066907) (lf 7969786163542802956324) (lf 122610245066907) (lf 122610245066907)) (lf 3211569)) (node (node (lf 31337759301653) (lf 102266795671606) (lf 31337759301653) (lf 31337759301653)) (node (lf 125907571876035) (lf 7969660047360073564168) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007335) (lf 7969930299621600002122) (lf 15504007335) (lf 15504007335)) (lf 3473779)) (node (node (lf 10846928735012479320070) (lf 7822320301741961707564) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921925) (lf 6493947545257412608012) (lf 44535388921925) (lf 44535388921925)) (lf 62129454063665) (lf 954862086377865268))) (node (node (node (lf 1089541) (lf 1080962874132037656) (lf 1089541) (lf 1089541)) (node (lf 12282388627) (lf 9150548947436481200212) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 738672809240461334) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3260681)) (node (node (lf 3288473613) (lf 1026919677798285340) (lf 3288473613) (lf 3288473613)) (node (lf 855786745484361882) (lf 1103512761596231716) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913288357382309134366) (lf 7969903258232626429990) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3211583)) (node (node (lf 85232590957989897410068490) (lf 112163608428616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670172896167501956) (lf 7453277314084833198088) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 13282196222757368004680) (lf 98965375057944)) (node (node (lf 11745468587) (lf 9150485879449511854132) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 765688909446594572) (lf 1695823) (lf 1695823)) (lf 2023669) (lf 100064887291958))) (node (node (node (lf 13221601413) (lf 1117002666804314136) (lf 13221601413) (lf 13221601413)) (node (lf 9002857885867424759956) (lf 1026938371241181270) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577650839) (lf 882787997316579350) (lf 16577650839) (lf 16577650839)) (lf 3162391)) (node (node (lf 12013756563) (lf 1117009263874179100) (lf 12013756563) (lf 12013756563)) (node (lf 12819341489) (lf 1103500667773452336) (lf 12819341489) (lf 12819341489)) (node (lf 6913040483) (lf 972870984980430890) (lf 6913040483) (lf 6913040483)) (lf 3375445)) (node (node (lf 2617548835) (lf 13691240524) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 909801898499457032) (lf 48933703852101) (lf 48933703852101)) (lf 130857051963562) (lf 109960491499548)) (node (node (lf 103915728511117) (lf 1035926878798266420) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 972854492306014220) (lf 16040845519) (lf 16040845519)) (lf 8523817079) (lf 1080983766665396314))) (node (node (node (lf 1638537) (lf 1080981565829988376) (lf 1638537) (lf 1638537)) (node (lf 100617327796375) (lf 1103483072902791176) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441764553) (lf 6789167515727921758234) (lf 119311441764553) (lf 119311441764553)) (lf 3309861)) (node (node (lf 954862087049461892) (lf 125355869110316) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 15235326147) (lf 1103512765085892696) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 7969903268128231079992) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391845)) (node (node (lf 10773132750418740527108) (lf 14630764634) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14564335817) (lf 7969660049559096819724) (lf 14564335817) (lf 14564335817)) (lf 110621361578709332299202606) (lf 15435874315)) (node (node (lf 7449468971) (lf 9150485882748046737466) (lf 7449468971) (lf 7449468971)) (node (lf 16174948553) (lf 7453223277486374420500) (lf 16174948553) (lf 16174948553)) (lf 2039929) (lf 119852807454744)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810742494416699416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174686383) (lf 9150539935839179931724) (lf 16174686383) (lf 16174686383)) (node (lf 1531270608053633044) (lf 7674755343157132083220) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1040497)) (node (node (lf 253969) (lf 14227767324) (lf 253969) (lf 253969)) (node (lf 136351858475188) (lf 1103503964429336596) (lf 136351858475188) (lf 136351858475188)) (node (lf 990912328639266970) (lf 7453340379872779288612) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391797)) (node (node (lf 48932092846103) (lf 117659958689846) (lf 48932092846103) (lf 48932092846103)) (node (lf 125907840344261) (lf 7453160220494521352200) (lf 125907840344261) (lf 125907840344261)) (lf 1108016365720846502) (lf 3408249)) (node (node (lf 127005338427555) (lf 7896161321232462676012) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082829) (lf 7453178237092054122508) (lf 114912724082829) (lf 114912724082829)) (lf 132507124990160) (lf 1080962875944468532))) (node (node (node (lf 4630585349) (lf 918834384642424856) (lf 4630585349) (lf 4630585349)) (node (lf 31339638464533) (lf 8486529211176512684116) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 7453250300183650320406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195149)) (node (node (lf 5436219409) (lf 837769590141796380) (lf 5436219409) (lf 5436219409)) (node (lf 1548469) (lf 1103492970520854566) (lf 1548469) (lf 1548469)) (node (lf 14967038159) (lf 7969786166841337839658) (lf 14967038159) (lf 14967038159)) (lf 3350935)) (node (node (lf 15944730714125) (lf 125357748158536) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503843529) (lf 7674674271766769500168) (lf 15503843529) (lf 15503843529)) (lf 16040960171) (lf 116553869885451)) (node (node (lf 12550758563) (lf 918833288486420532) (lf 12550758563) (lf 12550758563)) (node (lf 6375989323) (lf 792710507210866700) (lf 6375989323) (lf 6375989323)) (lf 2023651) (lf 918844284475113544))) (node (node (node (lf 73735) (lf 981896874993221656) (lf 73735) (lf 73735)) (node (lf 31339772796967) (lf 1080983765792981082) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882133) (lf 909809595080851478) (lf 66526426882133) (lf 66526426882133)) (lf 3408153)) (node (node (lf 29139004497941) (lf 1117018059967332380) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564849) (lf 1103492972131467326) (lf 1564849) (lf 1564849)) (node (lf 15369789635) (lf 882802290967740464) (lf 15369789635) (lf 15369789635)) (lf 3490133)) (node (node (lf 11476967587) (lf 126458065109076) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 999873891047030792) (lf 48933166948361) (lf 48933166948361)) (lf 1941677) (lf 117653515763723)) (node (node (lf 8707709976289488486564) (lf 9150485880549023481910) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843418185) (lf 7010438369321756573716) (lf 62127843418185) (lf 62127843418185)) (lf 8523800663) (lf 1117019160754192486))) (node (node (node (lf 352267) (lf 1117012562409111576) (lf 352267) (lf 352267)) (node (lf 7010591510958326464662) (lf 1103500665089097736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043081) (lf 8191183115727181119514) (lf 136903762043081) (lf 136903762043081)) (lf 3260711)) (node (node (lf 47832447049751) (lf 11543756844) (lf 47832447049751) (lf 47832447049751)) (node (lf 14161633475) (lf 5534653800828964536328) (lf 14161633475) (lf 14161633475)) (node (lf 130307497435301) (lf 999900279326097464) (lf 130307497435301) (lf 130307497435301)) (lf 3539301)) (node (node (lf 125905692565667) (lf 15301853284) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502109321) (lf 5682272791614206427148) (lf 119310502109321) (lf 119310502109321)) (lf 16175194287) (lf 16644137080)) (node (node (lf 11879702699) (lf 1035930177333149754) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 8781388850795878055956) (lf 6107603027) (lf 6107603027)) (lf 13872496543862660726840) (lf 136347495137304)))) (node (node (node (node (lf 1597573) (lf 981879282806915096) (lf 1597573) (lf 1597573)) (node (lf 3959857203) (lf 9150611993433217990732) (lf 3959857203) (lf 3959857203)) (node (lf 121510330785989) (lf 7231817313704694988822) (lf 121510330785989) (lf 121510330785989)) (lf 3227907)) (node (node (lf 647199) (lf 15435874332) (lf 647199) (lf 647199)) (node (lf 1414164371814629418) (lf 1103492969715548186) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1810645) (lf 1071946878650482724) (lf 1810645) (lf 1810645)) (lf 3522869)) (node (node (lf 48932092846089) (lf 131953610063926) (lf 48932092846089) (lf 48932092846089)) (node (lf 125908377247941) (lf 693629116385280008) (lf 125908377247941) (lf 125908377247941)) (lf 66528037642343) (lf 3219847)) (node (node (lf 126455515504802) (lf 963864886713696300) (lf 126455515504802) (lf 126455515504802)) (node (lf 121510062301325) (lf 7231862344203410636812) (lf 121510062301325) (lf 121510062301325)) (lf 132506990543024) (lf 918834388870463542))) (node (node (node (lf 2483200005) (lf 1026920777309929496) (lf 2483200005) (lf 2483200005)) (node (lf 1387139475112755220) (lf 8855473099850629562452) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311441748119) (lf 7453313350578433622038) (lf 119311441748119) (lf 119311441748119)) (lf 3211535)) (node (node (lf 1812127763) (lf 100064014286876) (lf 1812127763) (lf 1812127763)) (node (lf 69823216705591) (lf 1103478677137915946) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967054545) (lf 7453340383171314171946) (lf 14967054545) (lf 14967054545)) (lf 3457353)) (node (node (lf 156132597465100) (lf 13422805064) (lf 156132597465100) (lf 156132597465100)) (node (lf 15503909059) (lf 855758702970912776) (lf 15503909059) (lf 15503909059)) (lf 16040878283) (lf 9329164312)) (node (node (lf 26941055131661) (lf 9150539922645040398388) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712335) (lf 828739304229896204) (lf 1712335) (lf 1712335)) (lf 1859763) (lf 1117004867103031372))) (node (node (node (lf 9739988966106397196292) (lf 1117004865827602456) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 65424767508519) (lf 1117018060370149476) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526426882073) (lf 8781623039076013375510) (lf 66526426882073) (lf 66526426882073)) (lf 3277083)) (node (node (lf 83417800140907063963435012) (lf 136347898544156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515697) (lf 134703328591940) (lf 1515697) (lf 1515697)) (node (lf 15504007331) (lf 909823888732012592) (lf 15504007331) (lf 15504007331)) (lf 3277145)) (node (node (lf 12013854883) (lf 119861129461846) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 6124985642184786214924) (lf 57729796874249) (lf 57729796874249)) (lf 15906676941) (lf 9329164316)) (node (node (lf 8707709976289488437388) (lf 9150539923744552026166) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858317001) (lf 6051225691885624573972) (lf 114912858317001) (lf 114912858317001)) (lf 7986667575) (lf 229400))) (node (node (node (lf 1400971) (lf 125352782102552) (lf 1400971) (lf 1400971)) (node (lf 9076653869361651826838) (lf 1103492968776024076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885001) (lf 882790196339834906) (lf 16711885001) (lf 16711885001)) (lf 3195179)) (node (node (lf 84023517546408279848181766) (lf 116560312827956) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 55530236715075) (lf 7231754255613330292744) (lf 55530236715075) (lf 55530236715075)) (node (lf 9003074083391570215076) (lf 7969903271426765963326) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342697)) (node (node (lf 125905692565637) (lf 136355548954736) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175256455500821782538) (lf 7231799293808627335180) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 16040911023) (lf 819749699509993516)) (node (node (lf 11745452199) (lf 7896161336625625464904) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 7969786154746709934100) (lf 14430150867) (lf 14430150867)) (lf 136905573990584) (lf 12214255640)))) (node (node (node (node (lf 1335443) (lf 1116987273641295896) (lf 1335443) (lf 1335443)) (node (lf 12148170915) (lf 1117004866230616140) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834406084) (lf 6272631657866327261206) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3547567)) (node (node (lf 1695883) (lf 810742494416699420) (lf 1695883) (lf 1695883)) (node (lf 855787295844221098) (lf 1103492970386636836) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909938767) (lf 7453340380972290916390) (lf 52232909938767) (lf 52232909938767)) (lf 3359035)) (node (node (lf 50031738724379) (lf 116560715481146) (lf 50031738724379) (lf 50031738724379)) (node (lf 7822338331541218279556) (lf 738665112659066888) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129454227529) (lf 1879244811)) (node (node (lf 1400875) (lf 1080958477025542188) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 7453232280287582666764) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 811091) (lf 981884783653765174))) (node (node (node (lf 11074084997) (lf 100064014286872) (lf 11074084997) (lf 11074084997)) (node (lf 103916265447573) (lf 1117009264277127252) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038163) (lf 8191210135125922136086) (lf 14967038163) (lf 14967038163)) (lf 3326223)) (node (node (lf 14161191059) (lf 112158642372636) (lf 14161191059) (lf 14161191059)) (node (lf 12819325111) (lf 1103483075587145776) (lf 12819325111) (lf 12819325111)) (node (lf 1810649) (lf 7969903260431649685546) (lf 1810649) (lf 1810649)) (lf 3178833)) (node (node (lf 4228112407) (lf 125358016593996) (lf 4228112407) (lf 4228112407)) (node (lf 126458200129730) (lf 882780300735184904) (lf 126458200129730) (lf 126458200129730)) (lf 130857723248842) (lf 98965375057948)) (node (node (lf 1351106279510409228) (lf 9150566944242804670516) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972619) (lf 882782499758440460) (lf 14966972619) (lf 14966972619)) (lf 2007269) (lf 1117009265149542484))) (node (node (node (lf 9740205143287027277830) (lf 1080980466318344216) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 105015777091751) (lf 1103458883646619656) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426767385) (lf 7453223280784909303834) (lf 66526426767385) (lf 66526426767385)) (lf 3490077)) (node (node (lf 117110136283269) (lf 109962706092076) (lf 117110136283269) (lf 117110136283269)) (node (lf 11880144581317376901187) (lf 134703731245130) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 57731139018789) (lf 7453367412465659838520) (lf 57731139018789) (lf 57731139018789)) (lf 3293535)) (node (node (lf 8338730055520019054755) (lf 136353804124246) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101532535098593320968) (lf 7010429357724455305228) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 69826572574823) (lf 12483387450)) (node (node (lf 4228259887) (lf 963870384271835190) (lf 4228259887) (lf 4228259887)) (node (lf 16174948559) (lf 6493992585651732906004) (lf 16174948559) (lf 16174948559)) (lf 16577781975) (lf 109955994845208))) (node (node (node (lf 80999653353768227677749252) (lf 1117024657037197336) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 66524279136309) (lf 1103472078591655956) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154224275530) (lf 7453250307880231714852) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375405)) (node (node (lf 14362534034) (lf 126455917625396) (lf 14362534034) (lf 14362534034)) (node (lf 55530505183301) (lf 6789068426640514777096) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012188368994) (lf 972881980096708670) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3342703)) (node (node (lf 1026915284114751620) (lf 9150395803058917769260) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698537163) (lf 675616916899020812) (lf 14698537163) (lf 14698537163)) (lf 62129856913457) (lf 1116987274916986924)) (node (node (lf 16040452263) (lf 963880279876485192) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 7969822183543728963604) (lf 14698602707) (lf 14698602707)) (lf 1941725) (lf 14227767320))))) (node (node (node (node (node (lf 155659) (lf 16107044888) (lf 155659) (lf 155659)) (node (lf 11216124826914795126800) (lf 9150666034429723279432) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 7969876226739257507860) (lf 48933972254741) (lf 48933972254741)) (lf 69826438225983)) (node (node (lf 918828891447050372) (lf 12214255644) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416639157) (lf 1103489670777962516) (lf 12416639157) (lf 12416639157)) (node (lf 999920078253867210) (lf 792723701350400036) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244337)) (node (node (lf 48929945346069) (lf 109963377180726) (lf 48929945346069) (lf 48929945346069)) (node (lf 125907840311491) (lf 5682272789415183171592) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577847527) (lf 972891875701358672) (lf 16577847527) (lf 16577847527)) (lf 3506547)) (node (node (lf 10847144907794593103878) (lf 9150485875051465343020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 6789095450437302304780) (lf 44535388921869) (lf 44535388921869)) (lf 7583965233) (lf 963869282075574283))) (node (node (node (lf 872488965) (lf 1116991671687872536) (lf 872488965) (lf 872488965)) (node (lf 12550824099) (lf 963886876946251860) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 7453232285785140805654) (lf 1761367) (lf 1761367)) (lf 3293449)) (node (node (lf 5435957261) (lf 1080962874132037660) (lf 5435957261) (lf 5435957261)) (node (lf 1548475) (lf 1103475378334548006) (lf 1548475) (lf 1548475)) (node (lf 105785658223678075989245982) (lf 8191264187117543702566) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244351)) (node (node (lf 102264984453258) (lf 116561655005256) (lf 102264984453258) (lf 102264984453258)) (node (lf 14430052547) (lf 792708308187611144) (lf 14430052547) (lf 14430052547)) (lf 13282196226605860044872) (lf 100064886702104)) (node (node (lf 12550774955) (lf 900818889976905780) (lf 12550774955) (lf 12550774955)) (node (lf 5436465227) (lf 7453277316283856453644) (lf 5436465227) (lf 5436465227)) (lf 2007267) (lf 954865384912748602))) (node (node (node (lf 11074183301) (lf 109959619084312) (lf 11074183301) (lf 11074183301)) (node (lf 9002857884217955877012) (lf 9150666042126304673878) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 7674755344256643710998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227927)) (node (node (lf 14161240211) (lf 116556688949276) (lf 14161240211) (lf 14161240211)) (node (lf 1564861) (lf 134701986414640) (lf 1564861) (lf 1564861)) (node (lf 6913024067) (lf 7453313364872084783152) (lf 6913024067) (lf 6913024067)) (lf 3391829)) (node (node (lf 2885984291) (lf 117661971955796) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 7969930263337716285448) (lf 57729796874309) (lf 57729796874309)) (lf 1974509) (lf 112159514787868)) (node (node (lf 130304007577741) (lf 9150666023434607001652) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 5682272796012252938260) (lf 1712209) (lf 1712209)) (lf 8121147495) (lf 1117012563684425818))) (node (node (node (lf 13422895236) (lf 1117010363385823256) (lf 13422895236) (lf 13422895236)) (node (lf 105015642742935) (lf 1103489669972656136) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043093) (lf 7453250302382673575962) (lf 136903762043093) (lf 136903762043093)) (lf 3162407)) (node (node (lf 116560313360516) (lf 126455380754476) (lf 116560313360516) (lf 116560313360516)) (node (lf 1663171) (lf 134705073422430) (lf 1663171) (lf 1663171)) (node (lf 1603338648727093284) (lf 909828286778523704) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3424613)) (node (node (lf 10773348923200854310916) (lf 126459138850916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027399305) (lf 8191020978444014092300) (lf 14027399305) (lf 14027399305)) (lf 13503584176538181550126) (lf 16107044875)) (node (node (lf 4228243495) (lf 8486421110491804434490) (lf 4228243495) (lf 4228243495)) (node (lf 1080978823360118984) (lf 7969732111551181389844) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8121032793) (lf 125351036682264)))) (node (node (node (node (lf 1138821) (lf 900814488306286616) (lf 1138821) (lf 1138821)) (node (lf 16174686381) (lf 954875279644983372) (lf 16174686381) (lf 16174686381)) (node (lf 1531272257522401300) (lf 8191327227616722354196) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 991345)) (node (node (lf 385041) (lf 14362001436) (lf 385041) (lf 385041)) (node (lf 1531963) (lf 134700107366420) (lf 1531963) (lf 1531963)) (node (lf 1810651) (lf 7453367401470543560740) (lf 1810651) (lf 1810651)) (lf 3424565)) (node (node (lf 31337759285257) (lf 119858981978166) (lf 31337759285257) (lf 31337759285257)) (node (lf 125908377215173) (lf 7969669054559328321544) (lf 125908377215173) (lf 125908377215173)) (lf 62129454243941) (lf 3449251)) (node (node (lf 127005875298467) (lf 9150539918246993887276) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849541) (lf 8191048000041778364428) (lf 121509793849541) (lf 121509793849541)) (lf 132507124990128) (lf 1116991672963498036))) (node (node (node (lf 1409392645) (lf 954863182198259736) (lf 1409392645) (lf 1409392645)) (node (lf 1387139475112869924) (lf 8855464092651374805076) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12618104419557713788950) (lf 7453277321781414592534) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3244301)) (node (node (lf 1204243) (lf 954863182198259740) (lf 1204243) (lf 1204243)) (node (lf 1548461) (lf 1103496269055787046) (lf 1548461) (lf 1548461)) (node (lf 122610245099727) (lf 792726999885283370) (lf 122610245099727) (lf 122610245099727)) (lf 3547567)) (node (node (lf 156132597514260) (lf 126457259802696) (lf 156132597514260) (lf 156132597514260)) (node (lf 15503909065) (lf 7969822176946659196936) (lf 15503909065) (lf 15503909065)) (lf 15906660555) (lf 116557561364504)) (node (node (lf 6862972516324592599178) (lf 7896161325630509187124) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 7231952416195958210572) (lf 7449731147) (lf 7449731147)) (lf 2023635) (lf 1117002668079775816))) (node (node (node (lf 188423) (lf 1026932871938015256) (lf 188423) (lf 188423)) (node (lf 34638441930791) (lf 1035953267077333092) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106603545) (lf 7969930271034297679894) (lf 48934106603545) (lf 48934106603545)) (lf 3522841)) (node (node (lf 46731190542357) (lf 126452293746716) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685090993) (lf 134702925938750) (lf 12685090993) (lf 12685090993)) (node (lf 15369789603) (lf 7674755358550294872112) (lf 15369789603) (lf 15369789603)) (lf 3539285)) (node (node (lf 12013838499) (lf 131955623329876) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 5534689831825006821388) (lf 57729259970569) (lf 57729259970569)) (lf 16175177957) (lf 117657073008668)) (node (node (lf 8707655931444491223180) (lf 9150503894947532996662) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396576851988690042896) (lf 7231799298206673846292) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8523800631) (lf 1117024658312331376))) (node (node (node (lf 614411) (lf 1035953265466703896) (lf 614411) (lf 614411)) (node (lf 9076653869361651925158) (lf 134699302060040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368585) (lf 828747000811290650) (lf 14564368585) (lf 14564368585)) (lf 3309863)) (node (node (lf 84022336846697872777953286) (lf 100067638165556) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235375299) (lf 6051162634893771505672) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260036) (lf 7453367415764194721854) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3457383)) (node (node (lf 125906229436579) (lf 131956831289446) (lf 125906229436579) (lf 125906229436579)) (node (lf 972891882211803272) (lf 6051207673089068548108) (lf 972891882211803272) (lf 972891882211803272)) (lf 132507192058063) (lf 1032203)) (node (node (lf 11879702695) (lf 1080966173606936634) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 7453232284685629177876) (lf 5704933443) (lf 5704933443)) (lf 136905708437720) (lf 8455946264)))) (node (node (node (node (lf 1204363) (lf 1026915279751708696) (lf 1204363) (lf 1204363)) (node (lf 3959873587) (lf 1035940072937799756) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 7453178242589612261398) (lf 117112149942421) (lf 117112149942421)) (lf 3293443)) (node (node (lf 647215) (lf 16107044892) (lf 647215) (lf 647215)) (node (lf 1414164371814629402) (lf 1103478676735262756) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1810637) (lf 7453250308979743342630) (lf 1810637) (lf 1810637)) (lf 3359031)) (node (node (lf 10330573028832560988180) (lf 136351656640566) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 125907840311429) (lf 6272631650169745866760) (lf 125907840311429) (lf 125907840311429)) (lf 62129454243913) (lf 3416479)) (node (node (lf 126456052375714) (lf 9150611975841031946284) (lf 126456052375714) (lf 126456052375714)) (node (lf 130306155323533) (lf 7453223273088327909388) (lf 130306155323533) (lf 130306155323533)) (lf 974947) (lf 954863182198259723))) (node (node (node (lf 4630814725) (lf 1035927976698888216) (lf 4630814725) (lf 4630814725)) (node (lf 101716973740197) (lf 9150621005030519259220) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967054551) (lf 7969822184643240591382) (lf 14967054551) (lf 14967054551)) (lf 3244303)) (node (node (lf 10134659219) (lf 102263037575196) (lf 10134659219) (lf 10134659219)) (node (lf 11732412989545260630046) (lf 1103492970789290026) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1827033) (lf 7453367404769078444074) (lf 1827033) (lf 1827033)) (lf 3490121)) (node (node (lf 2080595991) (lf 116561923440716) (lf 2080595991) (lf 2080595991)) (node (lf 15503909071) (lf 7453367386077380771848) (lf 15503909071) (lf 15503909071)) (lf 16040878251) (lf 1138716)) (node (node (lf 24741897609229) (lf 954862085505450036) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 7231979437793722482700) (lf 14966989007) (lf 14966989007)) (lf 1728691) (lf 112159515197516))) (node (node (node (lf 79791760533807327459983364) (lf 112158642372632) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638307581975) (lf 1080990362862747750) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 6272631660065350516762) (lf 66526426865737) (lf 66526426865737)) (lf 3293467)) (node (node (lf 83418980732527781374738436) (lf 98967589650476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 104466222612656) (lf 1103512763743715396) (lf 104466222612656) (lf 104466222612656)) (node (lf 1859779) (lf 8781560002974881234992) (lf 1859779) (lf 1859779)) (lf 3359067)) (node (node (lf 15235080355) (lf 125358687682646) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 6272559594774731063308) (lf 57730333745161) (lf 57730333745161)) (lf 15906676909) (lf 11543863340)) (node (node (lf 1433647) (lf 954863185017077814) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 6125012668180596998164) (lf 14027448525) (lf 14027448525)) (lf 16712130791) (lf 94560953008152))) (node (node (node (lf 1663115) (lf 1080990361923141656) (lf 1663115) (lf 1663115)) (node (lf 9076653868811560468630) (lf 1103500665357533196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117012018962530504) (lf 7674755346455666966554) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3244331)) (node (node (lf 84023517546408279781031942) (lf 117659824472116) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 46734412128323) (lf 7453115184498247565320) (lf 46734412128323) (lf 46734412128323)) (node (lf 1099008066820014244) (lf 8191264200311683235902) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3260783)) (node (node (lf 125906229436549) (lf 16107159664) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175256455500754599946) (lf 7453160222693544607756) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1080995317645164718) (lf 954857688331354156)) (node (node (lf 12819226795) (lf 9150539933640156676168) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 7231952420594004721684) (lf 14698586323) (lf 14698586323)) (lf 2007277) (lf 12482723864)))) (node (node (node (node (lf 1597587) (lf 94566456066072) (lf 1597587) (lf 1597587)) (node (lf 12148170899) (lf 8043744303011894837332) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 6493992586751244533782) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178761)) (node (node (lf 1695919) (lf 819749693805658140) (lf 1695919) (lf 1695919)) (node (lf 855787295844221082) (lf 1103496268921569316) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364451415) (lf 7453367402570055188518) (lf 69825364451415) (lf 69825364451415)) (lf 3440955)) (node (node (lf 32437673615379) (lf 131953878499386) (lf 32437673615379) (lf 32437673615379)) (node (lf 8412634141899923931268) (lf 7453232278088559411208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66527500738633) (lf 9328361496)) (node (node (lf 10994466657705893576714) (lf 1116987274044571692) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898132620) (lf 6789167508031340363788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 811059) (lf 1026920779927552054))) (node (node (node (lf 13221568645) (lf 918844280247222296) (lf 13221568645) (lf 13221568645)) (node (lf 101716973625493) (lf 8412697199984778100822) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134423) (lf 7453367393773962166294) (lf 14430134423) (lf 14430134423)) (lf 3178773)) (node (node (lf 10403111059) (lf 963886874261880860) (lf 10403111059) (lf 10403111059)) (node (lf 12819325103) (lf 1103489672657010736) (lf 12819325103) (lf 12819325103)) (node (lf 1810641) (lf 8191264189316566958122) (lf 1810641) (lf 1810641)) (lf 3211601)) (node (node (lf 6375596055) (lf 126457528238156) (lf 6375596055) (lf 6375596055)) (node (lf 126458200178888) (lf 7674755336560062316552) (lf 126458200178888) (lf 126458200178888)) (lf 130857723248810) (lf 100059182235659)) (node (node (lf 97318390292645) (lf 981883683269722164) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 7674755338759085572108) (lf 16040714443) (lf 16040714443)) (lf 2007253) (lf 116557561708628))) (node (node (node (lf 1122436) (lf 1117009263874179096) (lf 1122436) (lf 1122436)) (node (lf 105015777091735) (lf 1103463281693196296) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900403601495359512) (lf 738675008263716890) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3522845)) (node (node (lf 98966046916740) (lf 116559775957036) (lf 98966046916740) (lf 98966046916740)) (node (lf 1614019) (lf 134704133898320) (lf 1614019) (lf 1614019)) (node (lf 1603338648727339076) (lf 7674728341350577111096) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3318163)) (node (node (lf 1351717) (lf 14362329174) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 7231790286609372577804) (lf 14027399365) (lf 14027399365)) (lf 69826438291503) (lf 13691347020)) (node (node (lf 7449485359) (lf 9150611981338590085174) (lf 7449485359) (lf 7449485359)) (node (lf 14027432137) (lf 6789140490831622602772) (lf 14027432137) (lf 14027432137)) (lf 16577781943) (lf 112155286536216))) (node (node (node (lf 81000833945388945089052676) (lf 131949851967512) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 66524279136281) (lf 1103473178103300116) (lf 66524279136281) (lf 66524279136281)) (node (lf 1558297154224275482) (lf 7969759141945038684196) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391789)) (node (node (lf 117659959222418) (lf 131953475846196) (lf 117659959222418) (lf 117659959222418)) (node (lf 55531042054213) (lf 7010429355525432049672) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238713586335782) (lf 7969930296323065118788) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3482023)) (node (node (lf 1026919682161262724) (lf 810742499382820908) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14698504387) (lf 6051225687487578062860) (lf 14698504387) (lf 14698504387)) (lf 62129856716849) (lf 94567329153068)) (node (node (lf 16040583343) (lf 9150566955237920948296) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 828743702276407316) (lf 14430134467) (lf 14430134467)) (lf 1941693) (lf 14362001432))))))
set_option maxRecDepth 524288 in
private def p23670 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1440ed806b029202a409b80b5004e06d40cf8dd70cee19d433d84f90e161c5436f86150c4618d43428631001a016404c820701020bcc1e58cef1a3a33ca6e9ce691ba637b66308c69171a319c02881e700d206d46f64dd39cd201ac09c8e67027201ac0f38dd3195630bc1488149016a0494706cdfb0345374e0f381391c1a02a43538dd31b42042c65e84b71cd539b61048517198139ae65e890f097a122a706c13900d62c8c58682911c2602d470681249ba7079c028806b185a2ddc1488d91036a374c0d04e699cd2318412b8c169cd301ac09c8e651ccf326464b8c27173a077414880b5036a04940d08dfb9bf61952732c13900d601440f38257185e2c346168b7701520a440a48027036a068c33b86750cf61c2c38a86df0c4618d4342863100b20264103808106860e942bc83cb07060f9c62346ab8dbe1aaa731c1e702721a9c6168b23015204246d046a783ce014409c8e130d4e3642730c60105ad397e64e8cc9166630ec66d81db0152042472ec1371cb7094c6d04e5983ce04e41488d9105761a9e335870b0d4d395e72a8c2704a2326a72ac257049e30d235dc6ad0d75194638986509ca7007c1914e51829605f26d3cda70345393e01e80629b1b02642bf8d8c9c9b01d4725c1f91c7d392605683a9013118e631c80989c8f01c46d143b7876e0282722c36300c5390e03880849bc7378c07d4067807e019a720c3e50b2938fe1e180a09c7b01cc0504e3b83fe379a70fc1f71c3d1a2634480989c7307846c846b98e2a1ae271bc43b01f938d60f68e1e9c67013404c86330e26187c02c80050305129e30384a69b6b02646da80f09c6307bc0504e2f87c61652714c13900d638a2716c1b1040938ae12b8da09c5302d412b8dda9c4f136c0be4e25804e0202711c57f041138866ee86768c6f18dc04c4e1f80ea028231bc6371bba01626f9c04d0056051c6f981a28c7b18f404c4e1d8c0e0aea70dc633013136366c682088307060c0c34d439a86082270cc33b0686016270bc0471a653856026802b00a9384e14882b69c230b7c19c4dc5809a00b41a780569b4301346e286df0cde061400580051b41371602686270c963712344c68903111aa637c86a89c1f05340e84e0d8d561b7c32b4e0b80860704704c14d02f1381e31a80989c0b07cc2c64e038c16294a700c047029605e26ffcddd0c5d37f605a80ee9bf71be433c4df9833e01f46fbc67b0dbe18c26fac0710386368a6f9c67b001a1b7c30b4df183de064a30dc61b0d99360e0f78d829bdf18ec04c46c78e2e1b1a6a0c215046119ce3398d41040937b60a48dd59baa3642142c60b050937ae10a822e9bd3085c15a82969bcf0ee40504de5847e05e26f1c01100bd35b610a8d6c9b4f02646d386749bc31c4c3394ddf8e1619aa6eec70b0c4537660288dd89bb7013c04c8db501ed35b61178d6d052d1a7638d869c9b8319d46e082069bb300a402a4d978e2a18b2371c5a31b2e1b8a6ebc06d00a205246e38dd5833e374e3348dd18e2a19d2344c6890cd5373e0288dc69b9b01c401c80829b9718dc04c4dc98cce371e0a481869b8b015400180ee9b8701f4102862d1b831c543424dbf8076017a6dec3691b7700ec0314db980ee0ecc0504db78e16191a6dac6470d131c2c31b46198c321a226c4c0711b11191638986449b1702646c5861e9b67350c1024db1876a02826d7c3a5014136766ce86669b5b04dc0774dab83f609ca6d4c7130ccd194e04c86531b4f1c5431a4da5816e03ea6d1c0430105192632486f90cd9368607780551b3f19146cec7130c3d366e38a86409b3300f402f4d978e361c026cac6190cdd364e01c805e830719bc04c86190c7505ee0bd8013030536460a481849b1f081404c8d8d8d06362e38986329b1301040414d8791d6182c4764d8583f6360e0a581929b0307ec6bfc14b0329267e00a802102f10dae01f836a9337267c306899a825701cc0954d7d878212c234cc5bf0616126420e461d8c3a1a626b6cd6d0d3935ee2df84670be5055e0aa81570b7135e62dd84730bdd186e30d87109aef0474097468d8e2e1a326bac5c11ae910ae2e8842a9aeb08641224d738bb616ec14485f29ae3053c0114d6f808605f234bc71b0d2d35b638d868a9ad70fb42054d6981d60962381c7030b45359e32d86c98e1e1b222f8c5bb0be135961f1858c88ff11fc14b86d90dc21a826b1c5bb0bdd35862158d5f8d8a1b4638d86d09abb07fc0504d5b8462356632d868f8e1e1a3a6abc20d01413556075842c9aa707dc0d74d518b7a13bc2fe841c9a9f112c6a6c3eb0811352e008801f06393526221843d0191351e11d80bb01bd348e1738d229a8b037c00e817e9a87199c6a0c7130d051a8e38986a29a7f0abc3014d3d8676177419c4d3b8df2192269cc2a90436090a69bc09d0045053e0a781510b7134d61dd83389a6708fc06f4d318bde175c2ec83409a5f16342ca81f31a5b0f14050436d892e0e7a030c36d00c134ae11f80e69a5302dc0704d27892e0e8a2fac4750be934962dd85f49a4701dc1dd83809a4312fc3014d1f888e177468ec3b506be346e16f833a9a330ed41b3833a86d70dac0304d17876a0d9c19c4d1582ee05bc0114d1382a606ba372c7170dc9344624b86029a1f0f6405047198e361c62686c0c70251342e1fc83fb004534260a981f50335) (ReplayFast.packedGroup 6 0xb72377c6ff0ddd1ad637f86b48dd31bfc37446178e36185a356c6ad0df91bd635686f48d871ab436146df8dbe1bea379c6df0de5199636f86648db71be436d46d58df21b5234dc6f90d35184e38a86128cc31c5433045a38e12168a358c7070b4519ee38285a28c2f1c042d142dd8d620b72006c6170019185630a800c8c27184c00646118c22003233ac2910272078c15b466b80a238e2333c0b5009e36b232cc5d71af1195e2ec8d7a8c8301d46a94633808e351a1c0c0770701021e038808689e316f427842478b82091a0d7c075035d18b603a8d12883f16fc20f408980e20222277c5bd09dd13de2de84f689e716f427944f58b7a13d2212c5bf084910862df8420883b16fc20e44238b7e108a122c5c1048909262e082488487170412145f38b7617ca311c0731a1904a60398128824f01cc09345ef8bae358a11ec5c11a7104861738d3480c300fc0304099847a026464e8cb5029231c40358cc903b636946008121177202940da802f025a37e2090cacd194d026611e85ef189a02646348c9919562e9c035813903ce0a440a481a30cf61b7c32b86588133048463380991741117e15c860d0411026664b8b231b4a2fc407d8101003a004400f8099028a31f422f812d192e2c8c054806b005202cc6ec86210e2a18b4320807d01aa0f2e0d883ca8133026422fc111087632f204cc0a900a204e403581dd1bb2187c31186250e261c2c37c86330cce1a1c36a809908be0822090c1dd00da04846308b13171a05240548635836a18ea090cda503ba04e4148812101f6077403682910292068c33a87150c6a19dc385866b0c46014409c801f015e127469980a90132371c1d284f91b2200a470c4d9189f20e945b080271c3134ce581812d15ed04860368b9d17de06d4059812d034237ec0904cf989ae008a677c54b0c05329e07d801101051a0637f868088bf0e942138051030e13e421d833b0c1e32f41a1845e989b19cc11e4c4b81523762339c0fb002219ca042c3971a41020e0388085010619bc2ac86d7855e0732339c071010a020c2ac8497055e180c2d385428cdf01c404280830ab20724688465981f601ac05780b7024204b45f945ef9bc608f2236c46d0bb217ba31dc673033d1276036813905223834090423d847a127464e8cc918e232d46c98bb90c7619566cc8c8c8c77076c0358149036a067c33a87150d0a19dc3858663014a00c46eb820702ce143c67c449d893a31a464c8cab185e01ac09c829103ce052412b8e12893b07746c9849d0caa319c6168ba100d604e405a825707930f24318cd9918f90f260528051028a06e401881850cde199c36f87130c76185c318864b0d060264006808101ee081c16c83c9084e345c65d465583ba01b40a48655182e2ddc14881a30cea1c5434281b5014a081232ac257029201b402881dd0caa2e340da8dd48cab095c09e814900da07741488e12893b077464b8c61184e2e740368139052202d40da81a10cf61b7c32b8121025a36fc5f742bb8272014412b8dfc847b0aec11e8c9d199231c465a8b331876127472f464780a2191c1a0861f09f21c4c6e4464780aa017401683431c2233ba24ec137029201ac0ed8051093a042c0818cf51802362425b81b119ee067c33a87150c6a39242608cf2893b04dc054814900d6076c02882f31bae067c27c86770cea1c2c38a86230c6a376470a805500ba02646008c8d004a0d0c1d28d3308fb007c19d42f380e206c40d98da3191908f615d823d1932325c58f8c61184e01b41488139016a195409281210152013403681dd00f2312433b870b0c46191c24e8ca705e603c41f8847d096e12e436b8ca519461c6c1a9865900ae00a409a449d8cea1c5431a86770e16191c24e4c4980da312232ac29100da077432a86f90cf231260d181a1028e06c47238c7a8d4b01c404143cb845605e2179c10b096e329211ec2bb00a2079c11e8257182e30bc5868c2d00d604e41488149034619dc33a870b0e2a188c33586350d0a061c27c82f3189602a40f382050362362425b8bd1189204446ec42f3815239246238d1d187e00b402c834f189908f60f38051047a2c4c6348c67182e02a40368149027a36446d0866b02061c2c5ec86771b1206c40cf423d83ce01ac09c8e290272079c0388cab185a2c8c55b80a91cc63684658810b020632f45f880411b1202142ac84bd0982180c1cc823d0832039a15dc2f31ba60aec1e58c99192e2c7c6308c27173a07740368291009a02a409c80b5004e06d40d086770cea1c2c38a86230c8e18d424e8ca7096e12e46528ca302160d4c02b449d815201340ee80991c92127465180f10216130465243cb84ae399460b42bb85e637b41798dd300d604e41e58c99192e2c7c6138b9d03ba0a4402680b5036a068433b86750e161c5432386a51bfa03dc15d810b093e329425b8ca6879704e4035805103ce0f2c5928cab185e2e9c1488149016a028c01381a30cee19d438587150c2a191c3358635001a03dc0c5809905b2109c27c83a506810f2e0f3813900d60f2c714c2910292384e0d186750e2a1a9470943cb83ce04e46168b23174202a46d0810b197a12dc0138cbf015204e40f38da1021632f4028806b098232ec72483a90c6638a43448713084e13e430f805906860d2419e82df196d0bce64e8cc918e232d45998c3b1772)) (q (ReplayFast.packedGroup 6 0xb7c1a041a18d0e0684337800d039e052431a826305962ec408a810917822ddc134c0b71c6d098e0a4863514ea02a45348b97008e0b2c6c58da5016e09a4131824b01fa19ac6ca862700aa0174016834317760b945e18bc1086a10642dc84eb06412f0e1ab8bc2839f003434381a10cde052431a8b61039e092c3358d950c4e312c653810304be2dda0e7c66f0292068400686350d0e073c1658ca68c6b02a40ec806d0c69329e5b0810f1761073e006866f059602a40a4806d058e18ec0e781b1036a362c07d801d0022329a564c42709f20d02544c4990c051c2e07d801d02f11a1e0d080a90cde0524036800d0d0e0b2c6a380a91512043c564870b1a1a3222544c0a915121c2c6868be49a63377402c4a9d8786346a343ca9d00861a1c0d886a49a5703ec00e8ca7818209140bc468781521a1a54ec2cb14d205240ec8a9d19121c4c6d68be51896187c6d481850496329a534c0a903b206cc38d41a18cde00345348d2b015a029457b8bbf059634c45d88b97034236fc5b04d2b829201b46a98da315ed2c6e695867694d300346c98b1b008629a40414b1b94d22c6c3898b0296372c6c0d082cb165537061da83409b5b344c61081a117a1368e0da863a9b2319b434d82829aa736646a94d8b9762344c5bb4d7b83fe38fa6a9c149039f01b4385863b036a2e5a0e5c1cf0bfe072a6a3cd89036218ea6a2c3e10b2934e60ec8dc1033d34d60bc81510a8534c61b38e4e8393010c0e486a49a27094c664c66b0c92199a343c1d900da081431d8687000a377402a4cc185be0c8238dc1470056067c71080548e1f00c40a3807d1bee067a385c06d03661c2a337c00d0cde2e7405281b50e1e31ec38d8bef025a00bc03e862f1bba366458f8055021e040c0888c9b184e329412f843b02011c6e5ce82cb193636fc38d8b1e989b189c30c82048e371c3c63d8047004e02940da81d9040a1a1c6ee8055022a04246528c27016e34a423180fc8e2f388402c470f814a06d4036870b828e18ea172c2e505c616e237cc0551b3e199a337c70919361be463d8043155a19ba37ccaad03421be2384c2cb00191be63898bee8c671a5c34541a183b206cc01a8099828e08b40cf81650cc619da006c099049606840068cc888bf1c2c0d143c9825a09d2179c1db014a00c40dc8708801b02640d0870f18ce0bcc5d0800d014a32d409c806b03b6014412580b51646009c1e48cb108be36543138def00aa045438d8cbc88bf32d45d0800d16460f246588027014a076c12581850312050c0a28c7d093a1c240d8845f17e202dc02380fd0bc209bc11d817888bf029409c806b03b60144087845f1b16312a24ec12d17e202dc319849d01f90f2601380a5027201ac0ed8051079236543138def00b21c6c65e835719810f260ed824b030a06240a1814518fa0f2401380a503b6092c38481b10df21bec5f846f9804e029409c806b03b6014422f8dcb1bde377430c8e6d00b1117e01380a503b604e437c861f0c4e1a8c30c845e8df3016402a8717022232f21e4c12d1a622fc205ac631014a076c0a281b91b660612006ccb504da30b4125806b027202d41e48b23014a076c6d0810b197a313412580a503b604e403580b507922c8c6d0810317e2009c006814518fa042c65e84f91c2e1be400f846f08c60cf2006c051030a19b46ca8d3b0c4e37bc07b83a5084e0164006834305b20ce21e4c1db07911c3e0d081db05e6026412581491a262e340da870f033d34c605b8e169a57377c3354d138292076c38781a3033e0a440da8bb885e7068404c824b05e633266648c690d4e32aa38ac1a30e1f19dc6ef818485e7364c0d0809905e6319c59181db01521c5465a813900d62adc125871317e202cc387814518fa3436021866e989b1a2438dc4b7098232fc1d48cba8e2f0e9427c834308760cfa042c08507cd1c3e55b871317e200a405481db00a206143348d950c4e37bc1d28717022201643098cbd06860b64387471781522adc02a802501051c5665a8139156e092c6168da102062fc4389c04101050bce0d082f3013112762f0826e85e705240ed824b093a19ac3348dd105e6067a387c43b06711276125814903b619ac3348dd10346067c14881b10366391c62e427581661272136c26d0b6209d20d0c0990496318464e8c9719320a440f1870f173a06d40d086790d5219d2387cc9d192e02641258c6102720a440f18c490e1719e435482b68c77076431d470980d2370a0c1c05103051a2602886888e0f01b46f9449d83c61272382c0511cb1129e1d884a68e0716ec6984701808e351237fc0691c491bf60f08dd68df7011c6f246f9808e34aa2fac5bb0be90166026805880ab013402a405b809a016a02bc04d00ad0176026805c830b01440c2408180d202020cfc06d033d048e0358122824b01ac092407d80d201f21b9c06f06e5062e028818a830f01440c3418980a2062207bc04f01ed03c602780f081e7013c07940f5809e03d2077c04f01dd0dd6037837480ff01a403f41a380da068a1bbc06f06ed068603681a088db16ec23646f18e1e1c0a373c70f0dcd19fe38b867e8c2b1c2c30a46e18e161bc2331c70b0cc5190e38586428d5f1c4c70d46118e26184234ac6af0d29197e357865e8c9f1abc32746d98dc21b62366c6e10d991ade37086b68cbb1b8432e42dd8dfe) (q (ReplayFast.packedGroup 6 0x524036805102460fcc0d1829105262ee401380550c3e18846d48d971b3619ac6e7824b0ba603646d28c0081b3194406c43f383c201b402886771ba237746ef8e0700aa01746e783a5005a009c1a184f91a362eea091c00d0072162c091863503c21bf41f946478a96150a1f9c07103c2052403680511b123004059802900aa187c3578611074a0b6405081f30c8e33ec22183b119ed048e0f0814900da014414881a30cee37446fa8ddd1bbe381c70a805500ba373c1d2802d068613e468d8c8e81b302cc0968611024601fc06b84c707e60362353c1490d4e093c1258bb11b4a1c1e1e48bf88c6b18d43838c3b0d4e0b5472a470783c239746d0825705aa336a37ec1b103861c6c646458b801a0b342c5466f899613ba32acc211a2632222c5c039001a162c6388b1303c205246c98b8d1b320b5462e8c6b036e067c1278b1a8b1700e4006858b03c2052433a865516660a441e4866f034519560f0870f0caa05241e48d991b7e2f9233ac07903c205240968255166634cc331c2910346198c33c425584aa36fc600425583c205241488139034619e435482d504aa0adc1278bf88cdf19e458186638d5209522c5c58b007207840a4806d00a2198c5998af7052204e403881a31ba236bc7034663807207840a4806d00a200346c98bb9052204e40d18dd11c0e0e94050872905a60a820e4cc3b0392336a31ac139026e30ea2c5c58b007118be6db82ba8b1700340f0814904160b542c58bb91762117e1488139049e117a2c5cdcd07972ccc59582f7849e1a9a01cc00d059a00e217ac58b0c0505a626284e4807300346308c97193a00e414882d305421f6a01ccc61192e00e458f8169173a028c013800d00aa04b45f78c9d0c3e1a8c12ac2d50cea092c6d28e5682d300346308c97007205a4126c2cd193905a658f8df518f600ac55681e30522312433b8ddd00aa016c0558ca305aa326c0b48bef01ab36240208bc3038a03520b4cc490cee198c0158147016608b404c870702d206c417a86a5008a327a0d0c1f1076d03560e38602810b038407380bb0485020e23283f50d3100be01783ca807b15ac050403998c236fc6c98bef173a04b43ea400d8e12020c6348cc7001a00e459281150212043c6688c2f04d22fca01cccc71932021465581e1007200f2042ccab198e00e45d38c9903c2035201cc03900c62b043898bf302260da4668400d810631a464c8709198e00340d08b251956344c617824d04aa024405580a3199e2e9c0388e3b19ae32ac0f08ac1076a0bdc27c8dcf0ce21ab42b08579058e021217bc3b506760bac2a24255829201ac0f0805104aa2e9c01380550c3e18846d48de11b2e366c335819f049606dc6d28c8317e602cc096861101ae01fc16c840507060bdc665843580960c7212ac14903c2014412a84f9086a18bc669443580e201ac09d8435074a0ec431a44359c0e1abc6e8861f033e01540d880291b122fca12ac1e10dfa373c0d88d951b12189c5f9802900a9093612680ab0146333c5d38071068607841af8cd5199610d40168dcf1b3a016a126c3431a2630bc0a4806b03c2014402e861f0c4236a46cb8d9b0cd6373c1258255049a36945f980b300521844263866f174e04b406b807f0cf70fbc06cc2f701b119be038843519a9199e07e801f067106860418cab193207843848cc70342364c01ecba7014e333c1b58ccb00660d9c6dd806317e600f464183cb836e02620d0c0831956326463481e11b262e9c06ac05f007600f45f98c83025a1c3a05ac035045a0352041c7090cde06846588083016a2c8c179c1150212043c65e8c2d04d22fc205acd93174232c463383cb185a02d41258da517e204b41798630879704340828cbd1b7a2fc217ccd931741072612986668107068404180a501522e846c98b228107003433787090342319c0e48083174219ec09d8cbf19622c8c0ed8e5d185a0be4008870a85f332c4591802700aa18846cd8d970c3e36a40ed8e5d185a0be40c281430016051463e83cb17e202dc385c44301f90f2e5918027025a03541e5807c8cf732c4591802700aa187c0ed8e5d185a01ac02886af0e16004433d80fc8e1701440ed806b19622c8c01380550c3e1abc1d28da91cba30b417c818909f219ec07e801f068119ee1d28443197e0ec466181ff0c871c8405042f99646009c02a86270c3218846cd8cb1049603ec6d280af17e204b406a822d05f231f2041c1a10cde319c38481c901050b760ed84fb0afa158206cc2dd0cf5020e6588b2301b22adc041463b83fe34b2317c3c108860cfa309c4cb0a850be6115824b1c5a1c2a06cc06b00a200940208043008a01545f88c7d196e18840598145045a366c330861301b20be40b441c98e1206846588c671b262e8402f8025007600f45f88c7d016604b40dc822d00fa0354321862e834319bc0a481a1036a0294036863a83431c240d08b8d18d6072454a871317b2043c0898b1318f200e41b48062839306845c68a950e2606845c6866f0e1231ac6c98b1314d231740e480430292076c5ec8c4b0c3e36a46f0866b033e092c12981b11a56305a6a9c3c10671351e6c8866a8e1f06dc3874d0d842a0a52337cc610cde325a653c3b506712f0e1ca8e42972f0b7c18e4a75829e05f2343c5bb0c0518d605081ff19ad10d627d8d7b19ad098e00e8180839f) (ReplayFast.packedGroup 6 0xd3c02c412d89a214f206cc4af07fa121a06bc4850c45035609e825701dd02ce1fe848f0952121a053c0b9024d022e16f84431aa500ce05380330716020201cc3510bd6149a01ac5490c2500be0d981471a7100360068035005e00e464b407f8422027c1f3403980722c8c16a82f3196100e606b8cbb0072029c17c403998ce32ec03580511b26017c5d082cd001e009401f84c7196a32dc0f38139071601fc31586af074a0eac0598cc2805f00d40068039011600bc05580a301aa0b5406c8b8d18d6070c0878bd881b30b5409681c31762045406c41c39b1201040e381c5038602142df8d20825b0b5416684c103c204b415c82f70222339206cc4c1178103565df822d01b20352116cad9045a311c081810b181a34146c481c7038a12f4301422d98ee0784165828519e500be017822d1b7e2c4a116c00d007200bc308822c805f184401c81e1049a2c4c5ec8c6b1b3200ba126c00d059a00e430881e10796366412a80390c22364c1e5422d859a36fc1e541c980560162091c4d919f1046e28085070b7102ce0f980a08117022c01a800d0166046c5ec82d518d604540848c7904d2305a08dc10f024502ce006808b007200d408d80b2825b336c08a8cf4823707840a482cd05aa198c66d8115021233d41348c3a81b30b4c16a8d890082071c0e18e43010a12642df845e81670b3405940d5981a043c67140b385aa078405980d905aa02cc0a481e10522068c33c86a902720adc12586731ca902ce66d810f1801022e01c81e1029200d4006808b0166035458982d5059a0f2a06ac0d517b20b546358113098231e2045c00d007207840a4808b016736fc58982cd0cc62cca045c00d00720524028803501660b5408d8b1316062cac0898b41096e2d0c166813b0752022c599411b801a00e416a81e11b32046c5ec8c6b005f31740178d931719046e006803901ab0b546cc8d93059a078412a40b382922cfc63b8c0d1b260b345df83c919e5023e17582e90b7100e60068039163e00d40478bef0c22326c08a8109194a09a4613408f821e0b5464d408b80da078c1488da6807336fc01c407d892e0e6201cc00d1b3231ec5f78c61028e364c5ce83c9049900d6006803900fa023c01a8ab701162c8c05580a319762e8406a80b31bea31f2059c071016607c46d840b59b3a061a059c14517e232d416a8cb1045a093c6c88184811700d403e8d931742029c65d808b06ce36ea045c00d059a00d46338d9317422fc403e808f0072003465a812d05aa32c41278d9918fa051405a81851b5218fa01ac07d0072003401a80ab0146022c54a8c77171a02cc06a8bd881670b3463882d518d6093c6a3822d0235022e03e80350146023c01c800d011602cc13a81c885771b6c252427582920a440d186771b6e377c15d8b771b4a092c33540b3816607261668bb881670b5406c408b801a0b34045807d0072023c00681491b1206c40cf86771b6e377c335824b1b4a0b5472b81c881170034166808a81330b9418e408b80fa00d4055808b011e00e4006827505aa0ae4059802907de336c1cb8043191a02640d88394872f023c6fa86a5191a06c404c4395959a02241ca839708bf0b4c30143ef8292014414881a30cee37746ef861500b6373c16c834309f20a0a15cc1491802117c5fc428582920a4433981a304962c6a141c3b5067509d60a48cf30522068c33b8ddf0cd6093c16a8ce2806b01f401a8b131b262e340538c7701af0d9c0324035801a0b3401a800d0072052403e808f05aa36fc141403580720524006807d011e00d406b86111b26366412ac0d918022ee466d802f191903660a4829104aa036206bcb3304ea2c0a01ac2d5050a366416a82850cea035c01a8d930d4e2ee2142c14905072ccc22f8b2a84ab093c38a40358292195412a8d8b006a37340d8819f013219dc66d862f186909565998b0d04ae332206bc255160501f600682cd07de035c6338039001a32d40f386111962093c72e858b185a31f41428bf1008e18745d08027093a015430f86210c4a36a46cb869b030a01f40a181b102f208ac141428583ce093c09c802900aa187c31286a30d360a1415c449d893a369230ec1e7049e162c63e81c31b11184616a800c8b17051470a8d9d03090fbe00682cd07dd131e0968dbf17e10fce10c824287df035c65a800d1646319c01c82d519620fbc318824f0272079c0358051028a06146ca8def074a190a1f7c0d7196a00e400682d51962093c633809f03e6330c318813903ce01ac0288145030a19b46ca8d3b1bde0aec1d583b1185a32ec65f844306ce199a05ac0b30169035e00682cd01ad06f61e08340823f005c07d40d78b16035c0068039023e06f46384293803a037a0decb8d004e015430f8da90cd6093c091c2d518d5047e63881e102920b54635824f0cd619a46ca8dd10c4e067c02a81b1005236245ec411b9bea3172074c6290d860f4a06cc7071761035e2c5803903c205240368051001a18d407480d90272048c5dc802700aa187c3108da91bc2365c6cd866b1b9e068c12585d30526046c08f8da500fe184460084c70cf6035a091c13903c205240368051040601e437e8d89180202cc01480550c3e18846d48de10c22366c3358dcf0346067c26385d30526046c06b83ef0c2e168c33e861d04b202d40de40d9801a00e42c5863503c2)))) (q (q (ReplayFast.packedGroup 6 0x1ec06780eb169d0db603b8073096e122a128c0cf177102ce3a080b304b21df43a98251092e0db43e3878107410db63a9811d092e1df403b8071001e01d400c8073006a152c1d087cb06da150c2df83df09a2180c3d787cd055a144c3c7818102c2317a128c11f013601dc038807500e61ed403d80350f361f1c08e8b8716da09441618b888f371f2c3da809b00e2006c00787810f7a0c8c16187d306020ad45db4799855a090a3cac07100e61e443d987ad08f62c1c60c834918291e463c88b79070a2dd23c8c387071231023bac5d70be11d1e6368c1b04a6318a3a1c09b0032064a3a0c0b30f46096404e801b0e861e343a084710be6175c1a047418e8204743ba807700e2006c007807500e61e643a384970f2a01ec01a879f06462e2a3a3c78d0e821d1c3ba478d88d62b323a3c7a5023a11e404e807100e61e6c258849f171e01ec1d087948e87096403b80730f3a123c245848d0b5e12dc2f940b381662b6239ec4970e7902ce12c8b8301662c4c3c085bf0e8e12543a186028e8f151c39347438bfe0ab4305860f00e201cc3a187470e7a1edc03d8bbf161a2e1a3a3c07700e2003c03a80730f8a1e3408e827d1a6a2e1c0db8c5a8e87182c307807500e61d0c3e2878d023a09f463247438e7a1d0c13e87908e8701c403a807318ca2e7c03d874281672e0c3a38b130f7e182c12c811f00ee01cc5e080b3091612343e1849b07d22e9c39a4bc18c162f0c3e487b7023a2f025e1c60f0e7a1da25e0c09b00e20064039807b17811efe30587be9783064c5c043a180ee01d401a80710036003c2a583a08e8f2e0c24b848f0e8d2e065c38b6d04a62e025c5c30117151d1e30587550c161d1c5dfc11d0f911d1e305811f013601c400c807303260b0c3db807b0e8d1ac636686b09753153c3014b858a8615142a385769707182c3bf473d8aa21cf21d0c3a1073e0f7c1904b438c1e1e9c30587d0968311bc20e4b0389c22bfe37486908f4f0abc0388075041e2c923c9c213019a08c23c5c21304611e2624a846307dd096612c876d0c161dc23a3cb6d1702095c5c447438e8e04743d9473d80ee01c41f1839e8e5f01c403a8073023a01ec5a18b8503662e0a393c60f0ed1096612c873705161c9c390446788ce1e12393c0cd0eb109663938017001e0a2c06f8279023e01d4039872f0e821d0c38f873d042e08c4345869708e209643a787858bb2358a12cc21704b11e0603b807309222d02397c75d0eb61c9c00b800f0516037c31587888e4f0a2c13c87250f161e4c3c08799042a08c4349865d0d9a1d04393807700e604bc08e879d091e02cc246879b07d22ea2392c7a70f0a1c94069872e8f0b033c06687848f4f1c7c39e80d10e951e2e57f8017001e0a2c06f8279023e01dc03a80730e5e1e9c3a58785042e08c434586970f1202cc3dc82598baa03ac3c5825895ff1cdc3ae8017001e0a2c06f8aff0f13047c13c828b013600640c98b030e0e085c03a80730f1208c43458bbf0f1603ac12b87c1023a2f5a3c5cbc905222f1a3c4c0730f161e2408e80eb178d2efe10b86970d3a0a5c08e87c1177717546b44b03842e01cc3928731046204743458bc717ae1a7412b829695ff005c007828b01be026c02f8279023e01dc039848f1606122c246849b07d20b0c3908217174e1e243e18231056a1a4c5e68aff0d9a042c2054bb987d62ea6227840a974f1754075844f019e10b45d0cd5f08152e762058b8d84622dfe34a86ce968701c403a807316fe315c0da8c5896830fdc2464b33804e0152595c1c503a52c962a981d096471ba426f4b1f8a361da258dc00f003205f2586cb0d0eb52c4e3058754879717041e54b0d84fa1d62581c07700e60ff424646338c66096256cc60b0f49186e30d840a959b17642f94ac183ea054c0ca4ab7955a052c6f885df03de05f410881790a9e132427782cd05a6086422f85b9048a09c420a8d28955b07bc6bf4a95929624dc17e892682b305640ad85b894d301b40ec8dee8fb701bc1d686ae8e53079c0a08dca8e370f0c19f41bf83da06fc38ac14d035d1c4e307860b14111c3e1c3838516bd1c2e5b2810b169d1c262a2854b07011c1e2ec846b1ac51bf61a9834918851a9e02380e48d4714240cd469b9a46152c29f467d809e36d233dc4d30cf3177c2dc419f83b2051c0d9819e8cef02fc07f467587820cfa30ac3bb0c2919ce15e82210539198e47f89010a3623ea32ac4c509c1194624a86028c87125420e463f8bb617c2073c3fd0911038e073801101c518d62d984ee8c630fdc34c462f87ee1072315c4710a0d18762a386028c2b0b9c19d44cf8466167c27243258a9e16520b6c4cf02da13c218dc31b002a0c92309c2e10639184634a822e8b1716d427a452787660f9a283c49107ee107a280c37b0165131e10d82a288131b1c37284df0b3a1022257c5e104e112761fa8420890b0c3c21244819a5e130a1f7c3f5083d0f2e156860287930ab412243978d921a7a1cac4cb0a790be6249837b090d0bde1878d5085e7133c266802285d7034c09942b987da120215bc06f075e1aba142c01102f109d6249848c84d30b7c1b0833884ab0114721424d847e011c0bf422d849a04dc116424d849a304c09f8c72849b04f409c8141183508b609d81391879071e05580a301522ea20e2c5c10b7a05fa0e1c02d0152) (q (ReplayFast.packedGroup 6 0x9fc4144cf984f6202267bc5c50b92292267ac5c50b96278a679c3bd098533960b088ea99b70b7c19e4cd78a3e146c4984cd1893e334266ac70d0bd925561f5895499a703ac61b4cd187e235524d0c3011341281e505860d140d317e2ed8c5e991b17342e789da93430bfc4f94823991a268413f8822970305346b7411f823e1382269c5dd0b72134c5c044d589aa008a667c04b063e00840be4ccb8aa20e8a476c16111d91b4e109827b18c510b611886d308591ac6358840c894718e436d84a29993084c13d80d10461098e02382628c9b1a3432643d587aa0282663c0210805330e2898654997f05846364cbd85ca0c7a65dc04101c932de06886ea996b0ffc68a4cb187fe16e2655c25d0539318e0688c62994b0bec6a74ca38a9e1c4264fc54f09ed278606888448cf316f426486788377067403c81ba8b8f369468f42298b8a172c2e389e0844f0a7c1508075044e08a40114c9d813e08425d4c5bd17512db61408b6c9937143464cc3c30671184e2aa86128da71a34369411f8b36047a64bc5fd0b19323e00f801501bd13562ef84d50b71323613e8910991316fc2a884990e61320e0b088e298fb17742dc4b838bbe2e0a63dc49107ee012c023842298f3154c2c64c778b6217c2639c2cb16b531c6068840a98c3012c190440986021022624c0cf10512e3624b8c608dcf1b9c32a46eb971a103a30bcc490dd5174e10985d30c2d31b6109822e98d72bfc11a4c699c0a1652633c5df04e5319603c813498c72e345e445e98bd21382630c3e30985193e367864f022d317e23a8d6285df09e42f842ed85da0bba62ec3e50b19316e34a823298b30a9c11082bd053d312e37586ed0d2a1b34625823287670ecc2614c57839a07440218e42989716842064c498d9a103a60dc3b318350afe15f80a0988714644b34687855e1a1a51eca3d0c1a182c51c4a3d9476183c51e4c41802a05fa61ec3ff004530ee20686cd0dd5184e1868612986b09c4619c0bf025130be386868d0d8e08c42d0840a985b034c06887ee984f10042dc4c218b4a180a60dc3bf0b21306617f8d4e982f182c30789c89827304c306860f1395305613e82810fe9304e4e4860b138d30063058828973f17142e589a2879f02ac1e74b0d8b922e7a3d1c5f70f451ca60288728894b0ea425240818a9a2c32018c0310101049609d81248e5716fc3954bf983e202825d3c3eb174d2fce2a88d44894f05042534b41892a2d025f8c50f0ca91a8e0fe86a28dff028c37f4bc184362f021cac549072902d615880b48c5b07d43164bef8086021a5f2c5fd17992f660fc80a097af0f0421b82688263084c13d8131019a356a5e8c16103752f3623784c2979303445dc4bc788e217ca5e1c46508392f06154829c833307bc0cc4bbf803a00440bf4bb78996152427847098e1214fa5d0c21b05520a7a3a8c1490ea12e7e1f58b9f089a2e825cfc44d07d610ba57dc495083d044e0898afa8a4314742904b9d925a1486290896a971f0c0417f8924971710f46be4b898c9203d25c3c14d02f92e1624783f709112e0e2dc82e5170313540114b7985be329a5b6c83d105209f44404b3f85860a9c15147a585621e92595c883112605844424b13891e04a2586c1a703992c2e02286a4960b2c140848bd295b3100c2dc468583b61a12566c5b3084502060dc80809363153c30948c1855a091a452c49501c1060e0a481828f9b058411a87c795fe139a0f0c1e11b9d1a1609e8e2a8cc3198434247c5967e0e2457c4711899213c235bc6b70e211f0e0b084e68f83153c27747bf87d610aa3dec5db051217c23ddc5570c051ece068840e8f63047c32a47af8316192407b47ad81a2350434986cd17711e962ab81730b16090a3d1c5fb16551e7e02f801303251e760ed81828f37042472d4795828a07a40c343cf879e1dee69886c08ef3005400d80210843342c210477787860cea170c2e107011da60ab8192824b11ec092475d828207ac70e475385960b4414e42ef85de16e23a8c1e103151d3e09e80f68e9711a468784c28ce70a9c33947458e8a1d1c3f380d111811d1e06680d310b51d1641188a5019e26c23a1c0fd0e83005c0504739832a006405044bb80f612ea398c2a70c051cae1fa87238bc216e238fcdc106dd16662cc859b1739184e26484ee8c2313c4277804b0c250c4e10f80db048d0c161828313004512ee09a8d6708190e860088e5286db0e843a9836c874300343d387690c1e1db21b6c00d0f4e1da430782590be21db208fc6110dd902d603880750aae05cc0e940b3816a0162006c75d04b2047c3a080b30f1a00343bc83a10e7201dc00b800f00e611c407087770e460fac06780eb174e2f1c5e8849b08f612f4245877a801b096408f800d0f1a1d3c03b801b002e003c03a80350ea61d442f9847108ea1d2c070871f0e8a018c19080eb05fe2f3c585810f1865003612c87430f1a047c1b68479023a00341d0c7530be500360398071170201ec2388475097a130425b8747001e018c03b801b00ea01cc01a83a1001a0c843d8872b01d61e521b6c2590e861e3403b807500e600343a985f308e211d403b8075006a047c038801b001e0c841b68497091e12ec3e087b30e6203ac3c8436d87420db23a9c09d013601dc03a85ad0bae2e121b6c11f00e2005c00780e106da1f043dd87b30e62) (ReplayFast.packedGroup 6 0x343c08725096e003c0708271059a1eac007801902f21cd43b9845508b61ee23b9c07100ea2ff45d182810ee51cd630587348fa701dc03a801918fe15123dbc1b7036a2f7237ac2a7175518a63d387b6804f009c2948e690dea18a23e7c07100ea2c923e4c3f10ba51eae3b687bd06da026c3de807500e60a8459f85b10f551ede3e7860d0fa51eae16585f08eff2bc43bf8aef03662bca3bfc1b5036e2c623aacb5309ba2d7a397c7ab0f921edc3bf872f0ea92c5e20c8320854301d403982a70541131e03a80730552131a578caf1162e06e45904e898aaa13ba743c2ad06253a0e03a80770069395611e8b05008e39f264bcc9709851bfe6ff86fe9bab0d247434c018f4e003251ac60b10fd219e2d585fb003201d4007807117561e8c0064859815602a456148218b3e08ba293c52710b2219c22d8a350bf617dc72a8d931b3201946008821135e027c7418dd503a93a0e2de85bf0b822cac06688f49cab149c42c811114dd30066cc8aa290cf219c74145278b7616fc2e0852710bf217c41380d30fd9149e2e08c010a4e16fc30588608a4f034c72a438d871a149a516c1a70ce526be2fc88bf945a0282433c5bb0b82116c06880cf115120862df85c11042219c22d88bf019a26ba743cad5009628ba742c1451cff076c0c34a2586be2b524dcc4c50ba5219e2dd85c1137216ec2df8867144928be2de85bf198128b6256874a90df11242de8a2d08b639fc517886f0a2a21c2516c4491cfe28b2741c5bb0b7e17044da885f019a2312740c8c501a222a2517ca2d0a3614445174a358b7e17043924a2f88b621da516c5bd0b7e28bc28a851b145928be2de85bf145e144451a4e7f8bf217dc740485990b239fa740c3e50901219e068886690c7116c4314e7f8b7616fc3ff894708b6257242cc5bd10b239fc22b845b0ff2200c288832f100939fe42c85bb0b822404068880890b316f42dd85bf1296254428f8511124e0cbc4a648218b7e170441087e301a621626c6c0ad1b1939f60d381ad02f905560fd8d85032605543cc4e7b886e048273cc1fb0ed1370e68f80228cc3087412141659b86008a0a3c0a903b2051c01581b3040a19840b2424d8296093273bc5bf0922180a73ac789092a118c6b0c049083935366a683eb1ac10a5615a821705290aae26882aa9ce7155427b4e718082021a5e1c3f5178501f61f1807c9cdf15a40964e6d83ce0622695c5af1a5539ae22485eb1a4a250a734c0a300b1399e1da833e9ccb12642124e6385fa137a72fc4711ac5397600a80628f971f2c4b589750a1e25c2672c96b19ca24023e5c7cb12d214544b3496f8c1e24523e5c5110a3625ba3c7c7cb0efa05843c74e5b847e1c0272cc60b1caf183c43f4e558c161fba729c479025105660ac86409ca30c7c00f80de9c930d7c5bc4e478022391a14bc217052d36360ef8d8c9c8f007c18f4e3983b2082271bc15303ea064a714c0bf01f938961dd82e7068138860bd8e5104320a1c156804704891e5627d87950ce21bd42914ded8a9237b22b3c3b10acd1b5e2a986d684eb0dec13a4e1d816e03fa1d9c4ab0766121a70dc2a7057e2f0471a82d69c33034c3c5411f8b2e047a70ac21304fa318a1e8c3a707a1384e0c781789c1b0aa41234e09892a0f945e64e078b6e16c4223467b8b8219ea702c4d10a19306e60d856b0a7937f6300841e9bf30ab46fc4dfb850e35d26fcc28707e518de02686369bef01d40fa80a09be70d7c045415b835e056c29e42c7858e180a6f6c4cb0a7d1ace36386b29bcb02a402c4de18c4a015a355c6ab0db937662a9820f0b1d2b3656684f498ff142469a42ab8a8e31fa040c2ab010100c6052803081cf123c073416d8aae05b2582c2a9160918be248862e873b02dc07e439b873a17f41cd4dd78cda189402a8005030d375610580a09ba701246a580e09b9f1b942734dcd8562180a6b3c21f048930de1f680cf0816359c6bb4b2f820a2ff45978103186d37266d782109adf03e46b784469b8f03e41394dc39a72354a6e0c3ed081932c62f08cb08cf7086433d4cb38ada36bc2c840e78952039a5dacc8b176a06dc6594dbd91ea23c417d88f2995b0c24642c3f9084531fe2b4853e984f17746134bab80e601d41514ba3974632b45d581b719092e8e63f81b303722e8a63fcb99036a31fa6ddcd130241146628c89729b6b344c19c4daf83da07cc29f4da783da06ba6a2c4cb09e2369c6a24dad8a9e13c26cdc60b1b352c1610d8244821f31641658ba105190416582810f020a2c3a142c01d0509369e02584ee9b37366c4814da3813e06ba058c0b101e1368610781d49b370a044054d918296362e07e8272996b16f439185bd1aa632d26bec1fb032935be1e0833a8e4708643914d6985061ddc2c94d5b8bbe34e42dc4d5585be35026a9c5e1184d354627885b50485351e2a1856d035d351626585431c1213c26a0c21d043e008a69cc223044a008a69ac1fd032934ce1898247043a008a698c5e1080208942dc442b87e2127c2154d2d93d237ac4db4d2b8b6e09ba68fc0bb017a16e2646c5c5191934165248451141133ee22a885c948f341467d8459089e27ea51cca3910fa113c5234985930a115c22d880e930b261422e88109a37115c22e88589a2717742864d05944a217c22989f699f7211422588668f8f1f1c11749a39346))) (q (ReplayFast.packedGroup 6 0x14d411285628193005c0ef8b5901262d841dd8bf8812719c40eb801d06e2312411281e316ba099c04980c916d607945ab86410a9a04b40ca40c9803e14241b484010a0603220f1c2250ce2007c53881eb03c62dac5ab85090a6e158e6a98368812717cc0eb80170126069e6d88b628127024c624867104ce2d3c12580af04ba2d6c08480ef1a7618945828371003a069c63f8b6a834f004400e855b03ca0e545ab81a713e206042b14c498ce2075c592c01d032519c65aa81db16b2079c1668b5c8ac32d9408a8c7287a713ec0f481870ce21b0c1e942c9803a3a2c1d5875509f2013c59282c916aa054c5ab8b6900da07942bd856085932c9400c82c900da01bc5ab8b6103da0eec05042c983d2013c1d587550286372c6ef818b04a6095c5ad82c916b92c9600c813f027a2d9c5ae83c117f12bc61d583af16c636e45b049f18eaa1e5402b48e998922da23cfc1f31bcd1e7612b8b891cd91e561aa8b688eab02ac2f9470f83d22c7a37bc4d10a7214322b2c3550ac91b7605485f380722baa104c1df041115961d486368ac700ac5a9452987620eac1d78b6716c62d841b28e7a841315f410441f78542028470f81fb03e22d5c5aa8b5900da05246bd80a903ee1e721e9c3a5076a2d8c1aa80ab07a50da61e1834085770ac46ba403f8af60f4a01cc03f16d20a845e18b5f00722d640f78e3106d236c416a83bb16ca2d6c1cd877b1cd500e61018039007e378c1308b5b007200fc5b483691bc6017c0328b6504d6004c1b385eb0be631fc5b1859316d615ec4ba403996d200fc01c8b6705420f0405081fd16d638c45ac857d1bee2d5c6cc806516a6072c1b381b30b2623a201ccb4f0a520aec27c803f00722d745b58607027a0da45b284290ac61b742528b6306ce397468c4563807e2b045ab852916d60ec401c8b5d0c0e2da436f8563076a2d8c2bd8af08ac71b7c01f852916d60ec401c8b5d0c0e07ac5b482a11c622d642be856285772dac1d8803f00722d7430381eb169e04f45b4836916ca10a415d83b516c615ec59242bb876200fc01c8b5d0c0e07ac5b482a11c622d642be856505761bda01fcb5516d214a45b58d9900ca017c5a98343007e1d543ca857b06ce2d8a370cb530eaa1e52294cb690a522d647268b5700ca36641b1836716a61d540e58b63036638142c284f70a9e23a21b4c36900c914a60f98b69054238fa01ccb690a5200e45ad452983f609743cf4039854207ec05083b516c60f0c5b5857b07762d841d282cd16b2164c056803916ca01841b48b5f07361c3c1a389f0807317ac1a883d30d821b84294803909b613e46bf875505be0d8c01f83210f120cf2747c343069e0cec16f8b5e9af70a8427d8d7b16d53a362be8b68967f12e45b346ad83ea2d5c03681ef16b207f45b5804f03ae02b41d5857f0ac318f435685608f5f2dac2bf83ab015a13e40eb809f084e0cbc59f8b4f009e04f40058b5503ea2d5c53486df0ac1002e09e804f04ae001c6e58ddb1bbe002c0c54007800e00243d74b3f866a2cfa384cb6b013e0ec45b3833509a212a43844d9d9b3a0162745c0fb169d140e0fd8a71003a031428185b91aa617740cd4503803a07ec28181949cd3110c5b34e4589f62da2715c3a707520eac5b08b6716d6303471241899b3a062268bc2e71a2d38165ab8b5316b2072c0d988e49a8702ac02c4c49815a16141e94c2d868604820c1c06d03050ede31d82dd85422da20fbc08d09f6078433886ad05420b741d583b116c62d9c616814916ae07dc1db4c2d8afa13ec0ed8d43030d2c7e27d80b3163d307e5b184f903b602cc71983ab07522dac6068b668167000400480b2981b0f045b482a10aeb15d40504bfd80de0e9c7194bdd827a2d3c2218e28978700fc7224ba3969e1c2c7154b7385962d7259fc1eb07560ce419d8427088613e45b3860702822c962b284a50db61bda590c2431aea10e602380e0886710e421985b892f710f42208156914322840db81b316e522865b781b5183d22763e98860888b11142dc480d9a7212ba3ebc7d7101a2284068889c901b0334067897a8faf20443eb80d310191dee3bd8c0d07122d8a3bdc38b070a2d8235fc0ab0ef60f4235cc5bd0b82052c0bf4373870a0f4435f86b906e50f461c283d0963f07a47194b1b8fe61ff406987d4963311344ab4af387c60c6a517c045145d2bc60f2856295df175c452c5691c0906660cc8e3705551f4e6168c4911551ee606281268f57151c6d7856d0b1d1d7e308831a8eaf0fd463e473787da033c2054735892a0f2a31ac30f0c6a2d02392c30f17850a8674182a0890b1254237848485430a84392448b801e00640bf42a18e7a1cd43d587a709160a8416587368e5f11bc57d448b8f4e3a0c00780190e6a06043ab873d09161eac305872e8eaf1cd43d3873d0f560b5439bc00f002e037c03887590e6e1d7c39087570502033403d8b5a8ee734842ca4735855a1dcc6fd87d30e6a37e41e58b1b0a9e1ee23e9c017001e22923dcc7270f551dce263800d0e6b1e9c05a87258ec62c7c3d5448b80ee005c00780730f020384247848d0b6e1bd424582ad1bf60964122448b80e601dc247848d0b52122c2a68d3e891701cc03b848f091a16dc37a800d0b6616bc00b80e701fa122c16587d304ed122e247807300ee122c00b80e701fa12342d785b70dea) (q (ReplayFast.packedGroup 6 0x2d6c5b586a300c500fe01f8091012a0e9400084f900a22d3c04980af003e01741a18339084e03c469d8dd716aa14245b58b690a52111201fc09500a22d3c057861f0c8a03c4213803f1c562d8a01fc01f074a02bc04a8051169e187c32280f1084e0ce4002836516ca2da42148b67007e2d6431386190c3e36a404883a50002015c5aa850904122daa02bc00109f200140288b4f04ae07845ae8e1f16ad00fe0288b4f002e02fa000c051169e02bc00f803f06820cec213805716c60d941b38aeb0e16000404a809101e2367c0d14001803e00fc19d805716c60d9c575835f16be00b41b280510e160d0c1a08427169e02bc0008b67027e03c469d862500b5000602b8b63007e00140288b4f002e00045ac80bf83422d74718825716a9000600f803f0676015c5b1836715d62da40288b4f002e1b74000813d16ba18ec0fb8b6a80af007c01f833b068201445a7801700ae2d9c21b803915d61c2c05f8095027a2d745fc8b5915d61d541a18b6900ba161407440bf803e00fc1a0805716ce10dc028803915d61c2c3aa833b0686109c5a780af01e234ec312805c80af1d540288b4f027e0ea42f98001803e00fc19d83430682109c0288b4f012602bc02b80f10cfa34ec0008de080af00141258051169e04245ad805700c72d5412b8b7280af00740cb403f800a092c0288b4f003a027c0cd8b55000f095c1298c7316b900160288b4f009e024c057801f000a0e941e083bb076a0f0c5b38b6116c62dac09f806f0eaa18f46ed86c3084e10a45b28007067a0d0c1b08b5f16d215ec1e84007800a0f045b38051169e0e9409f83b516c61d5404983bb16c201bc027863d0d860f0c5b58011065a018c5758b6906aa00fa002c011017e00140318aea800b00145b184c1000e2d6436e801f017e0ce42008d3d00a22d94223870b01e634ec3128b6906ae0172003c00516c6007c05f833b0672005c0618db10f3e38d43844005803e02fc19d84f9067201440498755000e2d9c21b8b6500722bac06280f30e160d4c5ac864b1a7604946ca862516aa015c002818a818b007c05f8339000e2d9c21b8b6500a203cc69d870b06a618940de40078eaa007c05f833b09f20ce4200842700a22d3c04980af14e204fc1d48ddb00d6001c5a88b55018a078a05fc0510686031c69d862500722bac07b8b55024a2d640de870b06c202fc5af41bd8dba01720d1c36506be1c2c5b48dc516bd049600e80c303de049207bc03915d6031c69d86250c9636541a18093023603dc5ac8091018503de1a1809301ee016208dcde501ef00140c240c780a22d3c00f8a7103462d7407b8095027e04dc5b38b51007203140638aeb01e60d0408d81a783ca2daa079c051169e02bc21384370e1603ca07bc1a316ba0d0c0288b4f012602bc00f801701ee03bc213803906822bac27c870b021209a41b28b5b16be2d8c5b48bf9005a1d547158b5901aa16145aa86370a1209742c987a083470d0c0288b4f012602bc00f813d0e9e03bc213834109f200e4575870b04d20d945af8b6316d238ac0168755018603545ac8b550b0a142431b85930ecd03560598688818701445a7804f012602bc00f874103e607bc0f881ed16d62d545ae8b57027a01b40618dcb0eaa2d8c0d1836516d213ec3a88d9506ce192c575870b01a9068e19c833b084e13e43a786490ea104965788b6b0a120652061cdb71bbe03dc5648750817f070c5b44051812602bc00f8a71017e03040618b5100d6069c1bb81a316d607cc0ff81f903fa2d645ae8b5716aa1b74148805103d606f45b3828316c204941d686528347069c1338b5903da07bc5ab8b55034619a415284f903c10a960d3826716b207bc5aa80bf16a207c45ae81ed16ae0a4406082a5013e007c1a08d4916ce2da430384fb13d9068e05f8b51034e099c5ac81f116ba07b45ab829103de2d540a480931ba2068a133c1a7013e030c060801f003a29c41338b5503c60d0407c819684cf1b741338b67076217cc1bb81a7013e0e3c1a1866716d210ec222c35716c90e3e3878b6884cf1b74049801f002200741c783ab075e099c5b18b6109f2110c6538df31a2e0d0c5af8aeb16d215f40e186e10c4e186437982070a4606c4713438f8dba17cc1bb80bf16a201ac04981a7013e007c2218341067213e41a18e3286ef069c04f80bf16a2005c04a813b02722d9c5ae863b00722dac16dcaeb03cb07dc5b441a7802e02840f28b5506ee069c5ae80bf16a20f041dd83c316ce04ec16d43778eaa09aa1bac38f0c050b6e5b083a500d6024c028863d0d76372c6ee839505b611ec1e08b6685b70e9400f801106ee0dd416d838316be0c7c1a1836306c22bac2b0805c834f069c1e1874085070da429a8444837b110c1b441a7802e06f43aa81a684d70ed45b141bd96d602fc5a8813903ca2d54028806b012607ac13386390db606f421380bf16a204e400f801708862d9c30384a7094a11e423d8b6316c20a0c1ea8d22837b02fc5a8806b012604e40f28b5500a2099c6f786df037a2d9c72286070126159a0dec01f0379099e06080bf07620ebc5b38b611a9238920f5c1eb0bba177c08041eb8186030453884d10b71079659280c1018629c413585b9003a14140ca41e38a0a142c2dc40c982121be2049c67114e2024c5b081e316d607ac0648b5c83c7007c00e86a30a12) (ReplayFast.packedGroup 6 0xbc5aa81db00722bac36e800100aa2d5c0298b5f005a0d2402886370c3e01bc0048da916c206141dd824b1c3e0232029c05516ae01d40058b63007e000c0178b5503b600e457586dd009a0b7c0298dcb00de2d841dd8e1f01422d740fc8b6b00b613e43d78c2d0165016e0178b551c8a1d92029c05516ae01d40058b630006014c02d833b1c3e028419c8b5d03f21eba02dc03915d6013400186dd005e2d540ed83bb16c20f045b387db0d06002c5b183c31c462daa02ac00b16c600fc001802f16aa076c01c8aeb0dba013403681831b9613e46ee805116be0b7c02987771b1a2daa029c03915d6000c0178b5500162d8c6ee805116be0d0c1b0805680a300b41a48d42801700fc001802f16aa076c01c8aeb0dba01341da800b16d20a8405081f916ae01b40288dcb0306377427c81c31a3a2d7a028c00b076a2da415080a103fe2d740a0813916ce2f745a8400b96d2002c5b08b6b076a00fc001802f16aa076c01c8aeb0dba01340fb8051056e1a0c104405181aa2d72005cb6b007e000c0178b5503b600e457586dd00a62d740058e250c2a0d0c1b28b6900a22c7c221814116cd002e0178db90006080c5b5805304022d745aa81db00722bac36e800109f2002c1b2832f00a203fc2ef86f6801700bc0018b6b00a62d7401f8b5503b600e457586dd0242109c0058b4f0876110c5b28b6702822da41ab8b1e80a70ed401f803905b500fe001802f16aa076c01c8aeb0dba0e9402d803f00a21c2c5ae8e1f16ae014c5b18095015e2dac68e8b5f005a015430f8b691b5213ec0f0405380a62d9c001802f16aa076c36e803915d6016c01f805116ba0eac1d38b6b16c201dc31d40af812a2dac1d78b611b720e94001802f16aa076c36e803915d6016c01f805116ba387c5ab84f90e1207840908da90c3e068a04ac05316ce000c0178b5503b61b7401c8aeb00b600fc02883b716b9014e001802f16aa076c36e803915d6016c01f805116ba0ea41d883ad16c62dac5b081ff1b7100fe0298b67075200fa029c52916d62f5c21b8b5f00a62d8c1b28c0d0e35014e01c8aeb012a000c0178b55074e0d245b080531c49016e01c8aeb000600bc5aa800114e203ec07e824b087e10ec2218b6516ce0ea41d883ad16c62dac5b08b6905ba0b9c6dc835703f22d5c3358da90c3e37940e1802516be34e45c18d1c805f016c01781fd16d6000c0638b630afe080c01c8aeb16d2164c1aa893080b700bc0fe8b6b0006031c5b1857f075607d45ab806d03f62d740eb809b0dba00e45758001068603145a9814b16d202bc5b3805b09f20cbc0c880ff169e04f435640af80722bac02680010282159435780250d7a02ba063c02f000607f45b58e8d03ae07d45ab81fb16ba1b7406380ef0d0638e2077c06d0dba00e4575804d0d5e03560a08b3e818f07f45b583b1167d031601581b30187313402c402f805e2d8c1da82dd014100be001820316d20a84050802f00722bac5b48355000616141e382030a120cb42c9893081270764049400396b2000c5b4408d96ba095c745406386a6018a003c1450056350c0b386650c4d000e150800309f2001c5aa8e3103de00e4575808d04d5001e00182a109f6030c5b5400580563672001c0c516d60a8401c8aeb018e2d540f480071c6a02845ab800303e201b40f08b5d0cda377c6d486a90db6187c077805d000a2d3c385813d04ae14a406a40ef80722bac1a7835716be2d945eb85290e522d9a063c0c7018a2dac1508e31074a07bc15080011b620ccc5b180ef004a34dc0c782c881df00e457581ef054236c45b183550af61d5403140c7854200e457580c716aa07bc6d8808d16c503a60ab8194818f03145b582a10072001c71a80a116ae000c0f881e116ba19b46d486a90db6187c01c8aeb1d1e00e4575805d00b200b40028b5f0e160b7c1b0833a800f07a4150803915d6027c0038db107820eec5b18b6716c215ec1aa8bfd07a604ec0a0814916a22d745ab829b037e05145a940078072001c57540c58542030e0f98e3e817f39a45a740af80460b7c1738b5f16c20d1c1e840938366081a048c00101f900be5ac85850dba06540a5815316a600bc5ab408d80b62d9c1d48755155a2d4c015873907862dac5b483550af6018e074805880b70f0402d81ef0e71016e02d8b6506a60f045388b5900c60d04213844312f62d3c38581bd0c3e19140cb8195049607ec07a813d16b9018e02d8b6506a61d5401082d905be0b9c5af8b61074e34d45b5857f06e5016e1e08bd70f2a10dc5af83411c4a00b400d8b6116d238c45ac85850d7d015e0ed86dd000237746ef805d02361c2c12580fa80a70f1c36e8c1e80a32d3c09e8ba2807f13045b1400785421d545b180531b62000e57586dd16b207bc5aa81f316d613ec0f68b5703c219b436d86a903e22d740018005800203f407d84270886092c5b386070eba129c382828f08f20012001c75516c62d3c00184c10e15000e36e8b5903de2d540f88b5d04ae07cc5b584fb03da2d5c0f08da90c3e19b469d875516c602343ce80ef084e000c02d8343069e2de45af400582562d42000c00116aa01445a780070009000601f8001000a092c0288b4f009e00742848df11c6e064c5b58b6916b22d5c0fd857d0dba2d7409e8a690c3238e201fc5f3000a092c0288b4f003a00fc38581090a52))))) (q (q (q (ReplayFast.packedGroup 6 0x281a2b9c5730ae904b6090812c82ff010c0bf442d84f621121c5c55305050e261098184870f0fc44dc43858baa09ec216418382ae060c084838907160e1c1c28bae871733741c58bb08307060c3e2838507162bda1c4cbb319c60e2466f47378e6e23c239ccb4b0212314a39bc16111b91ca64d28161130d1c8e0b382468e1f04a401c811300111c2e2ac806c8e1327cc4fd8a0311721744262844a8e0b097c080440988123352343c5590d0d1be61f680d10a0631c22f4c16101a635ac36586cf0dd21a5411982350b3e17a237bc28104fa20aa371c3e301e90e5e1b883d0852f047439b8397052d1b86288892e8dbf007466346dd93ee268450046db824616e236bc9e113ed124e2498cee8d8725ac14088fa8307060c57a46c182e6155c6a846bf8aaa1aea35ec54b0d77125c1e546a98d52091a358c6b1048d185e22d80cf0c2d1ace070824684eb0bfc2628274885b03ac109842c8d6316dc57d46af891e1872356ce5f08e216bc57d46a98b6e108a351c5b704891a2624a8bcc8d07125426144df898a143c26f462387ee188a239c93312d6144c4b842f78b5a16bc23982f68cfb123c24a84028cf719ec66b8b9d12d119ee4ba8521126519c603d80008cdf0f4c73e41e78b92079a336c46f092a1092335cd0b0845199e65881648ccb182c3078a1a82af1e440ab8b770716311a09ec44d19f5000e09e82571712000a14cc2990f71194e2df8a888c970a9c14e40d98c960cec30a85410bfa036201dc03b1b85194647689028c9b26ec22689b68c97135c1bf85448c9303143f580d31049191e03d8b7c8c8b1914323883b089a20c2323c44f08b6276a322c82f13a611544ea463d8f6e000231dca5914b6143c52a46178602185c07846078b6216d4286439f873e2c2c1cc444b81a60fac18086b086b3112c6a786b306b117ce2e684c50dc5173628984c51cc5171e1fd80de87030efc1c045c5918e115c45d41cb832a2b040f781ca8b471f4c44e88c7019a26da2c5c01701bd15ee07183bb01bd159e04d8d390acd128e035847b075a128a2b3c5e11b5620322b2c0a31665158e6018605181d15861fa86428a53217c74080cf019a26d227ec4fd0f1102ce059887c8a17103c5bf81ec8a072dfc11944fd814e039a26ac1270919079e2e585c513b9000e0f38002894b16fc3ab43b3891e0eca222c54718350b6624a82d885bb0d5416e408f8b4e023a0e0c1c1170101561588054887f083c36b43a58aa60e921e9c5490cdd0f462a38e6e87770fd473a43b78a8e351a1d7c5cd19a10eae2e08722874f151c65943a5855e36820fec1fd148d0e3e13e8cf886ef147c621437385be32121b3c53d1c96150a113c2a7044d0d060238d708667037c07180490c5d0b9e6da833a85bb00ac6a142c5858a180a047c5ad0b6a023a0e7c1cf06dd0b6e10b8bba85b311c420f427584ea3062164c45519a507d60fa8642856f154c69f42a59abe10ba14dc6970d8901f61f184970aa201f4585839e850716fc328427596461b2a135c4c50a2613f2134c30107d6033c25d408d855e0232133c0d3025d09762708aff03d9088e526811d11a508261f28476840f289c22d8868840707e42bb41fd83fa114468d41fd83fa115422d89f483fb2104226884283f7012458b417182e222845b841f7850a1a9a0fac5c7098507c62648c7c83db085411941eb98d62fc2074c27104e607ec07441e9851631dc3cc41e588e234920f1c3f507de107402481d785be0c7a0e1c219196906f62a484f6836f0584372868d1042138202bc0570b6609d20dac9750367182c4bb41a78c1e18344bc41a38b6a089411181a1860a1f020cdc4c50ba2168a0c9c2150f8d062e1868e72830b14443d8418396720e1c59b41578f2230fa0a4c14902ae24f20b8c079114230740dc8c2a82cf004c00e80e082af2a540a482fb1259054e11f86a682932e3c54a40bd817a30f209dc54d0d0d04e610c867b09a904de15785531ced0496179817300b5046e0208e42822f033413d81170c9a1e2a047c08f067901be2fe860100de162c1234113803a00440be41058aa2344207bc5471a4639ba07ac553041e1652079c56d007903c618084de81df0ab46fc80471bf503b610c8243095e05c407c802281ab17144b240c78b820ab410c8df9050e37ec16b826f008e2ada062c0c5019e034445340c5918603344d940bf80ee0ef4050402f805e2eb45cd81b3174902ce46880cd138d02be1ef8d26812b2cbc01f80951796044458440958216041c57e40918b7a1eea046c20f05ad01be1848319083634ca036c5c11b9901761858e6480b7155c27a405786f6191a02ac17101ba091a029c5b50b5a09ba01fc105021a04540894039817204a2017c02f195e06dc643402f837206d4640400b855a37ea004c21b1c19000e12b818480030004004800307822d9c09f8b4f01fa002400183c116ce04fc02a8b4e8007002401c8aeb00162d3c09f8b67000612dc3854003805e2d54004800b169e04f45ae8e1f16ae00fc001861f1b5219ac07687fe801700fc0484003807e002c5b1803915d6000c36e805100ba2d7c1a18e10807f014c5ae8009007e00e45758055169e04dc09f8b5116ce01cc31d81a680ab002c5b1803f005e2d54001803915d610ec5b2835300ae1b044744053801204f40a080be8013002c5b1803f0006) (q (ReplayFast.packedGroup 6 0x1aa44a14035827605bc0b984cb0a9200d40d781f90a7a1af4308413b827616240fe823f050e11dc33d8b4b18222a541ba4589855a181c360816f099615246e485890069181e09d81fd08ee19ec52d83759cb2202201ac3d30a92132c15685c1006a0dd43af40778a7e150403b812282770ab41458d250be216c4122804701c21af425e8d4b02760f4c08945898c820b5a1c8c54f1a420c921aacd0319fe0d5459d42f58b82162417a8391076a0cfc30386b295ef01243ed4af589ee2022190c04906411ace65383b5067e26c43594af1855a0f7405082c3002e274a575c5b108711ec63d387b087230e4418d4acd926a182c4994a5b94b62b2639c8cea956f360c6c282d6952b040c05a4a89876a0f9a538c00b01de04dc62c49e3803e005407042c98c1e182c4f18a49059221fa534c60f0c16267252dc2ad134208644fa425f855a08642ef826f0432177c12f4a599262295e306893494ab01240258248948f0f047084259850e131c12c4a27834e25d250ec60d143927b64f68a2706aa0d1c5944a2796620d246704a239486292c24f8a54944315543294661855a360c3308df09437173c1224a0b81d62572503c60d10e9280e30688689403242c075894693fb183443049fb813e0b0a4fac243048a011c69449f18a0a09ca4f6cce9165a0d3c66f47a58f4a05cc4d9c9b304911aa630589448753190c5c58e0880c70ea403141d380ea01c40e945ff8c0217fc5664319995a1aa418c8d3293cb19b4463816b0d61278624a872493bb08bc2cd85ec8c933504121447389921292189cd851c6e2f02062c649018a217205ac10118a5016e1588313016a016c2da805486ef0ddc23949b9868626e23c9c27b0f2503b615880ec93a7086459040638156018a4e3c4c71c3526e61aa8dd490df0a8443741258a92351205ac0b5024926ce02480849343387407f821f079113c62aa84f0930f0124191497b85fe0bf442449258b82015465e48fb918e2d02474c45708ba2182269c5c107ea1e241dd80db09a523460818c52918f0c4418185cf1a161cba461c41d084a0fe42e746a194921a844f148bb922a09fc40342c984fe0b22453c0ff1c3a0fec57d413d827a288c22d88648d43385443f45118d421444529433381720cca24ec4650939228618583a2913b0c4402384248cd7037c01183030cd51b0615886c090c728cc22d887490bf02e400446b38042007c00a817d0d650a6614c80a704891c8e60a88ef04fe1fca21cc243048a044c21c4593843a1c8a2b7c56f0b25216e2ce84e4908b1b647308e3b0b29210e25481f48dd7034c37548418f12323c2b048218ab2194a111c22313dd20361098396832b2b040ca47db9a3e03823e9c4c905be326a3e3c5e514791f1618284f28f3b1214187846f16820fe438ccdbf0e3d1a7e405860d100d146624f8d4c89ef182c4054139827206ce30781b2842f13cc27b85b3042d0f562d685b50b6616f41ce80e887370f541cd4195832a07bc0e642e38ff2060c492419187ca03d209cc69f0a9e04e41f28c5d07860b8a09cc69f032204e42a78595092a10d62de845e85c7153c634879c83231a7c28c83dd054213240c880a0827304e437185190d3e26c426482df086904e634f85190b7a0a844d88ca300961c6400f82e30272267a38cc4c9086a15a438c45718b7a132c69841918bbe15c40c8850c873738941cd47bb8bc235ba21ac54f0f8210d427847b99bf2002c06d8d1480cf393c03384f68f6f0a843d8cdd901ea38ec04645198c16146449a455b8ab6218c51047af891e180a394c021002a05f2246c48d12d91a7e34f849189221b86305896c8daf2e141de83f689ab0e7413644918c161236288897286ef0ddc37083771259056e0ad854087ef0fdc24884d50172123212fc25f04e51a7e36b869f07ca1ca23d0c2ab0ad222946ec862c8daf1e5434f456f8ade1b5a3cfc32d09611e7615080a08e53182c39447958a8e15a42c646c38d86200a3c8c5bf07ee16e21edc3db01411d9e2fb85948ecb09141ff8b208eaf38a45d0425f8432097c07e80b70489173e06e85ce82ff07340bf81d08e5324d428f896c8e3315446b2456187761582384cd61083d1bc6150855107c634bc5c646d98bfa163a2b0c31f0ac11b5e2b880a0889b11744fe4207840e113422a88608d43182c52b469f8a0618ce28d81b28c13088415e8c3518b1173e06d80228ab71154226885a8a07183c701447f9c5209da1ffc0b704e50e5e1f580d30a06102a10bc5fd0839066e1ff84d2826f02e4070412d8aea1d544e688b913ca085c50582b50b9e2804096819b13fe04dc27e8845130e27ec0758397134a09ec3198cbe872f279409682b9892a16fc1cb419b842e0ad408e8de90d4219740cd89fb093e0fc423f419b8f12032c097412d9172085c15a89f7057227fc34f89a50dae04b439482330d161a746f48d0d02320674073805705561c22096c69f134a10b415c89ff091e0abc2a986030b521a7c4d28217056a173c70c868b0d2a1c6434e8de90232039c24489fb09360fac0cd86091406156c096469f857227fc24785c1072f0ab430e42b9842e173c08e83ed1bd21a7c35086f10db2131415c839714051d5630589348ea3154471741f587ea12540fa474f88c615820fac78908c607d23a0c45b108d1c4e71b8dba8e17125c38545758e26) (ReplayFast.packedGroup 6 0x1fc710827280ff0ab401a8df90bc2086407785c113ea0fd43a7872b029e13ac0be405b806a00542f082191bf2000c166805b018e1d3c38581731249016e2f0821901de002c6fc82ad0b821f6c4fa82730a0a2ab200ac003055a170402d807f07221ec4156800300fe170402d8105002a0b5c0aa80350e52333c3a784390b6a086c16189fb067607fc6da4015855a000c03f82d702aa016c1a88035047a09243cc86b313f616d410f81ff06121d3c070801505cd01fe156805b000600d410786851aae12b40fa807f066e0cc40f1407f895a0a5c2e084391c0e12f430e405b800600d43c682ad00b601fc3858173156e19ec14b81d7063605246508c4519c22cf412981090fe901fe02d8003006a1e3415685c10d0a01fc16b829701222c1412282990b6e16c42da80e702b20c244fd8d5d0d36028c35f8bef07ce029a051c9fb156e1ca419d89fb1aba344a048c2ad00061a1402d80350476011c04886bf02de028c6e983d281470c4c3a740918b8205f421c815107ea07d422085b880ff1a1404882ad0006091410f85b500b62c140df80351bea360c3c6812704220a5c07381f306121a6c05186bf00fe029e05389ed05c5029e0c18af504fe289a051cd130689024664e805b008e08ec3428003006a0ab404886bf0336028c27687351ba5028e3a7847d01c1024621c84d30689016e00182ad049204b4385805b023615340ea405b859a04b400182ad0492028c04887a50836016a051c0030f3216c415685b7006a09246d2823d014e04b4385811b0b8207bc2da878d0cf6075c3ed8af7029200946708bbd18ea311459e8cf11942093c05180c8828f1d3c16f8560825b000c3cc821d0b6a0ab4124823d006a1e34342837505ae0acc14c86411b12039c184874f09e604b433d802f0632051a1bac003055a09243cc85c10b6216dc0f78c9d0d0a16d401a8211061207cc3a787db002a344c19d4351855a131c3e7800c833717040cd4349843217043ed89f513e10d1664e872906750c2652a8d54852f36946b380fa847330444688b4a846f29a44cd400385aa000a116c87105fe21720f7c1ef0ed104a62668776809f12b46ab40038d7a000c0278177006a08fc3c4823705160ab42e08391151204a425e83cb09d210ca094cacd01b32e5c1a2834906ae0d2c1a88b38809f000c11f80350f120c6c11b828b050e170411c82970cf615d41a284b7097a10cc1e5854d0cf60c6c08980fb045a0b2c21384d10a5e14ac29880d90252013c33d831b02920dd40818c0a852f096407a87290add08e654485c1055a151c690422d86122c420cdc16f0992309c0cd802283c718543bb839480072edc00141478fe2238c46f888311b20a5c46d40038d7a000a027c22d164e2c545a28b3516922c445a680ad03ba013a001c28b0db219ec1438035084e0ab411581e308c60c6c11c8247043e0b2c07d80031c6e05240a3404f809e128a001c31b02922cf46488c451942302c67881450206000a11cc03503c60a2c36c867b0b8208e408d84bd079610cc2a685310d81078e14586d90cf60a1c01a81e30f12002418d856c83c70a2c36c867b050e00d40f1831b07fa15b60968a89068b0d242b6834d068a2d222b6cb3d06a634021fec2cb047215b45d0875307fa0ecc0d58e3c83af0eec0eb874e8db30ab42e085470ee50c664c28318828f2cf46488ccd028e32e22b7c56f1ad10c664c784591039078e24a803508c6078a037c06f06311b060178d868d6737e411e82c28cc3313c37e8b0e87ab0e74564435589920f5212fc2871c42097a1a4c3550cc20d1c1a48b4a8cc32d1c1a78d06810b0b543a84035810a0ae401a46078ad20f4438982aa8adb00e45d0433f9012282c48b430998a20d246224085810a0a2c0e042f58e7204540868b10810b02146fc86c10d0a08f43cc821d0b6a16c42db866102420bd438d833f1b46151217ac5730a19021601a82ad0612021402586c10d0a15b436c4085806a0c2415683d30d661a140898729092a0bd406e8b8702460212184c0350c0e1b0436c8e8306121ee236cc6bd199d181e1e986070d8300d4359c5c104af153412b4661855a17043308e7905ad060e0c187f48d0b131c006466f9b022ab416b46078e52388412f833c8307060c4844589898e0db22b6c16f06270c2418944238c1e22ea189cd4114350bd6351842284af125469f4085824232642a2403580ca0ab42e080350c3a021436c85690e35021601a8257010a09641568bb71bf2151c10782f501e6163217ac5931be20bd2042c2ad0f3208f412485b1010a1e8400a833c84af0ab42e080350c3a151c12b82d5097e165212bc2ad0b8200d430e85470b12095c36c859505ae15b457842578b1200d43d882ad0a8e06fc155871b1bda14fc2da8438816b2e1c03b4035845600d46fc831308ee07f45db867b1696324c30382cb05aa33f466c8147198a38dc654866f04ae02d2337c96f122d181e15680351bf20c4c0fe8477176e19ec11e89b314b604b468187fd05fe200a189c03503d107060d98a26806b00d42e0858914e2181c189847703fa08fc0fc821b0ea60b2c16a81c10a921cc408783d316261af46a541c18cf607046548b4b18a630445e28cd919fa2a5405286848b13086c15685888c0f086c156828b0b132c1402380e10d7a02e46e9866f054507e638287568277))) (q (ReplayFast.packedGroup 6 0xc3058039176e03dc0c88123824625b207bc47d0b8200e412b803908fa03dc1298df90bca183c67a813c81ef182c5db843308fa094c01c40d78b7e095a01cc0391bf204e41d9860b06fe11fc47680d7131606dc386866501ee1bb434a822f046a166c06585ed0f12284422a885681ef195450b854705da03da06bc0391bf20ecc305837f092a11fc4768139092206dc386860f07521bb434a8deb045e08d42cd80cb0bda1124212841f07f6128c18880d70fa227bc33581ad0ce5035e70480d718b222dc066880a89471e241e943a98272195427384e105e20bf42cb874f0bda112431784a307521296524845510fd128e5048a050a8e03da248c8ed0272228c53484910dda1a5411a80cd103d124632a84e713320bf4176898888ff00e46fc847d8c16240a228c45b103d0dfe481813906fe283c45e839108b6215a1bfc13911da08a434886e909ce0c044a942298b4608d20f3ca3310ea218c1bf40f78b7e0f4424a873101ee13f4090419b85a60d1201ccbb70bca08a401c82a109a2079c0cd863307672edc370419b89a21e543d583da807317941d982ad00061a1401c8bb70c16254c4b689451232066c40543b3976e1794146860b12da240c4768c8a8337116c0cd43898602139a114c229176e1794305896d12e624643b881a912060ab401c8002835323b41c4403988de1ac403b8091043a08f43a9810f0352188c01c83b30141113631783a884d31e4c5958c6c84532edc2488229176e182c4b68953128a09a440544338c1e294a201c0f318b90ff60b088e687ef03e407443e7844211fc14f43d387a61154228884687a7113443443cb8ce631645608c3304d90dfe068837e87830fd41f7870907810f163c483bb07ea118c1e0cc8f0f76037a1dcc5e50c1e304c51e80c506fd0ede30689028723034c1bfc599185e17b21bac0cf0fe50d160798590866317945b689a282e70ee40b942db8dfe1592051c60b1cae116c051429b958232aa14bc8e90e8227e2051c60f1475024630581ff01222edc051426988b610220ebc8b513ae20f40d7c61708b6165c204418d8812254a09ec60f0c1628f4198845b10fd028e001860b036625b44a289190b96202c15c895308b61024197848c8123024410f818d068a028c0d782ad01fe04f413c8249136639c44b5889912862544475833f060201ec5ba413d92420a5c09e895103ae276c4598981139e09a441d41d792ba20240eb829b05b504f651888731486233409e829b04a10a5e6468605056a0a5c4ed89cf13aa19141808d4c86a3283403d898e868b06344bc43378602264a0f3c6070cf5063605181af031a079a198c60f14761024332418d855a06340d942ed87ca1e520f3c1e7049f182c0ffc80b04fe24620f3c1e70dc2182c24682070bda1c343638953081222f4508825110ad06be0488003024f16dc10e88fa814702442da821f043a1f1400140918122028c0938011003e00744608003055a289c0c68a270b82178c3ed854707ca0bb2093c12701473a1c048c0a3012206bc156818d144d075e44c895d049e25420d7c091024f2304065860b024d063626882ab0f5606ba093c80b12a624644af80eb1619024605188c103ae049c36b82ad000603740638091031a02820ebc0a30006075c513879f1c11078e03d8b6e83af028c07b81b28247146c4bb40a38b82230405181231ce20ab407f81d70d5e1f2c0f141d7855a170435781b28247178c05188c10246170419841bd8c3617b2091c0dd02461e42051c8c11ce206f43cc80ff04f2075c4f181ff00060f9415685930bc617042a380a305db0b8c2a385371b4e16420ffc7cb03c61f2c0f381fe83af23042f18dbf000601dc010846f01ba170438f84170db506f62f185c103ae000c18781bc814716e420186df05da028a0ebc5490996075a198c4cb15ee06f2189c5c114e90bce2a78e4085cf22644a1807b11d50b961bc80a085c738941b485408547086c154870f05450b5e482827f0fed0b0e13f87fc852f28c446689df14862e9c43941af835e1c542c94253841e154c7208002849f0944404423b87da25520e7c1cf0d1107fe3078941025a253c204896882bb05bc0d040919d0e03741fb8e770122048c0ae41ef984a042c58e41e3867e250c47586471131068617981a0816b044c05a41d783ae13d20e7c3c1039d05560aa887c81c3038436e415d8a66057205ec023017a02dc22341d785ca2b620dfc0f30a7d024604885ce80af067402b419b8b9610220c1c54b0ca505ce1e284c281e30c0461d80f08193012402080c8827b27ac43989df05b6290a096c13d1471029e30a812d014d056e7128369025b0084096407781ba031a01ac4d9024600d403a807682b31474289887682ab21e42ae8880806b048c29b852b013600d2096c4d7014503860708a3105f60bfc50a40e185fa0bfc506406d897a01b203fc07f0c7503261ef854b1a4d031e68588fa814f0cec3bb8615013e056a051c547076e14f2048c37f07ed01fe28885150a36293a02dc60d10a500d626b80771a6e15da00acd0b0fb5000e0328003006a0ab400a8df9001603bc02d85e104321704385817300fe274c4fa8401069203a203fc9250e9d016e156800300b60b5c01a80150bc20864077800b1bf2170403f8273029602446be84c9094a1f6a048c0151bf200d42f080030432) (q (ReplayFast.packedGroup 6 0x6f603681ed043209e40778003055a002c0d4818f018e06f200ac5c1043216e40778015001501b60f68279015e01b2137c3bb0db502be2f082191bf2000c156866f04e609bc4fa82c1092a22fa036c1ed04f209f413c81ed04320ab426d8439015e01b213ecdf9055a19bc00584d500060b046878dbf039f11bc0e741a98bbe06a2138c7b11c4107b6106802f0eda07b20cdc2ed033509766ac813484870af4111c3cb0bbe18220f6c20d005e07b448041738a8e05ca0f6c223041a00bc13c81ed101209744a880d10f6e23ac0b084db02f6038c53e87b70a8e090c39882bd091e12fc3ca83ca8487136c2a3824308060dda12ec7b709b612542df85470e62090c1bb817387ca05ca121c5df055618b445241ed844609e43d881ed044508be22f834483db00bc106822f1012254406888eb02c2136c0bd80e312f229f42a381ed12421cc415e84b317c218145f441ed83da0974349859d098a1b34206897105fe0bb4499422f841a00bc44c8809019a12542df88eb02c21874153892103da097434884c50dd225c43e182ed07a20bc43a78120844708340178975041a069a108c60d12a508362ed82ee82cf059c1068d7d07fe362a106c39d04e107fe3fd83010ff9075e0eb87f08303323c1b9407380e2003c03a801900e61e3c3be818117b62f5431e8291059a2f820b8c2251b8d04263bf810902e106fe2a5837907ae0e7a0d7c4711ae502f605e83c482e734bc70440ab8156157c3cd40ed8aa206fc07981ab05ca14f2017c0ed02e6136c007801902fa37e40b984db01da003c00c817d013601c403a8139035e024439e8211005d05ce07684db1b360ab410c82790872136c0768d9b1bf203bc0be8151170e388413c80030016086424a846f0e560e7413682c11a1e02843448173077a15120ebc1610fe506be46b82810fe106a663380b71b15066e09083d081db03b413c87b10e4d03b60cd870b0352066c13c8003035e0cbc07641af85620fcc15d8047035e06f62ef8348835f136c036c2b107e6366400182bb0a9a274c4f183a100da1c7a0d4c19b056209e41f9816b0576011c0638002833709e43d883ee81db17841588219048605ac15d89e313ea03b46c0827283271a642e3805c831b0ddc2688606830b0b0c485412b823e0d02091c28d1595047e0108c40818b05ec01c40a38c1607fc05140af8e1610e2051c1230d7a028c28f851b02461794057811f055e152c24b80d70c06038c062828d1505047e1078bf30ea902be09180a30a96147c08f8755061602bc336411f8146147c28d84db0c16226c08f85e7084a27244ce8a4d0bd228ea08fc51b024604ac28083b31391028e05186bd0245028e08f80a302460abc0c1411f8146047c2f2860f147a0ee422d8a34823f1b8c09140a3830a028c0c68123093216fc305854b0e62048c534854b036e058408f860f0e1a27bc2f6819308920bc43a78e651a0a02be6c480ae831b061460b411f82c2047a0c2c0a30b7e048c24c861d1912003405fc55107c6066a051c0bf030a29a40db860f0e1a33d405185ec830b305c05fc0bf0c160614451899108a20e420c2c1230e7a0f8c24b85510c1606dc3868185031a172c2f68449090106364eb839108b620f20c2c1b70e1a058445a85cb042617b40c285c505da233a05fc0bf054e048c08285a70e7a0f8c24b860b173e0e9c09589bf031a1124326841f098506364db85ed0e1a1b1c2d18d6a817f02fc09183e3092e182c09585a3031a06a44c889d713d228ac43087cd023a0bc40988079199506a611783910eaa116c176887b035220f20c6cb9f105226dc4df845b07da06f205fc1230256048c1f18497001a154430588ab031a1c340d785cb0bda11242618345041a02fc1cf41af915a22bc44f88b10fb208540b0845b0df1063634681b70fae1e2c44f412b86f601f2091c4db0d52048c09581b300060d0c30584248257182c0ff8123000602440c6849508de2274095816b1686031a095c18d092a048c001809108de2274305860f17de044c5c382b911a629a403d81af0546088c0958b90835f210c28388a7047e0b220d2c46f0899063630581a50b9606344a9845b101506964b7824f02460ab42a382830c16075a091c1a5024619920d2c091035e0aac1e8856902f631e40d28db8835f048c13e81af024602440af8331042606143058a168663182c4e841af8246182c4d64123835e0244091817a835f182c198860b081202440d780d702f506be048815f035e254a204c60b012205ec06b85e518262e7c4db84090322269c22b89b68103083c040447d86021032219c4d11ab5109624682ed126909f6479827d1211108e0b0807b17290fbe60b82811cb1024604880391bf2366a05ec46f092a17843a783bb07de0c0c06f801d002e02dc05e8567083f12b4050441d88c621021d9c60b0bca1a8451e40918072108c048803904f20abc1d2811b04921c8a1d4c00f0141024601c82790e461794342823d01210e2e20f87091ca210721bfc54f0c690bde17b8d7884af147413a42538b462a2a117c457072108a603d819d17a103de1098215120900e65db803901ee048e305812283cf0abc1c541af84560c0427386ed0d2a08a207bc60b0072035c07b89451136254c0d7880a81ef182c5db80390a9a03dc157828303cd048e2468123027b15a46ec40f788fa) (ReplayFast.packedGroup 6 0x2e3402f8091005e1a0c0258b9680bf05e45c6805f0f6a03ca02fc0790d062e34017806309b6038402f815f0a52020406c847d0b3a312c27240d993ee03643768695046a08cc00a821313a903662e68569146d020636586cf0dd21a54267407980c600bc261848f0d062e344de89ab136a269403c83ed08fa1b2c37485690b9a270a031c05f005e130c2478683171a018c4e088a9137a26ac4da89a507da0bec03c84bb01b225f203cc6830a51018e341805f02be00bc261848f171a018c294868312a22e34341802f02c6017c0af808113e622e407181bf046a1a4c32e813500f205c43bd4081971a1a0c261848f005e058c0ba805f05f602043678d6b08b221520baca2914260bec4ff416380be00bc261848f0d06058c51488cb13fe034c04086cf081e116443641638d06017c29480810d9e37044a840d982ea393c06c408182be1a5411a8233002a084c48b406381c223345258a3107da034c20686cf0d2a08d411980150426277a02fc02f0986123c3418b8d00be05e40708063119a28544e08a4b14620fb4069840d09761b3c4cb865f1aee02044f5406382f224045c68683005e017c0bc80e106361a0c2bc80e30a5201945f18c09180a301c580816300c505e626185fd0b2a0b54692405f805e328c54e8c9e805f130c01783c30bfa39040f9836f0752017a017c3c3098617f47208b8d04aa05e404881f305be1c0c0508e3505aa0644150802f176a1df20bcc181032a012c0f983c30142064400c8178832b36641b74181898617f4720412591ee09ec3ff403f868600fc66d833d1cce007c07f866081db183441240b980260a4a029cc590ce606ac71e867300a614ec10682bd088a0df416a822280a70a9c33981ad044208341e88195145a02e4076817b0a8e316415e87bd051e005412581250b4e16b429b80530c0609dc0c08c33084e11e473b84930906038c01c8ce50a522f845f68be90eba1aac2534125841a151c29e820d0ad619cc0d58e3d18b103b610680b9145a049410682210dea132c0768170817319cc0d682210dea3164001800b050e03bc72a80b9034108be0bd8ce5154508363de81c0837f005437b8015085a27320d4c00311e2068e3fc801504f6241a0c7c7071251062e233892883030a9c110829b07cd05c62a781710b1a14d41df87c105c20c942a785bd091e117a0b8c4cb0f5636e20b6c003051905a6025830f170d059e0908e6719b60e620b2c16102d102662de809882bb11bc02e415b87be22820a7c441087a053a084c8690c1a2192083c60d12bd02be11c810702222c4204dc5af1cbd02662aa8d10807f397419e402383020cf200dc48f090d005600a8023002e09e401f87bd005e0864156801b08e6274a00dc015004600fc3de802f0006086433c82ad001e017c150809d0136006c00b82790e8619f44e98ba908de0bd43938732807f008c00a801b002e003c13c803f00060ab402f89d308de125418787250e3d00fe00a87bd005f1d6439082810ed9008e0178763002b00fc00a8273004501b6077816f02b6070a01fc015004609e40574015807e09e40118219001606a40c785df00da0d5400a406d84f200fc3ba802f00cd00fe084806d00460264120803f02ee09e410c81650a9e057433780db09aa059c61082cd108905960d98165021201b40118099048200fc13c866f09aa0b041ed82cd064905961068a268213000c01140999bf2008a036c023043209e41e4406792da182c4b5403f80460ab40018219005e09e462f803f08721ec4281896a807f09e413e802380da008c62f82790f62366c5134023805e09e401f878d0d8601b42ab80230e2205d40b685bd09920cd40b2403f805e09e431f86c30046177c0368557099213bc3e9871102ea0abc03385bd01ae11dc07181090132099401f41098aae16f424b8d3e804701b413c81a30aae06fc0b6818b02e204240ad802305be13ba0dfc06d034606f62ab81bc807f00fc69080d90ff1068e01787bd0d8506565608d7d0539056e2de85b3099a056a0c5c2af0cde06520b8c175176d056e2f08d3907ee008a084c5e102e101b66cd806c817b0f7c24b8689037e12c2036c0bd02120cbc08480bd05ca09e40ad82ef194626c44cf804b063a125c3a88555099216f418b830700da356c33382c5031e34aa0adc5bd0f120eec1fa8c8f0865042605e85df05ca09e41778ca3052226c414281a31b220c1205ec10905de09e405e80e30f7a14a447582e5045e0224000889900f6250a084c2e50f7a09e40848a270a9e038c294897911d616f40c582a30112000417982cd05a609b43d784b3097a090c186815b18b90c360fe856285e70bcc0fe847700ca00fc5fa80fd03720a145f3418b8a9e125c1f1818b058f04841cf426d8a9e10d2084c2e50b7a1ef424a82ef0a9e0dfc032822f011223ac13c880912022264066894300f60004163845f073a09b45608e01021108be2de822e85df1ef451342e9861e2d02172c02f0f7a25aa117c55107c6125c11742c98cea389419e82e9090d0b0e2ed8bc68577287450c42a3903a21540718529011219c43f6418b8a9e0f84309830d03162fcc6348df507350a462ef89b119461f4c0258e1283db357c6b541bd811e336c277406d860e0c5c69c402f83da136c0368019001e00bc1068df90c5205f2036c1bd00da07b4139c32f0005)))) (q (q (ReplayFast.packedGroup 6 0x24a43fc86d30f7a241a07fc199004f24d40b88acd1ae6241c00188f111161fe43c9868b0d3a1a44374803d0bde24b449784c50ba60fa401388dd0e6e059427082f10de2190c0a44027959a24d401385bb055e154c21f87af033a24ac14a83ed1236249c24a8730804f009c56680ff0512241a07fca57126200f456680ff124e062c00188f101fe295c498818d125e057c013827918da1a2c49684c50ba60fa408f892707e2068c0d4892b0c861bc463d831e831b2b340d185ee81ff000c478802701fe241c56687f90da6063a07fc2891599009e52c80ff031a009a07fcacd124e0b0c56689270cae24a4001803d111623c448380ff0ff106a626286910d161ba42e984e307e20bc4317892a81ff2efc13d80cd01d61c0407f8bca8347249c0ccc4711599063631f8acc804f222c00188f101a61014566857902be1794483821304661a4c32e818d056602340bd81f709b606a47278bff026a009c57e418d800623c444580d302be084c119868b0d2e2b340d187f917761e344944185831a19ea0b8c60d126105ae2a3856915de06642c741598c5611c4199414f8a52028c3a2413787ca073c6df86ac824b014c051411584b603fa079cbb90f660bec494403d807a1d4401e849704d900f601e854f0b1e3a0c079403d82e2132c2a78daf1d0600f41ca40438082010c004410d8b7a07c2076c8ef11b2058448840c98ca225b205ecce5153102ae0eb880280fb0afc325405b99ca322a00dc01504f200ec11c801b10761c1c2fa8d2503ca17c42eb883d106220ac224882f0b5e16b42e1883707d6016c6a68d4f0c1a126c24f84a10d961b1441c88330d6a1bbc368842f00fa20d428984c504d60d641ad80ab09fd01f624784870a9e0be4308405b85e20bfc17d88351d1220b200dc239007609e400d87ed0e0e17d469281e50be21fbc3f187dd08921f842d785c300b601f43f382ff1a9a126c24f82f90fc901f601d823900361fb413c85f10b5a016c74482f1022a1c1c3f185c303ca1f8469284490fde18346a687eb093e01f41bd87e480b700ec00d827904721fb42fa87dd0be2175c3f487070fc6170c2d685af03ca1f8469284490fde1f7c65282fb0d9618346a686e90fd6126c24f85cd0fca04343f3401b807609e405e80c90e0e17d469281e50be2175c22485af0b5a170c076883f10a2215c4258849024a006c17887c100b5006e01d88490c1a3534429849b093e153c426861100350496427851304e903b606484970d0e032413c85f10b5a349422481e50e0e00ec09280ed042604dc0df881b10ba21941cb815f02c213c443841378192049401d80ed04f207942f88d250892175c2fa8707140604dc306887a826f27f40d4821304ae0e5c0af8cdb0c1a39cc43a40ed807620a40f980ec824b032413c81098bea000a064c0bd047200ec42a86bd00ed02f60648109047200ec13c87b110fa183405e4109819209e43d880c9022a09e42f885c31a4a11242eb81e50bea1c1c733803b070606a4084831b024a04dc435848f059104de092885d045a146443f412587060f34503897b02b2340208ac2790be2175c2fa8707037903261c18239007609e4064881d0e0e17d469281e50be2175c40f8813101e112440885af0b5a170c40c8ca505f61b2c6a6860d0dd2126c24f881b0b9a205440b810d891e153c3088486819301ec1c18239007609e405e860d0192202438385f51a4a07943ff800308921ff440687f2819308e401d827902be202440381e50be202240f485ad0fe6038c0eb8dad0e8e000205ec80b007702f4383803b00ef00543918901071e245a01dc0bd002a09e4156800308d2032405e8707000611a42e0801504f200ec6cc804702d60bd4150832b138e04340fa814f00ed04360928015026e039c086827f05ae06142f58c37121d04364b18951124230dc08e810d022a2c1a01dc707000611a415685c1002a09e43cc823d0b6216d410e836d064e0c2401d836f07ca0f7c0488a2682d700546d240c9848a092410f8d9901f6025205ec0bd0192005411c8125122e257419f89510baa083205ec0c9044609e400a89a100060ab411c846f044236fc0b583d5054200846c480bd067e0b9c12040bd88de02f20b5c279055a000c0868115044211bc3b680211b122bb417380bd8c6202f2010c46f13ca037403b802102d61922111c2390192088c13d89008483229c5bd4223847203241114239802a093a111c015122d0886351872e841b0fac128844f05490496092827f1131049600a8886819300540648887002a09e40f285f5000603243ba85f10b5e349422488ef002a2434489890b1232094436286cf0da2197c3df842b0936083448740c984f207942fa80030be2170c692844904f6221409280c911e9083624784890232099a064c3eb04a203ac152405d88de032402e41f3802a06fc3918826837f125c2a885bb08be1d420cfc0a9033e00ac38b41a1892e02420cac16111bd06061b0812082f3000c2bd412b891604aa0bacdff0065058e547860282530054051882281b3175c2ee84768103223447a80cd0ff901e608182da80c70d4c1e7405f851a2a62017c05f000600ba02fc4c30bfa165401784c30c021a0c0c882d50786355c00b89d30d0900be26185fd00c6017c01783c300f226c409484ee80f3130c2fe8c69171a024424580a080c7) (q (ReplayFast.packedGroup 6 0x10cc1e0403f9506180a000c0bf1a4a0a2c0118001007e114c013805700ba064a02bc0011a4a02fc011803f08a6009c14580570eb2240c0b9818e80af35cc69280bf0002008c01f8453004e196414582f7084e09e402b80b9114e035c011817b04d2022434580c1112622541c3889081831a4c32e868b004603ac066813501e201ec49f80c1127903c647288e7018313143e48c8311c6078c49d40b980ae000405f8023007e114c013862f05e21e0432c82f702e60424306814680af000469280bf004600fc22980270cb20bdc14582791ae6244c0b889110eb6035c0b980ed03d6042201fc00101ae015c0008d25004602fc213828b1ae600fc08080b911de033407885ef05ee068a05ccd731a4a02fc213800100ae00fc0808023051603ac05c8bd3019a0b541688c3101822dec04486a5008a3992060c07b037223cc6118a2102f502e601180eb084e235c06680c0807f00046928023017e0a2c6b981830172009c2f7803e817302e437d84271c3a008c0758c23191e045c32c8137020e23f209bc4271c3a008c07580b90cb2065c6148c8f019604dc27d836918a9060e6b98d25017e0004213828b191e045c065827911de236448880ed046a1a4437481830cb2244c0b282f10e31060e692828b1ae623bc0658279017e0004647811701da08d434886e91222009c66185ef1225045e21385ef05ee0cf202bc0bf1a4a008c6b9888701d6109c08b8e1d00020a2c0c188910c5e015c72d8c2301ae2caa02bc2f7062a015a0c1c1170196349414588851ae6221c01180bf07e20e1424f889a822f1ab400040c1914e2f4a000cd250516008c04080e3017e109c6b98183000223bc075810117a500066b98d25051602fc2138183022e008c04082790002125c34380c1110e09443d686cf120a1a541538235013203b2060c6d3004500066b98d25051602fc2138183022e008c04080e304f22f243d686c50d2e0004443888901d6084c5dd82a717a60acc0604001817e35cc692828b084e060c08b802317921b3c34a865f0102038c13c878b046a24240af8c65000201ec46c83a50212183448c411780462234500890b022e23d20c1cd250516008c04080bf04f235cc2dd8453089e009c446890b11ea1e2c10986910d161a0434b8bbb0566254c30682b50212247401e8d63054e252c2d88191020a0a7446f8229126d030633b80c1053d04de6298e1d182100fe213803e820f0ff44b340f182f62f4c5f380eb01d902fe0788d250f0a008c05f8947020e116449482d512be18345f9895a820f03c424b8d250f0a06bc4ab828b017e038c47b8023128e0344343817b11c205845f340f18f0a03c44ab819912bd03c63c28d25127202fc4a38301051623dc01180d11ae6243413c85bb020e256c2f7854712b21314078851312521e2c34886e902ca064447040f1860203443e680f111c208ec15787ae817f1e140d485ef017e04dc49440bf9a4a1e140d789571ae624340d485ef12b209e4011828b11ee223c066878b0d221ba43b085cd127202fc0c141af807a06a608481078f0a041a0a3c14712e5068e19e8cdb0ef106761e18202831b364c6cc81d483172efc0a9403f81d6114c01f41478046226c4b6879315fe137a08ecdf9137502b62c181088157012c53a40a5838e02b40528af88137125446388c28103020406780d11109015e0018471092a015c01e809b0715015e084860d1135008e57a80230ffa02ac22480570ff6068c3f9819d1006358c2e185d70bb2176c40287ff0fea1314109844b0fa9008e34f8af50156112402b87fb0bde2014011846d023a1ffa011c0ab089217bc0a384950346008a0a3c19d0156112402b8146823b068c0ce8803031a062a055caf50156032c0d186ad163502ae57a801b00ae067440180ab03fe1ff420786cf0d2a068c3f9878b035102ae05586ad15e902ae27b880900ae1fec0d180e3015611c434f81a3033a200c0c685ef100902ae0d180e3033a1c043ea87fb0fe6200c3f880ab1ce201ec5cc846f0832009c17e842280af202c27b88090c1a042408e87f100ae06a63de87f4823b16ec24b82b680af13dc40485bb0c1a04242a884970e621fdc15a87d503461fcc0ce880302c2006c6368d6d0d16046408e869d1002015c14a41a395ea1a7c0d1819d055a0a2c2f887b115d5068e00181a309ee0a2c40441a395ea11bc692419d9016066601e818f8c1a04220c6c18d08ce1ffa0c6c5530319062e2a3818b031b0e0c2e887f309b61c842dd8471092a06bc0b9873101ee009c1c583e90be5062e26d80ab0fe20e0c3f987fd03fe2c6c625816482e31fd4066888680db01b426481c2822b11bc0b8407d8dea01f2017c02f192d0306060811482e30ac44f2403589a200d2053c547014d05661a183188213201c0da818b036a05c411580e3035e2454109810912b61754065827b0f161a2c0ac896107e21a5c0758bbb0da225dc302843082b306d40b880cb0456038c0d7891504f61e2c3458697042604244ad8bbb056611c4647862f02b225dc02482b5044e247a0b8c1710f7a24520b8c8970e0e05c40c5c0ff11fd05c64ad80eb049609ec1098793019a1a2c34986970cba1b345dd82510566253c23882d90c56229c2db8961179604bc1688119023a0a7c48f41098e0e06d207fc28b0211009e566800311e2009c07f892708d6) (ReplayFast.packedGroup 6 0x1d421380490a4e058a016c4c10972007c5378aa3001a2b1c5718d1d00e200b40ce8037833e2aea016c00d14de2b1c5518acf15ce2ba4054802b03ba05041d8806880330064533803714c1007e00f802c807f16f42dd87ca805b00b405680470b7e17041b2803f01c62a2a01fc5bd0b7616fc2e080b8805b02b4023803f0b7a16ec2df85c1005a013405c8a5e805b16f42df85c10316008c088810b068617e42de85bb0b7e16a45438a7b005a0b2c058807f025a38a408084b9091201b4546850f144501fe54285bd0b760cbc2218a8d0c0a01fa058c13910de0cbc08040ad808e0d0c01f800d0bf216f42fd85bf0bee28945378ac7005a02a40568163049a2acc0ed8de50c4e186471680be815b011c1b28ae314de0444011409d82fe05ea036c00d1502092c130806d14fd01362de85bf0b82062a023c027001a16f42fd85f70b820ed403b8a6f158e013403880a900ba05ec08f81b106760ce4213843708762b9c549813f008e1424559809d075a2b741c6853903a102760ed8116808f04fc0068ac7015201342fc85a70b4a17ec2fb8ae90a1a077c1d880470256058c69d8103016101de2de85bb0cf501d62de85bf06be330200fc04b001a16f42fd85bf0bee17040bd811f038a0c8c1c9801e807f04c401f8aca80db076c0c48de4807f00340568abc801b01b401f800d0b7a16ec1bb85690cf500fe006803f0b4e17dc090853c80e30d5c1a68ad480bb2b4c1a78ae2803300b40158a9a801f16f42e08aa300ba04ca006c07705aa003c03a801900e21e8c2fd85ab1756003400a82a11595011e02386b880ef0b5404e85bb0b8201dc565813901a902762dd85bd0b820274672820b0142083c2dd85c100ee16f416a8acb065a1f2a04ec5bb0046170403b85f90b7a17ec2df85f7013a083c16a8acb1532198c4a88bbf01e102762dd85c100ee0b5404e40bd8f1603b202fc5bb0b8201dc5518a9902720a3201fc13105aa017c2fc85bd0bf616ec2df85f70b822b2c09c809d041e198c4a8802301a2038c01f409d8b7a16ec2e0817b0179017e02f809d0416219c4d740d58bf216f42fd85bb0b7e17dc2e080e301a9027604e85bd0b76170433d812281e31a9c068803e80bf02742de85bb0b8205ec0788ce500bd03c62de80f0813b16ec2e0828d0b7a1704107817b0b760272036c13100d904ce2de85bb0b8208ba098c5bb0b8201da073cce514f903560a7803e813b2a64041c05d19c901b616a8aca80b705ec02d406b8252031202ec60b01910086035860f0272005430580d5004201ac307860b0bc21c9c43f808300ba0ab46fc80ef043201b418983f508710176305860f00d621fc02e845b01390176035860f182e04e400a860b10fe008453485ed00ba04dc2818a3b13c22edc3c4828502f1020e035802114d2183c09c80150c160a1c60b80830bda017409b850314762edc3c482851c2d020e30785e508b6117451d857513c2020c062409d947602363c483bb00221d3a010c06b0c1e182c3e8808d00d6183c09c80150c16008404e80d599ee12942f6409d8c1e04e42f28015002e21fc51e845b077100861578139002a182c0018219050e00844fa887f095e04c4524408d855e01ac02981330c1e04e400a860b0bca0b2c469887f0262292400b8a3d08b630dc2f683b901aa0a64073406b8c16027403587a7028e02341608134828f0abc2a98017007a005414386e30072062c07a83e5052e3484260825280d700f404e81390c1601ac2318469000603240bd80e30b462faa035c09d007a00540a380910a8e0314156828300d5051e39e83e30aa22e340278344813b182c04e814701ae081a0a3c0150272182c2f685c912bd047614387b0813b005409c8147007a182c04e85ed0b8617244ca805d023a26ec10c82871c42044c6c5405d82c2017204ec20707a605cc704809d0f0212c20a3c03d0c1629140988874826f03442cc413581ea379c6ec41338c16248a098c5c908aa17b2034c0690c6d04ae0348638822f01a46c741078f120eec00840f99bfa091a078c0a30a0503a6306896481b7116465b40d388ea0002060c471000102fe0a9823f04c502e62948139029d021e094891680df3a0c187806f01b60ba41fc84131a2a085a037c30f00de05bc0bb846f084101be2ff806e80d70ab410c82870bc209c43b240438086021a034c0690c161dba034c76b000211d4001847100d601a405c87830e5a1d243de81310f2d02e60008475000611ac22480b90e760004224846b08ea000c05c871d000211242358475000602e405f86cf0d2a33243de873e817f0004068846b17721d3205cc0b90cb61a3c36480bf01a6102c2d0801b046102fe3f982510f0d02e6035806905d60dd4099405d827200542f689dd0b2e2c0a02bc54706890156007858a803f383c0ea40118022037a00bc3bb003e089400b80df0f1100d629f83810a85007e3c485e1002e1cac00f84cb0a9a0abc1fa85bf0256074c137401f80221d3a00bc78907ea0eac26b84d9043201542a680db0b9e1e9c01a4011880203e4112801f0022005c00e85e1002a015c02e832f06560d8c38380b901c616fc18589e10836046c5df80a100720b042b3827705a231fc0e5861d19ca1f2c64a8c9303de055205ccdf90b8208fc074405d88d2015e200801f0022005c2b883211c8e07ec2df80db0932))) (q (ReplayFast.packedGroup 6 0x1a340af805d00be182c0928d2c80bf0474022405d82be011408e804500b204e4010870d1b9e0c0434686e5024a04f432a89e71bd626a202cc031008b182c05180210e1a1a3400a84db008a04944c18059019237ac4bf4059836601142a380a300421c34372813909b637e4077815f016a15a432a8998808b06cc05184db00b200d66fc80ef0e5205f45c38151055a151c35e8045006901660518139002a008438681b7036619fc37284db02f6032406281a10caa139c1f189c505e2332c0dd82aa80a3121c00640318ab2125c018404d88ea009c235804d05f6284442b86d30f7a2742026c023009a084c3de8918809b01342388952809b006c23a802701b6240a025c0811635001600280aa808f001436d4045800a1aba020c00519dd00fe0028a74806f00140824033800a1872018c0051a7d00b600287308057152c0ae849902b6010423786bb032500a60d5807c804b06544a5401f8a2e009a00cc2f105fa0694013400f85fe009a006c00f0f7a0032009c30110b611f2006c00d12c6004c47c80e9000211ac23880d3004e112400c89d91192287c5208213003600f437582ff147d006601180190da6243a00cc00108e22522009c0ff001f258c006c60b12c9001e0378002800b00146cc8007001e16ec2df85c10a51001e0028dbf0bee00342fd800703aa003c2de85bb0b82039a007c0051b32182c002800d0b7a17ec2fb85c1031a032402f40079b260016002800d0ece00940098027001e00140038357008d003e0098449004e003c533804d14dd003e00780050b7a16fc5794013802600a45364013802600342de85bf003e00a45628ad3063628bc16f808b070629dc1908c6115222a2c00c8aa0803f003c013834f002612d457140138052007c009800f000a0f8c01385bd0b7e0c6c038805c80531304007402587ca001200fc00507ca003a00cc1b900f1004e00780050b4a16a400c801f14da111c009401f8892003c1e380050b7a16ec2df85c106ca009c1f1831b0262299c53280e1051a04e401086b706b9006600780050b7616fc00c8a6d0876082200cc00d14c600142fd85bb0b7e17dc2e08013084e149c52f80b719761a9c52e81d514c206e40ac83e5004d004e2dd85bf07ca07f2007c005000f00343b34005803e006400685bd0b7600b427c80050212001c5318ab5155221640f08da90c3e003c2908ac6801f00342de85bf0b82072402c8a97004a00a45df80e51501001e002802d09f2007c00c800d0b7a17ec2fb85c1001e05ec0d8817f0286001c42c8013155e076c6d98e7e8027003442c85c10bee17ec2de817b02fe050c00981b1177e042427c85f90b7e16144dc802b00b200a407281628057187c3138da90c3239fc10281d9154d001e0848019006100162e080051c1600640a681c5009600942de817b0362007c0068109000e029401885f70bf20e8c2de85bf00562abc56881db02920d0c061402b8b0a2b5402886211b2e00cc53c4007801a2b0c5318a73157e05d40284005805a13e400f8019001a16f42fd85bb0b7e17dc084800f1586298c54b8aa9005605140028ac70362075433d852105ba001c194861f09ba36a455f8187008a0d8404b8323158a0e0c031400f82120064007803194d61614537400f803e042400c800f155e1614559400f805a16ec084800f005613e400c85bd1d0a19a46d48d970c3e37941a1852115be00c40288a2f15a9003e00c8a9f0b0a2a8a002c02d09f2007c00c800d0b7a169c2d285bb0a1a04240078521006e16145358aaf153e21640028e84806f16ec2de867b0212170400685f90bee2a5c6728129018a146c29c8399006e0d84562402d803200342de85bb0f962b1c56f85870211007e00685bd0bf616ec2fb85c1003e1f2c560802d154607340d98ce4805b00342de85fb0bee17040a5809c803f00b400f80190a122b7c574857f021100b600f800d158d007e084800d003e00642c08ac2803f0064084857d0b0a14245704019803e00b4260806900d60064536803f006d0066260802d00d201ac00f800d00322b1454b8abf09ba00de2de85bb0b7e1f2c4b5894b065e2c6200cc02d00d201ac00f8019068616f42dd85bf0152016430f8da900da00dc3e584f907be01d44b5895112860c0454d8e85155501d62f58038806f01b40348343003e01ac00c80a9005a016431386f30b7a16fc01b84f90a120cbc084857d154a2b5c26e855b0a4901b60348343003e01ac00c80a9005a016431386f30c32187c6d484c115422b4c26e806d15b601d403b807f0afa2b9429c819f157101fe2de85bb14a2024c09c8d09157101de1a184f90a12148c2be8ae480eb007c2608aa1005a16f42dd8ab10f9613e4742406d805a0a842d385f706e20d9a035c35f00d301dc016404d86960d3c536403f94c213745334037807e00b601683d9009900b6537804d068600b400f800d158e2a8c70f803680632a8c0068ac70b7a17ec2dd85f70b82075453c8ce500d60e0c018404d898229bc0238ae2805b1304016801f14de2b8c0238a25065e2a8c015800d158e02a41a180590c4a1b543108d970bf217ec2fb83df009a01a40b1840702220244230406989720e745738429152501362fc85fb0bee149c0b1811b1546003456385bd0bf616fc2fb81d514f206e401883371319011e1da85f90bf617dc01380711c22) (q (ReplayFast.packedGroup 6 0x140bd80bd17c5003e0018009001a002c084803d12960e0c144800702d62534069809d06360524022817b001e3242005c00b00120842007c00500120092005c00300020014003860d0016034c0268031002203240bd800f014a25b2008c00300020034003860d000a01340118707051209e404c82a701ee318c4af400f800e00240718bea801b000c06980030eea000c2f885d9000e0024005801b01c6009a002c00301a600240078005063600f400640058006004414480070012038c002800b0fe623dc00988ef01d604045e74011800e0024071800b003600445fb8013801e001c0048dbc8023000c002877519b5003e001800f001a15440028497006e012c3ba8166801f034c001400d8212001c1db40098182000a003c0ff0005001638380038006069c004800703360422001c011000a0024003879d000a00240038003011e336c279400380060024003899f067900160e0800300ce025c004840503ce0014006837700c6361c02f805b003632fc34886e900320592006c0030012079c041809700ce131427086ed0d2a018c0058016800b00240f38053014e00240f380530006002c015817280070024003800300de00146fc80ef002200b43948b870382001c2a382e2800b00440018009000e00342f1800f00de0ab400a8005082a00cc0e0400f80260ab41238009000e00342f1800f01ba004c2c48015082e011a00ac009000606940e04013800600242c48126801f00240018589003a026a006c00305da0702004c1c1003e00f40e0809d001a020c0338015001201b402e8063001601f4285801308d2003a00fc01500ba00340e0809d089200f4005807d0027018c004806d042a019c0418013046604ec3498b8d0cba35dc0434015801a070404e805d00d200f4005808300420fac031807d08160e5c36782130d2a005411a400d801a070404e801f000611a41f2803d055a10e410f8219005203ec703401f8382002c156805d005e008c00f8077007201a2017c05f0382027401e8034801b01740e0802f004609e4005803b00d203ac006403b850e017a01cc44f03da0eba017c09d00060a1c23483e5005200ba016c25f1bf100862278022803f01240194011813a0702004c1c10012154401c40098382014c0088009027600f46c3800b00ce001c0b0801f042601e4180809e803f019c0b0800b000e004c119805901220972009c3010466312c34986cd002500460e08063007a0024154821b000e10e40878e530226217a003c467002200ec00f80070309007e0168021055e208400f4021805a119c00880070041007e008803b083900463c4803d0076000c233800707ea1d3c1dd80df02da02ec0868097003e0042016c2b9005900ee016800700760a9c032403b980205ca016c4670381005e00d8234800f005c3a78007020d005e2f0801707ea023401680dd007e37e2016c5e1002e0fd410c800308ca127400280f88043006c146802080531a1402780568013002403e400d9772113c32740098016014c02482a7008200cc01685490076000c3428061178206b404d8533043600a402a806b03f2343c021800d02be00244f18987027602040ab400d8016014c02482a7008200cc01685490076086c014868500c20a7c5e081191c6e14cc296853100a20034050405180ce012400580510b5e04bc286865b012e1f2c373406b8092021c3a540618016014c02482a7008200cc01685490076086c01486850596015610d8003009200b415384390142343c0068be48077008c01d828d02f6020c5ef8e71172608dc03d8092805701d402a8072804f2ffc0138cdb17ed009e0138e6717f5002e01580d30016017401580d30046033c03e404b859e1d42015c00b0006012a005c0cb0f12008c030800b0cda11bc39783fb01fa2f0c04a400b8182008c0058061007602740158089007a000c041817b01162e4a030c06b001500ae005809d01961e2424a802b0aa20f8c163400b80c2030406587890006002c156866d08de1214080822100462f0c12c80710ae61f2c051407185aa0b4416584950196018400182590cda0c44181846f0e5e031c08a8d330b66052c0b482011a1e0284679854480c3030403f8061004501ae1688065892a00ca030c60d00e20334035401f803e0422008c023003601841b58b31098233ac08884b917fe39240fa80030021018600d8ce900ca2cc40548ceb08c6336c5238061166206046768ce7097a02ac2088419004601445ff847b020631bc7148c38815711dc06c85f0804f0d1c01340a986a6009a052c51d004d0036255800c810f12a40064049891e003200ac015010d004602480108147032c057409b88de026a04fcc4b1b821394367859f18b502762a982af0f4e083c07a8dd90ea2315c1ee8bd880b70174015813a8043008402d4097804225c2049c021057502460108350811700841734073804201ca040c021067d01fe01080b280fb008444c40798042275203bc02112f101d601087a880e300844e5406d80422482035c02111a901a6010895c80c70084480405f8042245a02ec02112a1016601088c4808b144c0134029813e00a201cc4970059008601086e1007a06ca010c021002a028a010c02101ae0112010c0a300ba008438686e50272016401c838902be024201cc03900b2199202ec7c70073016401c80210e1a) (ReplayFast.packedGroup 2 0x60004006800b0212008c144800500121c1c003893712121b4c49c4007810a0032000c003000a008c00780d10706002c084803d00021124004870701a60c6c0a480f30d9e1a5404e8003001a001c00480e30016042401e828904f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23670 : (runProg 6 (evenMask 217) (s23670,get4 s23670 0) p23670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h96 h99 h112 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u96 (R u80 Z794 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z800 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z804 80) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u48 := (R u112 Z2454 112)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23670 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1177,Z5696,Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z7139,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3209 126)⟩,⟨⟨Z270,(R (R Z4903 u76 76) u127 127),Z270,Z270⟩,⟨Z1410,Z6126,Z1410,Z1410⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7510 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3531⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R Z5086 u20 20) u84 84),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1729,Z6740,Z1729,Z1729⟩,⟨(R u99 Z2651 99),(R Z7810 u116 116),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3833⟩,⟨⟨Z915,Z5220,Z915,Z915⟩,⟨Z1919,Z6919,Z1919,Z1919⟩,(R u64 Z2895 64),Z4256⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4790 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1274 121),Z5755,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2186,Z7209,Z2186,Z2186⟩,Z3352⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79),(R Z4927 u78 78),(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79),(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79)⟩,⟨(R Z1497 u125 125),Z6386,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2420,(R Z7610 u116 116),Z2420,Z2420⟩,Z3595⟩,⟨⟨Z620,(R (R Z5113 u20 20) u84 84),Z620,Z620⟩,⟨Z1762,Z6818,Z1762,Z1762⟩,Z2683,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1047 u53 53),Z5321,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1975,Z6976,Z1975,Z1975⟩,(R u57 Z2947 57),Z4359⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4839 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1331,Z5793,Z1331,Z1331⟩,⟨(R u99 Z2232 99),Z7267,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3413⟩,⟨⟨(R u65 Z427 65),(R Z5015 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1584 96),Z6510,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u112 (R u80 Z2498 80) 112),(R Z7676 u116 116),(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,Z3691⟩,⟨⟨(R u7 Z725 7),(R (R Z5145 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6870,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R (R u117 Z2769 117) u125 125),(R Z4064 u78 78)⟩,⟨⟨Z1108,Z5406,Z1108,Z1108⟩,⟨(R u99 (R u71 Z2021 71) 99),Z7023,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u126 (R u121 Z2998 121) 126),Z4592⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z4867 u76 76) u127 127),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1375,Z5974,Z1375,Z1375⟩,⟨(R Z2268 u48 48),Z7326,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3489⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z5064 u20 20) u84 84),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u65 Z1692 65),Z6686,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7746 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3763⟩,⟨⟨Z882,(R (R Z5169 u20 20) u84 84),Z882,Z882⟩,⟨(R u99 Z1846 99),Z6895,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R Z2848 u53 53),(R (R Z4156 u20 20) u84 84)⟩,⟨⟨(R u7 Z1141 7),(R Z5502 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2068,Z7086,Z2068,Z2068⟩,(R u121 Z3060 121),(R (R Z4741 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5706 u127 127),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7149,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R Z3237 u61 61)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R (R Z4907 u20 20) u78 78) u84 84),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u96 Z1427 96),Z6146,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2344 u125 125),Z7525,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3550⟩,⟨⟨Z554,(R (R Z5091 u20 20) u84 84),Z554,Z554⟩,⟨Z1746,Z6754,Z1746,Z1746⟩,(R u99 Z2658 99),Z3841⟩,⟨⟨(R Z942 u20 20),(R Z5257 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1931,Z6923,Z1931,Z1931⟩,Z2914,Z4280⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4798 u76 76) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1280 121),Z5766,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z7223,Z2196,Z2196⟩,Z3359⟩,⟨⟨(R u7 Z340 7),(R Z4950 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1533 126),Z6406,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u112 Z2428 112),(R Z7628 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3610⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5129 u20 20) u84 84),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u99 Z1794 99),Z6840,(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R Z2692 u20 20),(R Z3996 u76 76)⟩,⟨⟨Z1060,Z5368,Z1060,Z1060⟩,⟨(R u7 Z1986 7),Z6987,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2952 121),Z4416⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4849 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1340,(R Z5815 u127 127),Z1340,Z1340⟩,⟨Z2242,Z7279,Z2242,Z2242⟩,Z3427⟩,⟨⟨Z436,(R Z5021 u78 78),Z436,Z436⟩,⟨(R u96 Z1637 96),Z6546,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2535 121),Z7699,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3710⟩,⟨⟨(R u1 Z823 1),(R (R Z5149 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R Z6876 u116 116),Z1831,Z1831⟩,(R u126 (R u117 Z2803 117) 126),(R Z4083 u78 78)⟩,⟨⟨Z1119,(R Z5416 u127 127),Z1119,Z1119⟩,⟨Z2033,Z7041,Z2033,Z2033⟩,(R u57 Z3021 57),(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4875 u76 76) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1386,Z6006,Z1386,Z1386⟩,⟨(R u112 Z2273 112),Z7347,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3500⟩,⟨⟨Z493,(R (R Z5070 u20 20) u84 84),Z493,Z493⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6710 u116 116),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2593,(R Z7761 u116 116),Z2593,Z2593⟩,Z3780⟩,⟨⟨(R Z888 u20 20),(R (R Z5180 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u99 Z1853 99),(R Z6899 u116 116),(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u117 Z2852 117),(R (R Z4180 u20 20) u84 84)⟩,⟨⟨(R u7 Z1148 7),(R Z5550 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z7092,Z2083,Z2083⟩,(R u64 Z3089 64),(R (R Z4746 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4774 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5724 u127 127),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2164,(R Z7168 u116 116),Z2164,Z2164⟩,Z3317⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4913 u20 20) u78 78) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1461,Z6218,Z1461,Z1461⟩,⟨(R u126 Z2380 126),(R Z7544 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3568⟩,⟨⟨Z561,(R (R Z5096 u20 20) u84 84),Z561,Z561⟩,⟨Z1753,(R Z6762 u116 116),Z1753,Z1753⟩,Z2668,Z3863⟩,⟨⟨Z961,(R Z5276 u127 127),Z961,Z961⟩,⟨Z1961,(R Z6930 u116 116),Z1961,Z1961⟩,(R Z2928 u128 128),(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4804 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5777,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2215 u35 35),Z7244,(R Z2215 u35 35),(R Z2215 u35 35)⟩,Z3378⟩,⟨⟨(R u1 Z389 1),(R Z4958 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1544 126),Z6434,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2453 u79 79) u127 127),Z7646,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3627⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5135 u20 20) u84 84),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u99 Z1802 99),(R Z6846 u116 116),(R u99 Z1802 99),(R u99 Z1802 99)⟩,(R u117 Z2752 117),(R Z4020 u76 76)⟩,⟨⟨Z1076,Z5376,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6995,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2957 121),Z4520⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4854 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1347,Z5860,Z1347,Z1347⟩,⟨Z2250,(R Z7285 u116 116),Z2250,Z2250⟩,Z3441⟩,⟨⟨Z456,(R Z5054 u78 78),Z456,Z456⟩,⟨(R u96 (R u80 Z1644 80) 96),Z6610,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7719,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3716⟩,⟨⟨(R u65 Z847 65),(R (R Z5155 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,Z6885,Z1835,Z1835⟩,(R u126 Z2812 126),(R Z4100 u78 78)⟩,⟨⟨Z1126,(R Z5463 u127 127),Z1126,Z1126⟩,⟨Z2053,Z7047,Z2053,Z2053⟩,(R u57 Z3032 57),(R Z4728 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4891 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1390,Z6030,Z1390,Z1390⟩,⟨(R u112 Z2280 112),Z7364,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3506⟩,⟨⟨Z515,(R (R Z5076 u20 20) u84 84),Z515,Z515⟩,⟨Z1712,Z6719,Z1712,Z1712⟩,⟨(R Z2608 u116 116),(R Z7774 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3795⟩,⟨⟨Z907,(R (R Z5185 u20 20) u84 84),Z907,Z907⟩,⟨Z1871,Z6905,Z1871,Z1871⟩,Z2858,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩,⟨⟨(R u71 Z1163 71),Z5660,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z7112,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3119 u116 116) u128 128),(R (R (R Z4751 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4779 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1265 121),Z5750,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2177,Z7183,Z2177,Z2177⟩,Z3326⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1485,Z6362,Z1485,Z1485⟩,⟨(R u126 Z2391 126),Z7582,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3579⟩,⟨⟨Z599,(R (R (R Z5101 u20 20) u84 84) u127 127),Z599,Z599⟩,⟨Z1758,Z6795,Z1758,Z1758⟩,Z2674,Z3880⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5306 u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1971,Z6955,Z1971,Z1971⟩,(R u57 Z2940 57),Z4332⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4810 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1317,Z5786,Z1317,Z1317⟩,⟨(R u99 Z2223 99),(R Z7255 u116 116),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3386⟩,⟨⟨(R u65 Z418 65),(R Z5000 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1578 u32 32),Z6478,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u112 (R u80 Z2489 80) 112),(R Z7665 u116 116),(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,Z3663⟩,⟨⟨(R u7 Z719 7),(R (R Z5139 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6858,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u117 Z2761 117),(R Z4056 u78 78)⟩,⟨⟨Z1088,Z5388,Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z7003,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R u121 Z2964 121) u125 125),Z4556⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4859 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1364,(R Z5868 u127 127),Z1364,Z1364⟩,⟨Z2257,Z7309,Z2257,Z2257⟩,Z3451⟩,⟨⟨Z464,(R (R Z5058 u20 20) u84 84),Z464,Z464⟩,⟨Z1659,Z6654,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7728 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3739⟩,⟨⟨(R u65 Z854 65),(R (R Z5160 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1839 u35 35),Z6890,(R Z1839 u35 35),(R Z1839 u35 35)⟩,(R u126 Z2818 126),(R (R Z4128 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),Z5473,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u112 Z2061 112),Z7062,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u121 Z3047 121),(R (R Z4736 u76 76) u78 78)⟩⟩,⟨⟨⟨Z247,(R Z4896 u76 76),Z247,Z247⟩,⟨Z1394,(R Z6094 u116 116),Z1394,Z1394⟩,⟨Z2295,Z7384,Z2295,Z2295⟩,Z3522⟩,⟨⟨Z535,(R (R Z5080 u20 20) u84 84),Z535,Z535⟩,⟨Z1720,Z6726,Z1720,Z1720⟩,⟨Z2613,(R Z7785 u116 116),Z2613,Z2613⟩,Z3823⟩,⟨⟨(R Z911 u84 84),(R (R (R Z5192 u20 20) u84 84) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u117 Z1900 117),Z6912,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2878,Z4220⟩,⟨⟨(R u71 Z1171 71),(R Z5671 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z7131,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3205 126),(R (R (R Z4756 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1182,Z5700,Z1182,Z1182⟩,⟨Z2131,Z7141,Z2131,Z2131⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z4904 u20 20) u78 78) u84 84),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1415 u20 20) u32 32),Z6130,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2325,Z7516,Z2325,Z2325⟩,Z3545⟩,⟨⟨Z548,(R (R (R Z5087 u20 20) u84 84) u127 127),Z548,Z548⟩,⟨Z1740,Z6742,Z1740,Z1740⟩,⟨Z2652,(R Z7813 u116 116),Z2652,Z2652⟩,Z3837⟩,⟨⟨(R Z916 u84 84),(R Z5234 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1924,Z6920,Z1924,Z1924⟩,(R u64 Z2896 64),Z4275⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4793 u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u121 Z1276 121),Z5758,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,Z7211,Z2187,Z2187⟩,Z3353⟩,⟨⟨(R u7 Z335 7),(R (R Z4936 u78 78) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1498 u125 125),(R Z6394 u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2423 u48 48),Z7618,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3606⟩,⟨⟨Z621,(R (R (R Z5114 u20 20) u84 84) u127 127),Z621,Z621⟩,⟨Z1763,Z6823,Z1763,Z1763⟩,(R Z2689 u20 20),(R Z3984 u76 76)⟩,⟨⟨(R Z1049 u53 53),(R Z5326 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1976,Z6978,Z1976,Z1976⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4364⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4840 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1336,Z5805,Z1336,Z1336⟩,⟨(R u99 Z2233 99),Z7268,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3415⟩,⟨⟨(R u65 Z428 65),(R Z5018 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1605 u79 79) u127 127),Z6514,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R u112 Z2501 112) u128 128),Z7677,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3696⟩,⟨⟨Z811,(R (R Z5146 u20 20) u84 84),Z811,Z811⟩,⟨Z1818,Z6871,Z1818,Z1818⟩,(R (R u117 Z2770 117) u125 125),(R Z4068 u78 78)⟩,⟨⟨Z1114,Z5410,Z1114,Z1114⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z7025 u116 116),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3018,(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4870 u76 76),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1379,Z5986,Z1379,Z1379⟩,⟨(R u112 Z2269 112),Z7329,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3491⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R (R Z5065 u20 20) u84 84),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R u65 Z1694 65),(R Z6694 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2584 u58 58),Z7754,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3775⟩,⟨⟨Z884,(R (R Z5170 u20 20) u84 84),Z884,Z884⟩,⟨(R u99 Z1848 99),Z6896,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R Z2849 u53 53),(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R u7 Z1143 7),(R Z5507 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u112 Z2070 112),Z7087,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3069 u127 127),(R (R Z4742 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z1210 96),(R Z5707 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7150 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4909 u20 20) u78 78) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u96 Z1433 96),Z6154,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2345 u125 125),(R Z7529 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3563⟩,⟨⟨Z555,(R (R Z5092 u20 20) u84 84),Z555,Z555⟩,⟨Z1749,Z6756,Z1749,Z1749⟩,(R u99 Z2659 99),Z3854⟩,⟨⟨Z943,(R Z5267 u127 127),Z943,Z943⟩,⟨Z1937,Z6924,Z1937,Z1937⟩,Z2920,Z4284⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4801 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1288,(R Z5767 u127 127),Z1288,Z1288⟩,⟨(R Z2210 u35 35),Z7227,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3372⟩,⟨⟨(R u7 Z341 7),(R (R Z4951 u78 78) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1535 126),Z6418,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u112 Z2429 112),Z7637,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3611⟩,⟨⟨(R Z651 u79 79),(R (R Z5130 u20 20) u84 84),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u99 Z1796 99),Z6842,(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u117 Z2746 117),(R Z4008 u76 76)⟩,⟨⟨(R u117 Z1064 117),Z5371,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1987 7),Z6988,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2953 121),(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4850 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,Z5826,Z1341,Z1341⟩,⟨Z2244,Z7280,Z2244,Z2244⟩,Z3428⟩,⟨⟨Z440,(R Z5034 u78 78),Z440,Z440⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z6562 u116 116),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7706,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3712⟩,⟨⟨(R u65 Z840 65),(R (R Z5151 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,(R Z6879 u116 116),Z1832,Z1832⟩,(R u126 (R u117 Z2806 117) 126),(R Z4084 u78 78)⟩,⟨⟨Z1123,(R Z5417 u127 127),Z1123,Z1123⟩,⟨Z2036,Z7043,Z2036,Z2036⟩,(R u57 Z3022 57),Z4688⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4880 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1387,Z6010,Z1387,Z1387⟩,⟨(R u112 Z2274 112),Z7356,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3501⟩,⟨⟨Z503,(R (R Z5071 u20 20) u84 84),Z503,Z503⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6713,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2596,(R Z7764 u116 116),Z2596,Z2596⟩,Z3782⟩,⟨⟨Z895,(R (R Z5181 u20 20) u84 84),Z895,Z895⟩,⟨Z1857,Z6900,Z1857,Z1857⟩,(R u117 Z2854 117),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u7 Z1149 7),Z5575,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z7093 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3091,(R (R Z4748 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4775 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1239 57),Z5730,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2166,Z7179,Z2166,Z2166⟩,Z3319⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4915 u20 20) u78 78) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1464,(R Z6226 u116 116),Z1464,Z1464⟩,⟨(R u126 Z2382 126),(R Z7562 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3569⟩,⟨⟨Z562,(R (R Z5097 u20 20) u84 84),Z562,Z562⟩,⟨Z1754,Z6773,Z1754,Z1754⟩,Z2669,Z3866⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5279,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1963,Z6949,Z1963,Z1963⟩,(R (R Z2929 u116 116) u128 128),Z4316⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4805 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5778 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u99 Z2217 99),Z7249,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3382⟩,⟨⟨(R u1 Z392 1),(R Z4964 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,(R Z6442 u116 116),Z1553,Z1553⟩,⟨(R u112 (R u80 Z2484 80) 112),(R Z7650 u116 116),(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,Z3653⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5136 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u99 Z1803 99),Z6850,(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R u117 Z2755 117),(R Z4044 u76 76)⟩,⟨⟨Z1077,Z5379,Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z6996,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2961 121),Z4524⟩⟩,⟨⟨⟨Z141,(R Z4856 u76 76),Z141,Z141⟩,⟨Z1349,(R Z5861 u127 127),Z1349,Z1349⟩,⟨Z2251,(R Z7288 u116 116),Z2251,Z2251⟩,Z3443⟩,⟨⟨Z459,(R (R Z5055 u78 78) u127 127),Z459,Z459⟩,⟨(R u96 (R u80 Z1646 80) 96),Z6614,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u121 Z2547 121),Z7720,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3718⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,Z6887,Z1836,Z1836⟩,(R u126 Z2813 126),(R Z4116 u78 78)⟩,⟨⟨Z1127,Z5464,Z1127,Z1127⟩,⟨(R Z2055 u48 48),Z7049,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u57 Z3033 57),(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4892 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1391,Z6058,Z1391,Z1391⟩,⟨Z2282,Z7367,Z2282,Z2282⟩,Z3517⟩,⟨⟨Z517,(R (R Z5077 u20 20) u84 84),Z517,Z517⟩,⟨Z1713,Z6720,Z1713,Z1713⟩,⟨(R Z2610 u116 116),Z7782,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3799⟩,⟨⟨Z908,(R (R (R Z5186 u20 20) u84 84) u127 127),Z908,Z908⟩,⟨(R Z1894 u53 53),Z6906,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u117 Z2863 117),Z4192⟩,⟨⟨(R u71 Z1165 71),Z5661,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2100 57),Z7122,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z3120 u128 128),(R (R (R Z4752 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4781 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1268 121),(R Z5751 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2180,Z7185,Z2180,Z2180⟩,Z3337⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z4920 u20 20) u78 78) u84 84) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1487,Z6370,Z1487,Z1487⟩,⟨Z2401,Z7591,Z2401,Z2401⟩,Z3585⟩,⟨⟨Z602,(R (R Z5103 u20 20) u84 84),Z602,Z602⟩,⟨Z1759,Z6800,Z1759,Z1759⟩,Z2677,Z3881⟩,⟨⟨(R Z969 u67 67),Z5310,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1972,(R Z6957 u116 116),Z1972,Z1972⟩,(R u57 Z2941 57),Z4336⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4811 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1322,(R Z5787 u127 127),Z1322,Z1322⟩,⟨(R u99 Z2224 99),Z7259,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3388⟩,⟨⟨(R u65 Z421 65),(R (R Z5001 u78 78) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1579,(R Z6486 u116 116),Z1579,Z1579⟩,⟨(R u112 Z2491 112),Z7673,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3670⟩,⟨⟨(R u7 Z720 7),(R (R Z5140 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6859,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u117 Z2764 117),(R Z4059 u78 78)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5389 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z7010,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 (R u121 Z2992 121) 126),Z4560⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4862 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1370,(R Z5872 u127 127),Z1370,Z1370⟩,⟨Z2258,Z7310,Z2258,Z2258⟩,Z3454⟩,⟨⟨Z476,(R (R Z5059 u20 20) u84 84),Z476,Z476⟩,⟨(R u1 Z1666 1),Z6658,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z7735,Z2560,Z2560⟩,Z3754⟩,⟨⟨(R u65 Z856 65),(R (R Z5162 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1842 u35 35),Z6891,(R Z1842 u35 35),(R Z1842 u35 35)⟩,Z2825,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),Z5479,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2062,Z7083,Z2062,Z2062⟩,(R u121 Z3048 121),(R (R Z4737 u76 76) u78 78)⟩⟩,⟨⟨⟨Z267,(R (R Z4897 u76 76) u127 127),Z267,Z267⟩,⟨Z1397,Z6102,Z1397,Z1397⟩,⟨Z2310,Z7495,Z2310,Z2310⟩,Z3524⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z5082 u20 20) u84 84),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1723,Z6731,Z1723,Z1723⟩,⟨Z2620,Z7786,Z2620,Z2620⟩,Z3824⟩,⟨⟨(R Z912 u84 84),Z5198,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u117 Z1905 117),Z6913,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2884,Z4224⟩,⟨⟨(R u71 Z1172 71),Z5678,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z7132,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3206 126),(R (R (R Z4757 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5701 u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2136,Z7147,Z2136,Z2136⟩,(R u64 Z3221 64)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R Z4905 u20 20) u78 78) u84 84),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R Z1419 u20 20) u32 32),Z6134,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2334,Z7518,Z2334,Z2334⟩,Z3546⟩,⟨⟨Z549,(R (R Z5088 u20 20) u84 84),Z549,Z549⟩,⟨Z1741,Z6744,Z1741,Z1741⟩,⟨(R u99 Z2655 99),Z7833,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3839⟩,⟨⟨(R Z938 u20 20),Z5248,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1925,Z6921,Z1925,Z1925⟩,Z2897,Z4276⟩⟩,⟨⟨⟨Z35,(R Z4796 u76 76),Z35,Z35⟩,⟨(R u121 Z1277 121),Z5759,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2188,(R Z7213 u116 116),Z2188,Z2188⟩,Z3355⟩,⟨⟨(R u7 Z337 7),(R Z4946 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1499 u125 125),Z6398,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2426 u48 48),Z7619,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3608⟩,⟨⟨Z625,(R (R Z5127 u20 20) u84 84),Z625,Z625⟩,⟨Z1764,Z6833,Z1764,Z1764⟩,(R Z2690 u20 20),(R Z3988 u76 76)⟩,⟨⟨(R u117 Z1053 117),Z5361,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,(R Z6980 u116 116),Z1977,Z1977⟩,(R u121 Z2949 121),(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4847 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1337,(R Z5806 u127 127),Z1337,Z1337⟩,⟨(R u99 Z2235 99),(R Z7270 u116 116),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3422⟩,⟨⟨(R u65 Z430 65),(R Z5019 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1634 96),Z6518,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u57 Z2509 57),(R Z7683 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3707⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,(R Z6872 u116 116),Z1829,Z1829⟩,(R (R u117 Z2771 117) u125 125),(R Z4076 u78 78)⟩,⟨⟨Z1116,(R Z5411 u127 127),Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R Z7032 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3019 57),Z4640⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z4873 u76 76),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1381,Z5990,Z1381,Z1381⟩,⟨Z2270,Z7333,Z2270,Z2270⟩,Z3495⟩,⟨⟨(R Z490 u76 76),(R (R Z5067 u20 20) u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u65 Z1695 65),Z6698,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7755,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5171 u20 20) u84 84) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 Z1849 99),Z6897,(R u99 Z1849 99),(R u99 Z1849 99)⟩,Z2850,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u7 Z1145 7),Z5530,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u112 Z2073 112),Z7089,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3071,(R (R Z4743 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4768 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z1217 96),Z5715,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7158,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4911 u20 20) u78 78) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6158,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2346 u125 125),Z7533,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3564⟩,⟨⟨Z556,(R (R Z5093 u20 20) u84 84),Z556,Z556⟩,⟨Z1750,Z6758,Z1750,Z1750⟩,(R Z2661 u116 116),Z3859⟩,⟨⟨Z956,Z5268,Z956,Z956⟩,⟨Z1954,Z6926,Z1954,Z1954⟩,(R (R Z2925 u116 116) u128 128),Z4304⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4802 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1302,Z5774,Z1302,Z1302⟩,⟨Z2212,Z7232,Z2212,Z2212⟩,Z3373⟩,⟨⟨(R u7 Z344 7),(R Z4952 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6426,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u112 Z2432 112),Z7639,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3613⟩,⟨⟨Z657,(R (R Z5132 u20 20) u84 84),Z657,Z657⟩,⟨(R u99 Z1797 99),Z6843,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u117 Z2749 117),(R Z4011 u76 76)⟩,⟨⟨(R u117 Z1067 117),(R Z5372 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1992 7),(R Z6990 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2955 121),Z4472⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4851 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1343,(R Z5836 u127 127),Z1343,Z1343⟩,⟨Z2245,(R Z7281 u116 116),Z2245,Z2245⟩,Z3433⟩,⟨⟨Z452,(R Z5045 u78 78),Z452,Z452⟩,⟨(R u96 (R u80 Z1640 80) 96),Z6578,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u121 Z2541 121),(R Z7710 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3713⟩,⟨⟨(R u65 Z843 65),(R (R Z5152 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,(R Z6881 u116 116),Z1833,Z1833⟩,(R u126 (R u117 Z2807 117) 126),(R Z4087 u78 78)⟩,⟨⟨Z1124,Z5452,Z1124,Z1124⟩,⟨Z2042,Z7044,Z2042,Z2042⟩,(R u57 Z3030 57),Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4881 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1388,Z6014,Z1388,Z1388⟩,⟨Z2276,Z7359,Z2276,Z2276⟩,Z3503⟩,⟨⟨Z512,(R (R (R Z5072 u20 20) u84 84) u127 127),Z512,Z512⟩,⟨(R u65 Z1703 65),Z6714,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2605,(R Z7766 u116 116),Z2605,Z2605⟩,Z3783⟩,⟨⟨Z897,(R (R (R Z5182 u20 20) u84 84) u127 127),Z897,Z897⟩,⟨Z1859,Z6901,Z1859,Z1859⟩,(R u117 Z2855 117),(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u71 Z1158 71),(R Z5580 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z7094,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3095 u58 58),(R (R Z4749 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4776 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1242 57),Z5741,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2167,Z7180,Z2167,Z2167⟩,Z3321⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4916 u20 20) u78 78) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6270,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7566 u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3570⟩,⟨⟨Z566,(R (R Z5099 u20 20) u84 84),Z566,Z566⟩,⟨Z1755,(R Z6777 u116 116),Z1755,Z1755⟩,Z2671,Z3868⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5284 u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1965,Z6951,Z1965,Z1965⟩,(R (R Z2930 u116 116) u128 128),Z4328⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4807 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5780,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2219,Z7251,Z2219,Z2219⟩,Z3384⟩,⟨⟨(R u1 Z398 1),(R (R Z4965 u78 78) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1566,Z6450,Z1566,Z1566⟩,⟨(R u112 Z2485 112),Z7654,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3656⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z5137 u20 20) u84 84) u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u99 Z1805 99),(R Z6854 u116 116),(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u117 Z2757 117),(R (R Z4048 u76 76) u127 127)⟩,⟨⟨Z1079,Z5380,Z1079,Z1079⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6999 u116 116),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u121 Z2962 121),Z4548⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4857 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1350,(R Z5862 u127 127),Z1350,Z1350⟩,⟨Z2252,Z7289,Z2252,Z2252⟩,Z3446⟩,⟨⟨Z461,(R (R Z5056 u78 78) u127 127),Z461,Z461⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z6622 u116 116),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u121 Z2548 121),(R Z7721 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3729⟩,⟨⟨(R u65 Z851 65),(R (R Z5157 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,Z6888,Z1837,Z1837⟩,(R u126 Z2815 126),(R (R Z4120 u78 78) u127 127)⟩,⟨⟨Z1128,Z5471,Z1128,Z1128⟩,⟨Z2057,Z7054,Z2057,Z2057⟩,(R u57 Z3034 57),(R (R (R (R Z4733 u20 20) u76 76) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4893 u76 76) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1392,Z6078,Z1392,Z1392⟩,⟨(R u112 Z2285 112),(R Z7375 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3519⟩,⟨⟨Z518,(R (R Z5078 u20 20) u84 84),Z518,Z518⟩,⟨Z1715,Z6723,Z1715,Z1715⟩,⟨Z2611,Z7783,Z2611,Z2611⟩,Z3800⟩,⟨⟨Z909,(R (R Z5190 u20 20) u84 84),Z909,Z909⟩,⟨(R Z1895 u53 53),Z6909,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u117 Z2864 117),Z4196⟩,⟨⟨(R u71 Z1167 71),Z5663,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),Z7124,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3123 u116 116) u128 128),(R (R (R Z4753 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4782 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1270 121),(R Z5752 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2183,Z7203,Z2183,Z2183⟩,Z3339⟩,⟨⟨(R u71 Z326 71),(R Z4921 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1495 u125 125),Z6378,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2412,Z7599,Z2412,Z2412⟩,Z3589⟩,⟨⟨Z609,(R (R Z5105 u20 20) u84 84),Z609,Z609⟩,⟨Z1760,(R Z6804 u116 116),Z1760,Z1760⟩,Z2678,(R (R Z3975 u76 76) u78 78)⟩,⟨⟨Z1023,(R Z5311 u127 127),Z1023,Z1023⟩,⟨Z1973,Z6965,Z1973,Z1973⟩,(R u57 Z2945 57),Z4340⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4812 u76 76) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1326,(R Z5788 u127 127),Z1326,Z1326⟩,⟨(R u99 Z2226 99),Z7262,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3390⟩,⟨⟨(R u65 Z422 65),(R (R Z5011 u78 78) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1580 96),Z6494,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u112 (R u80 Z2493 80) 112),Z7674,(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,Z3689⟩,⟨⟨(R u7 Z722 7),(R (R Z5142 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z6861 u116 116),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R (R u117 Z2766 117) u125 125),(R Z4060 u78 78)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5395,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z7014 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2996 121) 126),Z4584⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4865 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1372,Z5954,Z1372,Z1372⟩,⟨Z2262,Z7314,Z2262,Z2262⟩,Z3456⟩,⟨⟨Z486,(R (R Z5061 u20 20) u84 84),Z486,Z486⟩,⟨(R Z1680 u35 35),(R Z6666 u116 116),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2576,Z7742,Z2576,Z2576⟩,Z3755⟩,⟨⟨Z859,(R (R Z5163 u20 20) u84 84),Z859,Z859⟩,⟨(R Z1843 u35 35),Z6892,(R Z1843 u35 35),(R Z1843 u35 35)⟩,Z2830,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z5480 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u112 Z2064 112),Z7084,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u121 Z3058 121),(R (R Z4739 u76 76) u78 78)⟩⟩,⟨⟨⟨Z268,(R Z4901 u76 76),Z268,Z268⟩,⟨Z1398,Z6114,Z1398,Z1398⟩,⟨(R (R Z2316 u46 46) u61 61),Z7506,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3527⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z5083 u20 20) u84 84),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1724,Z6738,Z1724,Z1724⟩,⟨(R Z2634 u35 35),(R Z7792 u116 116),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3825⟩,⟨⟨(R Z913 u84 84),Z5206,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u117 Z1911 117),(R Z6915 u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2885,Z4248⟩,⟨⟨(R u71 Z1174 71),(R Z5679 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),Z7133,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3207 126),(R (R (R Z4758 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4765 u20 20) u76 76) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1205 u20 20),Z5705,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2151,Z7148,Z2151,Z2151⟩,Z3231⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4906 u20 20) u78 78) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u96 Z1421 96),Z6138,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2342 u125 125),(R Z7520 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3547⟩,⟨⟨Z550,(R (R Z5090 u20 20) u84 84),Z550,Z550⟩,⟨Z1744,Z6748,Z1744,Z1744⟩,⟨(R u99 Z2656 99),(R Z7844 u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3840⟩,⟨⟨(R Z940 u20 20),Z5256,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1928,Z6922,Z1928,Z1928⟩,(R u64 Z2898 64),Z4279⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4797 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1279 121),(R Z5760 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z7221,Z2189,Z2189⟩,Z3357⟩,⟨⟨(R u7 Z338 7),(R Z4949 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6402,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2427,Z7620,Z2427,Z2427⟩,Z3609⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5128 u20 20) u84 84),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u99 Z1793 99),(R Z6837 u116 116),(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R Z2691 u20 20),(R Z3992 u76 76)⟩,⟨⟨(R u117 Z1058 117),(R Z5362 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1981 7),Z6986,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2951 121),Z4384⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4848 u76 76) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1339,Z5814,Z1339,Z1339⟩,⟨Z2238,Z7278,Z2238,Z2238⟩,Z3425⟩,⟨⟨(R u65 Z431 65),(R (R Z5020 u78 78) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z6526 u116 116),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R u57 Z2521 57),Z7691,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3708⟩,⟨⟨(R u1 Z817 1),(R (R Z5148 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,Z6874,Z1830,Z1830⟩,(R u126 (R u117 Z2800 117) 126),(R Z4080 u78 78)⟩,⟨⟨Z1118,Z5415,Z1118,Z1118⟩,⟨Z2030,Z7037,Z2030,Z2030⟩,(R u57 Z3020 57),Z4644⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4874 u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1384,Z5998,Z1384,Z1384⟩,⟨Z2271,Z7337,Z2271,Z2271⟩,Z3498⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R Z5068 u20 20) u84 84),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6702 u116 116),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7757 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R Z887 u20 20),(R (R Z5178 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1851 99),Z6898,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R Z2851 u53 53),(R (R Z4179 u20 20) u84 84)⟩,⟨⟨(R u7 Z1146 7),Z5537,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u72 72),Z7091,(R Z2079 u72 72),(R Z2079 u72 72)⟩,(R u64 Z3088 64),(R (R Z4745 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4772 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1223 96),(R Z5716 u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7167,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4912 u20 20) u78 78) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1447,(R Z6162 u116 116),Z1447,Z1447⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7540,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3566⟩,⟨⟨Z560,(R (R Z5094 u20 20) u84 84),Z560,Z560⟩,⟨Z1752,Z6760,Z1752,Z1752⟩,Z2667,Z3861⟩,⟨⟨Z958,Z5275,Z958,Z958⟩,⟨Z1955,Z6929,Z1955,Z1955⟩,(R (R Z2926 u116 116) u128 128),Z4308⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4803 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5776,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2213 u35 35),Z7242,(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3375⟩,⟨⟨Z387,(R Z4956 u78 78),Z387,Z387⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6430,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2438,(R Z7641 u116 116),Z2438,Z2438⟩,Z3620⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5133 u20 20) u84 84),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u99 Z1799 99),Z6844,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u117 Z2751 117),(R Z4012 u76 76)⟩,⟨⟨Z1070,Z5373,Z1070,Z1070⟩,⟨(R u7 Z1993 7),Z6993,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2956 121),Z4508⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4853 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1346,(R Z5856 u127 127),Z1346,Z1346⟩,⟨Z2246,Z7283,Z2246,Z2246⟩,Z3439⟩,⟨⟨Z453,(R (R Z5050 u78 78) u127 127),Z453,Z453⟩,⟨(R u96 Z1643 96),(R Z6594 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 Z2542 121),Z7718,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3715⟩,⟨⟨(R u65 Z845 65),(R (R Z5154 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,Z6884,Z1834,Z1834⟩,(R u126 Z2809 126),(R Z4088 u78 78)⟩,⟨⟨Z1125,Z5462,Z1125,Z1125⟩,⟨(R Z2052 u48 48),Z7045,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z3031 57),Z4724⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4889 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1389,(R Z6022 u116 116),Z1389,Z1389⟩,⟨(R u112 Z2279 112),(R Z7360 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3505⟩,⟨⟨Z514,(R (R Z5073 u20 20) u84 84),Z514,Z514⟩,⟨(R u65 Z1704 65),Z6717,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2607 u116 116),Z7770,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3789⟩,⟨⟨Z899,(R (R Z5184 u20 20) u84 84),Z899,Z899⟩,⟨(R Z1870 u116 116),Z6903,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2857,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩,⟨⟨(R u71 Z1161 71),(R Z5585 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),Z7101,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z3118 u116 116) u128 128),(R (R (R Z4750 u76 76) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4778 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1248 57),(R Z5746 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,Z7182,Z2171,Z2171⟩,Z3325⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4918 u20 20) u78 78) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6358,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7572,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3572⟩,⟨⟨(R Z569 u16 16),(R (R Z5100 u20 20) u84 84),(R Z569 u16 16),(R Z569 u16 16)⟩,⟨Z1757,Z6794,Z1757,Z1757⟩,Z2672,Z3875⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5301,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1966,Z6953,Z1966,Z1966⟩,(R u57 Z2939 57),Z4331⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4808 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1316,Z5781,Z1316,Z1316⟩,⟨(R u99 Z2220 99),Z7253,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3385⟩,⟨⟨(R u65 Z415 65),(R (R Z4978 u78 78) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1574 u32 32),Z6470,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u112 (R u80 Z2487 80) 112),Z7661,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,Z3658⟩,⟨⟨(R u7 Z716 7),(R (R Z5138 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 Z1808 99),Z6857,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u117 Z2758 117),(R (R (R Z4052 u20 20) u78 78) u84 84)⟩,⟨⟨Z1082,(R Z5381 u127 127),Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z7001,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2963 121),(R Z4552 u127 127)⟩⟩,⟨⟨⟨Z163,(R (R Z4858 u76 76) u127 127),Z163,Z163⟩,⟨Z1358,(R Z5867 u127 127),Z1358,Z1358⟩,⟨Z2256,Z7308,Z2256,Z2256⟩,Z3447⟩,⟨⟨Z462,(R (R Z5057 u20 20) u84 84),Z462,Z462⟩,⟨(R (R u96 Z1654 96) u128 128),Z6626,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7722,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3733⟩,⟨⟨(R u65 Z853 65),(R (R Z5159 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,Z6889,Z1838,Z1838⟩,(R u126 Z2816 126),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z1129,(R Z5472 u127 127),Z1129,Z1129⟩,⟨(R u112 Z2058 112),Z7055,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u121 Z3046 121),(R (R Z4734 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4895 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1393,Z6086,Z1393,Z1393⟩,⟨(R Z2292 u76 76),Z7383,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3521⟩,⟨⟨Z519,(R (R Z5079 u20 20) u84 84),Z519,Z519⟩,⟨Z1717,Z6725,Z1717,Z1717⟩,⟨(R Z2612 u116 116),Z7784,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3822⟩,⟨⟨Z910,(R (R (R Z5191 u20 20) u84 84) u127 127),Z910,Z910⟩,⟨(R Z1897 u53 53),Z6911,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R Z2876 u127 127),Z4216⟩,⟨⟨(R u71 Z1169 71),Z5670,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z7129,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3204 126),(R (R (R Z4754 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4783 u76 76) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1271 121),Z5753,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2185,Z7204,Z2185,Z2185⟩,Z3351⟩,⟨⟨(R u71 Z332 71),(R Z4922 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1496 u125 125),Z6382,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2413,Z7606,Z2413,Z2413⟩,Z3593⟩,⟨⟨Z611,(R (R Z5112 u20 20) u84 84),Z611,Z611⟩,⟨Z1761,Z6812,Z1761,Z1761⟩,Z2680,(R (R Z3976 u76 76) u78 78)⟩,⟨⟨(R Z1046 u53 53),(R Z5312 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1974,Z6972,Z1974,Z1974⟩,(R u57 Z2946 57),Z4348⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4838 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1328,Z5790,Z1328,Z1328⟩,⟨(R u99 Z2230 99),Z7266,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3412⟩,⟨⟨(R u65 Z424 65),(R Z5012 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1581 96),Z6502,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u112 (R u80 Z2495 80) 112),Z7675,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,Z3690⟩,⟨⟨(R u7 Z723 7),(R (R Z5143 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6869,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R (R u117 Z2767 117) u125 125),(R Z4063 u78 78)⟩,⟨⟨Z1103,(R Z5396 u127 127),Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z7022,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4588 u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z4866 u76 76),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1373,Z5958,Z1373,Z1373⟩,⟨(R Z2267 u48 48),(R Z7318 u116 116),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3458⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z5063 u20 20) u84 84),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6682 u116 116),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7743,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3756⟩,⟨⟨Z864,(R (R (R Z5164 u20 20) u84 84) u127 127),Z864,Z864⟩,⟨(R u99 Z1845 99),Z6893,(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2843,(R (R Z4148 u20 20) u84 84)⟩,⟨⟨(R u7 Z1139 7),Z5497,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u112 Z2067 112),Z7085,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u121 Z3059 121),(R (R Z4740 u76 76) u78 78)⟩⟩,⟨⟨⟨Z269,(R (R Z4902 u76 76) u127 127),Z269,Z269⟩,⟨Z1404,Z6118,Z1404,Z1404⟩,⟨(R (R Z2318 u46 46) u61 61),Z7508,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3528⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5085 u20 20) u84 84),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1726,Z6739,Z1726,Z1726⟩,⟨(R Z2637 u35 35),Z7808,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3830⟩,⟨⟨(R Z914 u84 84),(R Z5207 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u117 Z1914 117),Z6918,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2888,(R Z4252 u127 127)⟩,⟨⟨(R u71 Z1175 71),Z5685,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R Z7135 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3208 126),(R (R (R Z4759 u20 20) u76 76) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23670 ok23670)
