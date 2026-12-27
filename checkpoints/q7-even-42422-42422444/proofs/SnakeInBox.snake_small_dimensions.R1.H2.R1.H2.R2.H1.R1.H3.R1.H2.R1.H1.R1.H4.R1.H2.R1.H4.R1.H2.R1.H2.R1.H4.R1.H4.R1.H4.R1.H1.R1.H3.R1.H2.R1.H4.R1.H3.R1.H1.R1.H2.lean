import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s25350 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 360476) (lf 90117) (lf 90117)) (node (lf 128654337392778) (lf 900819985864540214) (lf 128654337392778) (lf 128654337392778)) (node (lf 1531272257522516036) (lf 7305739392490930634764) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3178765)) (node (node (lf 1155085) (lf 123158724870216) (lf 1155085) (lf 1155085)) (node (lf 105015777091751) (lf 8634058121173113978952) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 6789149499130388987926) (lf 1826911) (lf 1826911)) (lf 3244351)) (node (node (lf 46732801187861) (lf 1144024264971190300) (lf 46732801187861) (lf 46732801187861)) (node (lf 15235342531) (lf 792714901499052040) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219110) (lf 6789167522324991524902) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342703)) (node (node (lf 2617548835) (lf 116553870114860) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 882809985133166600) (lf 120410416455883) (lf 120410416455883)) (lf 1949872) (lf 100064618266664))) (node (node (node (lf 1204359) (lf 475176) (lf 1204359) (lf 1204359)) (node (lf 7449468971) (lf 9150539923744552026166) (lf 7449468971) (lf 7449468971)) (node (lf 16577716441) (lf 6125039689778361270292) (lf 16577716441) (lf 16577716441)) (lf 3277079)) (node (node (lf 1187975) (lf 139652204838996) (lf 1187975) (lf 1187975)) (node (lf 9076653868811560468630) (lf 8265096220299510841420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202833862815) (lf 720660608143589402) (lf 140202833862815) (lf 140202833862815)) (lf 3195211)) (node (node (lf 819742003734659206) (lf 123151745122344) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125907840311491) (lf 82468740972552) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 882796791798988838) (lf 131407143297191) (lf 131407143297191)) (lf 1105931)) (node (node (lf 55528357437477) (lf 1035944469373550636) (lf 55528357437477) (lf 55528357437477)) (node (lf 1495239061920104460) (lf 1071975465952673800) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 8523817079) (lf 136348770959404))) (node (node (node (lf 2483134469) (lf 16643981356) (lf 2483134469) (lf 2483134469)) (node (lf 11215841098488869093392) (lf 1035937872303685690) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108007568620961942) (lf 7305658332095684329492) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3260711)) (node (node (lf 2214731789) (lf 3489988636) (lf 2214731789) (lf 2214731789)) (node (lf 11732696719070564040734) (lf 8412724223781565628506) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101313240) (lf 7305739403486046912544) (lf 15101313240) (lf 15101313240)) (lf 3539285)) (node (node (lf 1279038238836817932) (lf 109955995090984) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56629748359235) (lf 747687700647411720) (lf 56629748359235) (lf 56629748359235)) (node (lf 1630361895557480490) (lf 7305766438277950718008) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 13422911560)) (node (node (lf 88858040197222780681601030) (lf 1035927976698888244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 8781316788803793485836) (lf 7449731147) (lf 7449731147)) (lf 1693419988264353848) (lf 954873077803057163))) (node (node (node (lf 1237127) (lf 112162400469046) (lf 1237127) (lf 1237127)) (node (lf 1387139475112869908) (lf 8043699260418551283784) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 136904298930389) (lf 7305766418486741418004) (lf 136904298930389) (lf 136904298930389)) (lf 3244337)) (node (node (lf 1812127763) (lf 139646432870428) (lf 1812127763) (lf 1812127763)) (node (lf 1515681) (lf 9372063007504822370404) (lf 1515681) (lf 1515681)) (node (lf 15772442787) (lf 6789194542823244169252) (lf 15772442787) (lf 15772442787)) (lf 3457381)) (node (node (lf 14966595743) (lf 1008922871206674472) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964745) (lf 972868784883023880) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584176538181550126) (lf 972885277557784644) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 17046790270)) (node (node (lf 31339370061861) (lf 1144026463994478644) (lf 31339370061861) (lf 31339370061861)) (node (lf 12396644407632502292496) (lf 7231844329804901122060) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1040481) (lf 1144030862913814612)))) (node (node (node (node (lf 155659) (lf 13422362652) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 7527172402059630149686) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 5682272796012252938260) (lf 119311307530437) (lf 119311307530437)) (lf 3162383)) (node (node (lf 81000834017446539126980612) (lf 136352864600136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015642841255) (lf 8634085142770878251080) (lf 105015642841255) (lf 105015642841255)) (node (lf 12913153249393756454942) (lf 7305739397988488773654) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3547567)) (node (node (lf 116558232961156) (lf 1053958868151468060) (lf 116558232961156) (lf 116558232961156)) (node (lf 1613893) (lf 891794094777597960) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 7305703377987562766374) (lf 15504007367) (lf 15504007367)) (lf 3473779)) (node (node (lf 11476967587) (lf 1008906378532012076) (lf 11476967587) (lf 11476967587)) (node (lf 129206509461699) (lf 891820483057057800) (lf 129206509461699) (lf 129206509461699)) (lf 811091) (lf 112159514787880))) (node (node (node (lf 1335435) (lf 15033172008) (lf 1335435) (lf 1335435)) (node (lf 11879702699) (lf 8412724203990356328502) (lf 11879702699) (lf 11879702699)) (node (lf 16577667223) (lf 7305631310497920057364) (lf 16577667223) (lf 16577667223)) (lf 3195163)) (node (node (lf 1302667) (lf 139652607492186) (lf 1302667) (lf 1302667)) (node (lf 66524279136297) (lf 8634085144969901506636) (lf 66524279136297) (lf 66524279136297)) (node (lf 17114587343) (lf 6789167515727921758234) (lf 17114587343) (lf 17114587343)) (lf 3440973)) (node (node (lf 85232590831888008332066826) (lf 109955995041832) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377215173) (lf 882790193923571720) (lf 125908377215173) (lf 125908377215173)) (node (lf 2040039) (lf 909818389563260966) (lf 2040039) (lf 2040039)) (lf 123154362793995)) (node (node (lf 88255274414894044026257412) (lf 1008926169741606956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13758972100) (lf 6051198665889813790732) (lf 13758972100) (lf 13758972100)) (lf 7986798647) (lf 123154631229492))) (node (node (node (lf 10000375941) (lf 13422362676) (lf 10000375941) (lf 10000375941)) (node (lf 1450159) (lf 1144026463994478650) (lf 1450159) (lf 1450159)) (node (lf 66526963769429) (lf 6789167512429386874900) (lf 66526963769429) (lf 66526963769429)) (lf 3522857)) (node (node (lf 3288473609) (lf 123151745089564) (lf 3288473609) (lf 3288473609)) (node (lf 17114325167) (lf 9371954915616207143002) (lf 17114325167) (lf 17114325167)) (node (lf 15101264032) (lf 909815091028377632) (lf 15101264032) (lf 15101264032)) (lf 3359067)) (node (node (lf 2214846487) (lf 954873077803057192) (lf 2214846487) (lf 2214846487)) (node (lf 12027736546106405347334) (lf 882795691481792520) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 129207851638955) (lf 891813886658396216) (lf 129207851638955) (lf 129207851638955)) (lf 14630871130)) (node (node (lf 127005875298467) (lf 139646432919604) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 6125012663782550487052) (lf 13893198023) (lf 13893198023)) (lf 69826438225983) (lf 1117002668079775816))) (node (node (node (lf 9740061023700435124228) (lf 128655075131446) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 34638441930791) (lf 9150503904843137646664) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232909840411) (lf 7453376399873705295892) (lf 52232909840411) (lf 52232909840411)) (lf 3391797)) (node (node (lf 10403094675) (lf 1008906378532012060) (lf 10403094675) (lf 10403094675)) (node (lf 1597507) (lf 693631310173929480) (lf 1597507) (lf 1597507)) (node (lf 195719848542244) (lf 7969786163542802956324) (lf 195719848542244) (lf 195719848542244)) (lf 3408231)) (node (node (lf 12819095703) (lf 1053962166686400552) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852041) (lf 891809487940616200) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943823) (lf 1071975465952673872) (lf 16040943823) (lf 16040943823)) (lf 109960491499548)) (node (node (lf 10920724719606218145828) (lf 1117009263874179124) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5704933443) (lf 6789140486433576091660) (lf 5704933443) (lf 5704933443)) (lf 3195139) (lf 1026943869403299936)))) (node (node (node (node (lf 548883) (lf 15301640220) (lf 548883) (lf 548883)) (node (lf 1351106279510409228) (lf 8412616117599299239990) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 118761551708308) (lf 6125012668180596998164) (lf 118761551708308) (lf 118761551708308)) (lf 3293455)) (node (node (lf 112159850864778) (lf 136353133035596) (lf 112159850864778) (lf 112159850864778)) (node (lf 135802505322663) (lf 8634103157169387765832) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101321435) (lf 891795194960723990) (lf 15101321435) (lf 15101321435)) (lf 3162439)) (node (node (lf 14228299908) (lf 1035951066443415580) (lf 14228299908) (lf 14228299908)) (node (lf 55531042054213) (lf 999880487445102600) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911015) (lf 7305739406784581795878) (lf 16040911015) (lf 16040911015)) (lf 3449251)) (node (node (lf 12013854883) (lf 918844280247222316) (lf 12013854883) (lf 12013854883)) (node (lf 8634058123378647646346) (lf 1071964470836232200) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2023651) (lf 125353654517800))) (node (node (node (lf 1597603) (lf 16643981352) (lf 1597603) (lf 1597603)) (node (lf 11745452199) (lf 9371954895824997842998) (lf 11745452199) (lf 11745452199)) (node (lf 16577716423) (lf 6493992585651732906004) (lf 16577716423) (lf 16577716423)) (lf 3178785)) (node (node (lf 1433735) (lf 136354475212896) (lf 1433735) (lf 1433735)) (node (lf 34638576050203) (lf 8486511196778003169364) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 6125057710773940551712) (lf 53332690018385) (lf 53332690018385)) (lf 3211601)) (node (node (lf 119857371897994) (lf 136347495333928) (lf 119857371897994) (lf 119857371897994)) (node (lf 125908377182341) (lf 792721498568917000) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876169) (lf 7453313361573549899818) (lf 1876169) (lf 1876169)) (lf 1138728)) (node (node (lf 125355399856260) (lf 1144037459110920236) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758922892) (lf 6789068428839538032652) (lf 13758922892) (lf 13758922892)) (lf 17114783975) (lf 1008906381149601846))) (node (node (node (lf 13221666949) (lf 15033172020) (lf 13221666949) (lf 13221666949)) (node (lf 3959857203) (lf 1008926169741606970) (lf 3959857203) (lf 3959857203)) (node (lf 1549304248956297288) (lf 7231916391796985692180) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3260715)) (node (node (lf 5436219409) (lf 116553870049308) (lf 5436219409) (lf 5436219409)) (node (lf 1144019320927797406) (lf 8634103170363527299168) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7181492323) (lf 7305658340891777351716) (lf 7181492323) (lf 7181492323)) (lf 3162463)) (node (node (lf 4228112411) (lf 1053952271081603112) (lf 4228112411) (lf 4228112411)) (node (lf 15503777987) (lf 972867685371379720) (lf 15503777987) (lf 15503777987)) (node (lf 129207784521898) (lf 909828285167910968) (lf 129207784521898) (lf 129207784521898)) (lf 15301959780)) (node (node (lf 1035927981531652230) (lf 1008916274136809524) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 7010456379322219577356) (lf 16040714439) (lf 16040714439)) (lf 140204310257855) (lf 1117004867103031372))) (node (node (node (lf 106507) (lf 15033172026) (lf 106507) (lf 106507)) (node (lf 30239992635415) (lf 8412670170690432434248) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066955) (lf 8781541973183208931348) (lf 122610245066955) (lf 122610245066955)) (lf 3522869)) (node (node (lf 12013723795) (lf 136347495383068) (lf 12013723795) (lf 12013723795)) (node (lf 5570617411) (lf 792710503452475400) (lf 5570617411) (lf 5570617411)) (node (lf 15369789605) (lf 7305793448880598712356) (lf 15369789605) (lf 15369789605)) (lf 3391851)) (node (node (lf 1297054836638056464) (lf 1035951066443415592) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14564270277) (lf 855785088431357960) (lf 14564270277) (lf 14564270277)) (lf 17114718415) (lf 123154631229468)) (node (node (lf 58827831877675) (lf 1144034160575987764) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 6789149493632830849036) (lf 14698586323) (lf 14698586323)) (lf 3350935) (lf 1117015862219309152)))) (node (node (node (node (lf 1138821) (lf 17046683676) (lf 1138821) (lf 1138821)) (node (lf 4228259887) (lf 9371846809433940754486) (lf 4228259887) (lf 4228259887)) (node (lf 14967054547) (lf 7231817312605183361044) (lf 14967054547) (lf 14967054547)) (lf 3277077)) (node (node (lf 647199) (lf 125358553464916) (lf 647199) (lf 647199)) (node (lf 9076653869361651925158) (lf 9371981927318366765128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321423) (lf 6789122479731647971354) (lf 15101321423) (lf 15101321423)) (lf 3293511)) (node (node (lf 1252030385236402182) (lf 1144050653250650140) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 97926681079912863791333380) (lf 792716001010696200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526599) (lf 8191183122324250886182) (lf 131407143526599) (lf 131407143526599)) (lf 3219847)) (node (node (lf 8338730055520019054755) (lf 1026930672914726956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 1071965570347876360) (lf 44535388921869) (lf 44535388921869)) (lf 1859763) (lf 116553870049291))) (node (node (node (lf 1409359877) (lf 14227767340) (lf 1409359877) (lf 1409359877)) (node (lf 16040452263) (lf 954873077803057210) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568621060294) (lf 738671708118220820) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3227941)) (node (node (lf 1695919) (lf 136354877866086) (lf 1695919) (lf 1695919)) (node (lf 1564735) (lf 9371972926716181774420) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 7305658338692754096160) (lf 53332287299617) (lf 53332287299617)) (lf 3342673)) (node (node (lf 18143888236557) (lf 954863182198259752) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670170696942895236) (lf 909815090625380360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 891809488611885104) (lf 1925227) (lf 1925227)) (lf 12214919222)) (node (node (lf 30239724216359) (lf 918834384642424884) (lf 30239724216359) (lf 30239724216359)) (node (lf 6376005711) (lf 7453151215494289850380) (lf 6376005711) (lf 6376005711)) (lf 16577781943) (lf 1144014370239397942))) (node (node (node (lf 73735) (lf 16643981364) (lf 73735) (lf 73735)) (node (lf 12282388627) (lf 1053965465221333050) (lf 12282388627) (lf 12282388627)) (node (lf 15101272265) (lf 7231952420594004721684) (lf 15101272265) (lf 15101272265)) (lf 3457325)) (node (node (lf 96767761850508) (lf 100059182432284) (lf 96767761850508) (lf 96767761850508)) (node (lf 12819308721) (lf 9371981940512506298464) (lf 12819308721) (lf 12819308721)) (node (lf 15369789603) (lf 8191102056431446442020) (lf 15369789603) (lf 15369789603)) (lf 3514795)) (node (node (lf 6375858207) (lf 1008918473160097832) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 828753594659684360) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076833871) (lf 882809985938522174) (lf 61030076833871) (lf 61030076833871)) (lf 16644104312)) (node (node (lf 22542605918217) (lf 1144024264971190324) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750395977) (lf 6051252709085342334988) (lf 53331750395977) (lf 53331750395977)) (lf 140204243140798) (lf 1008922874092453972))) (node (node (node (lf 1155211) (lf 17046683706) (lf 1155211) (lf 1155211)) (node (lf 93696104730989123407855654) (lf 9371900862525073948744) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122060489244826) (lf 5903651740395191353366) (lf 122060489244826) (lf 122060489244826)) (lf 3440955)) (node (node (lf 7748434236364146507923) (lf 981894675969933340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161584323) (lf 693635708220506120) (lf 14161584323) (lf 14161584323)) (node (lf 56631493189671) (lf 909817290051633188) (lf 56631493189671) (lf 56631493189671)) (lf 3244399)) (node (node (lf 15100813471) (lf 1144039658134208552) (lf 15100813471) (lf 15100813471)) (node (lf 99740291179273090748661770) (lf 101160438923272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203773485263) (lf 136348770959388)) (node (node (lf 90068884532267569981440010) (lf 1144037459110920244) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728707) (lf 7453250294686092181516) (lf 1728707) (lf 1728707)) (lf 3227913) (lf 1117019160485757030))))) (node (node (node (node (node (lf 155653) (lf 426012) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 954863182198292534) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522515988) (lf 7453313345080875483148) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195149)) (node (node (lf 42334217805837) (lf 125357748158536) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015777091735) (lf 9150566955237920948296) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701915) (lf 747680006884605974) (lf 69825498701915) (lf 69825498701915)) (lf 3277119)) (node (node (lf 10182981046450943836164) (lf 1008918473160097820) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 14161633475) (lf 828743699054886920) (lf 14161633475) (lf 14161633475)) (node (lf 13208400238163494748198) (lf 7010528451209908797478) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3482023)) (node (node (lf 2885984291) (lf 123151745187884) (lf 2885984291) (lf 2885984291)) (node (lf 129206509478091) (lf 891817184522125320) (lf 129206509478091) (lf 129206509478091)) (lf 974947) (lf 100059182333963))) (node (node (node (lf 1335431) (lf 13422362664) (lf 1335431) (lf 1335431)) (node (lf 4228243495) (lf 9371900852629469298742) (lf 4228243495) (lf 4228243495)) (node (lf 14967054487) (lf 6272613642368306118676) (lf 14967054487) (lf 14967054487)) (lf 3293463)) (node (node (lf 1302673) (lf 123159932829786) (lf 1302673) (lf 1302673)) (node (lf 1515577) (lf 9371900864724097204300) (lf 1515577) (lf 1515577)) (node (lf 17114587355) (lf 6272631660065350516762) (lf 17114587355) (lf 17114587355)) (lf 3244363)) (node (node (lf 1269787) (lf 128649974349864) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 972859988789870600) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 7969876236634862157862) (lf 135805189808295) (lf 135805189808295)) (lf 9060024331)) (node (node (lf 55528894308389) (lf 1053958868151468076) (lf 55528894308389) (lf 55528894308389)) (node (lf 1495237412451287052) (lf 5534689831825006821388) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 8121147495) (lf 139647305891884))) (node (node (node (lf 4630618117) (lf 17046683692) (lf 4630618117) (lf 4630618117)) (node (lf 11215841098488869093392) (lf 1053952271081603130) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108007568218308758) (lf 747678907372978196) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3309863)) (node (node (lf 3288473613) (lf 100059182333980) (lf 3288473613) (lf 3288473613)) (node (lf 12819292335) (lf 8486511200076538052698) (lf 12819292335) (lf 12819292335)) (node (lf 123709958062240) (lf 7305793446681575456800) (lf 123709958062240) (lf 123709958062240)) (lf 3178841)) (node (node (lf 1279039888305586188) (lf 123151745237032) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 56630151028807) (lf 765702099425329160) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962059) (lf 7305793459875714990136) (lf 131407411962059) (lf 131407411962059)) (lf 13691347020)) (node (node (lf 88859811084653856798556166) (lf 1144014369366392884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 5682272791614206427148) (lf 6375989319) (lf 6375989319)) (lf 16711884985) (lf 981894679258415176))) (node (node (node (lf 1368199) (lf 116560447045686) (lf 1368199) (lf 1368199)) (node (lf 1387137825643986964) (lf 8412634141893413404744) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136903762026697) (lf 7305793440084505690132) (lf 136903762026697) (lf 136903762026697)) (lf 3309873)) (node (node (lf 3422740499) (lf 900819985864507420) (lf 3422740499) (lf 3422740499)) (node (lf 1450145) (lf 9371999958209550696550) (lf 1450145) (lf 1450145)) (node (lf 8634112179769926238370) (lf 7231916400593078714404) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506533)) (node (node (lf 10671579287) (lf 1026937269984591912) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852101) (lf 792726996127137800) (lf 48933703852101) (lf 48933703852101)) (node (lf 110621361574202983892762670) (lf 972886377069412422) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 9328459804)) (node (node (lf 26940786647049) (lf 1008922871206674484) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396644407632502259728) (lf 7305631306099873546252) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 991329) (lf 1053962168901124186)))) (node (node (node (node (lf 286731) (lf 14227767324) (lf 286731) (lf 286731)) (node (lf 1351106279510458404) (lf 7822320307239519846454) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 117112149942421) (lf 7305586274501646270484) (lf 117112149942421) (lf 117112149942421)) (lf 3211535)) (node (node (lf 112709673787525) (lf 139651399532616) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015642841239) (lf 9150593976835685220424) (lf 105015642841239) (lf 105015642841239)) (node (lf 105785658228184424664121374) (lf 828744800177422358) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195205)) (node (node (lf 14228299922) (lf 1144030862041055260) (lf 14228299922) (lf 14228299922)) (node (lf 55530505150531) (lf 909808493555515400) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007335) (lf 7969786164642314584102) (lf 15504007335) (lf 15504007335)) (lf 3252619)) (node (node (lf 12013838499) (lf 109955995090988) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 107757508788232) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 811059) (lf 119856096297000))) (node (node (node (lf 1597579) (lf 15301640232) (lf 1597579) (lf 1597579)) (node (lf 11879702695) (lf 8486511180285328752694) (lf 11879702695) (lf 11879702695)) (node (lf 14967005383) (lf 720657309608706068) (lf 14967005383) (lf 14967005383)) (lf 3277083)) (node (node (lf 1433739) (lf 125359358771296) (lf 1433739) (lf 1433739)) (node (lf 66524279119913) (lf 9371954907919625748556) (lf 66524279119913) (lf 66524279119913)) (node (lf 17114587295) (lf 8191120065332397817882) (lf 17114587295) (lf 17114587295)) (lf 3457357)) (node (node (lf 85232590957989897410068490) (lf 116553870114856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377247941) (lf 891797393312530440) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892553) (lf 972868784883367974) (lf 1892553) (lf 1892553)) (lf 1105948)) (node (node (lf 11074289796) (lf 1026943867054456876) (lf 11074289796) (lf 11074289796)) (node (lf 112713499443340) (lf 6124985642184786214924) (lf 112713499443340) (lf 112713499443340)) (lf 17114800375) (lf 136348770959412))) (node (node (node (lf 11074117765) (lf 13690830900) (lf 11074117765) (lf 11074117765)) (node (lf 1450129) (lf 1008922871206674490) (lf 1450129) (lf 1450129)) (node (lf 66526426865737) (lf 7231889370199221420052) (lf 66526426865737) (lf 66526426865737)) (lf 3162411)) (node (node (lf 5435957257) (lf 136347495235612) (lf 5435957257) (lf 5435957257)) (node (lf 17114325151) (lf 9150612001129799385178) (lf 17114325151) (lf 17114325151)) (node (lf 1859683) (lf 6494001601647080685604) (lf 1859683) (lf 1859683)) (lf 3440987)) (node (node (lf 4228128799) (lf 981894675969933352) (lf 4228128799) (lf 4228128799)) (node (lf 12027736546106338197510) (lf 891802890870751240) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130857656139978) (lf 7969885253729721565240) (lf 130857656139978) (lf 130857656139978)) (lf 15033491552)) (node (node (lf 819750800901554310) (lf 918844280247222324) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 6272586616372495335436) (lf 14966972619) (lf 14966972619)) (lf 14093884494345342271550) (lf 954875280517398604))) (node (node (node (lf 9740205138888510980100) (lf 136351656640566) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638441930775) (lf 9371864833728054919240) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558297154224275530) (lf 891794095449096212) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3424565)) (node (node (lf 12013707411) (lf 1035927976698888220) (lf 12013707411) (lf 12013707411)) (node (lf 4765294659) (lf 720652908340805640) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 7231952429390097743908) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424615)) (node (node (lf 14966579351) (lf 1117012562409111592) (lf 14966579351) (lf 14966579351)) (node (lf 12101460473106039078920) (lf 909823886718533640) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16040943791) (lf 112159514787868)) (node (node (lf 10920688686960707141640) (lf 1144030862041055284) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 5704933395) (lf 7231862344203410636812) (lf 5704933395) (lf 5704933395)) (lf 3260675) (lf 1035951068658057312)))) (node (node (node (node (lf 548899) (lf 15435874332) (lf 548899) (lf 548899)) (node (lf 1433647) (lf 8486403093894271664182) (lf 1433647) (lf 1433647)) (node (lf 972894631594852500) (lf 6272586620770541846548) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326223)) (node (node (lf 112159649513604) (lf 139651667968076) (lf 112159649513604) (lf 112159649513604)) (node (lf 135802505322647) (lf 9150611991234194735176) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195727) (lf 6051252716781923729434) (lf 123710025195727) (lf 123710025195727)) (lf 3211591)) (node (node (lf 10256632915856606773254) (lf 1053965465221333020) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55531042086981) (lf 1071938082556772360) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781959) (lf 7453313359374526644262) (lf 16577781959) (lf 16577781959)) (lf 3473785)) (node (node (lf 15235080355) (lf 954873077803057196) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478159274122) (lf 108857020432392) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023635) (lf 126453166161960))) (node (node (node (lf 7158066364012550996100) (lf 17046683688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226795) (lf 8486529194683838267446) (lf 12819226795) (lf 12819226795)) (node (lf 14966907031) (lf 6789140490831622602772) (lf 14966907031) (lf 14966907031)) (lf 3244321)) (node (node (lf 1695879) (lf 139653010145376) (lf 1695879) (lf 1695879)) (node (lf 1414164371814629418) (lf 8634085149367948017748) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338129) (lf 738678305187987488) (lf 6510338129) (lf 6510338129)) (lf 3244369)) (node (node (lf 119857170497674) (lf 139646432870440) (lf 119857170497674) (lf 119857170497674)) (node (lf 8412670172896167502018) (lf 828750296124751880) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711983305) (lf 7305739412282139934768) (lf 16711983305) (lf 16711983305)) (lf 1138732)) (node (node (lf 125355399856260) (lf 1144039658134208556) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 7010429357724455305228) (lf 1695823) (lf 1695823)) (lf 2089207) (lf 1008906381418037302))) (node (node (node (lf 13221798021) (lf 15301640244) (lf 13221798021) (lf 13221798021)) (node (lf 3557187603) (lf 1117012562409111610) (lf 3557187603) (lf 3557187603)) (node (lf 15101272277) (lf 7305703368091958116372) (lf 15101272277) (lf 15101272277)) (lf 3309867)) (node (node (lf 10805715085) (lf 123151745122332) (lf 10805715085) (lf 10805715085)) (node (lf 1564857) (lf 9150612004428334268512) (lf 1564857) (lf 1564857)) (node (lf 15504023779) (lf 7453232293481722200100) (lf 15504023779) (lf 15504023779)) (lf 3277151)) (node (node (lf 6375596059) (lf 1117002666804314152) (lf 6375596059) (lf 6375596059)) (node (lf 8486430125394151096454) (lf 999889283538255880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071985919098699946) (lf 972878680488017976) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 15436144742)) (node (node (lf 8486322024707295297670) (lf 1026930672914726964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 7231817308207136849932) (lf 16040845519) (lf 16040845519)) (lf 140203773386943) (lf 1144026464867303500))) (node (node (node (lf 221195) (lf 15301640250) (lf 221195) (lf 221195)) (node (lf 34638307581975) (lf 8486457146985404858440) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 909808493958610964) (lf 122610245066907) (lf 122610245066907)) (lf 3359031)) (node (node (lf 14161207443) (lf 139646432919580) (lf 14161207443) (lf 14161207443)) (node (lf 6644359235) (lf 828739301008310280) (lf 6644359235) (lf 6644359235)) (node (lf 15369543845) (lf 882795692287361060) (lf 15369543845) (lf 15369543845)) (lf 3441003)) (node (node (lf 10625756950164884652048) (lf 1053965465221333032) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1663051) (lf 882806686598234120) (lf 1663051) (lf 1663051)) (lf 17114718383) (lf 125353654517788)) (node (node (lf 90067113590792198824411146) (lf 1026943867054456884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 7453232280287582666764) (lf 14295916739) (lf 14295916739)) (lf 3383707) (lf 1144037459715145824)))) (node (node (node (node (lf 1204357) (lf 360488) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 8265060179407863906358) (lf 7449485359) (lf 7449485359)) (node (lf 14564352199) (lf 7305604288900155785236) (lf 14564352199) (lf 14564352199)) (lf 3162391)) (node (node (lf 647215) (lf 126458065109076) (lf 647215) (lf 647215)) (node (lf 9076653869361651925142) (lf 9150639012831959007304) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114603743) (lf 7010483408616565243930) (lf 17114603743) (lf 17114603743)) (lf 3342663)) (node (node (lf 100615985488019) (lf 3892674600) (lf 100615985488019) (lf 100615985488019)) (node (lf 97926681115943860034904068) (lf 828744798566531080) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143526567) (lf 8781478932684030279718) (lf 131407143526567) (lf 131407143526567)) (lf 3416479)) (node (node (lf 1351717) (lf 1053952271081603116) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 118753162035208) (lf 42336231399437) (lf 42336231399437)) (lf 1728691) (lf 119856096297004))) (node (node (node (lf 2483101701) (lf 14630469676) (lf 2483101701) (lf 2483101701)) (node (lf 16040583343) (lf 981894675969933370) (lf 16040583343) (lf 16040583343)) (node (lf 999917878626533526) (lf 7969732111551181389844) (lf 999917878626533526) (lf 999917878626533526)) (lf 3162407)) (node (node (lf 7600842271574581133446) (lf 139653412798566) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 69823216705591) (lf 9371981933915436531796) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288929) (lf 747685504442744864) (lf 6510288929) (lf 6510288929)) (lf 3391829)) (node (node (lf 15944730714125) (lf 1008906378532012072) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172895966150788) (lf 972865486348091400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 7969885249331675054128) (lf 61030076604459) (lf 61030076604459)) (lf 12214951990)) (node (node (lf 56628003282983) (lf 954863182198259764) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449747535) (lf 666609716033650700) (lf 7449747535) (lf 7449747535)) (lf 2023607) (lf 128652189450298))) (node (node (node (lf 188423) (lf 17046683700) (lf 188423) (lf 188423)) (node (lf 100067571941522) (lf 1144037459110920250) (lf 100067571941522) (lf 100067571941522)) (node (lf 16711950553) (lf 7305739396888977145876) (lf 16711950553) (lf 16711950553)) (lf 3522861)) (node (node (lf 1204243) (lf 116553870114844) (lf 1204243) (lf 1204243)) (node (lf 12819308705) (lf 9150639026026098540640) (lf 12819308705) (lf 12819308705)) (node (lf 15772475619) (lf 7231889378995314442276) (lf 15772475619) (lf 15772475619)) (lf 3375461)) (node (node (lf 10805829787) (lf 1026932871938015272) (lf 10805829787) (lf 10805829787)) (node (lf 40136939708425) (lf 882796790993436680) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833839) (lf 891817185193279550) (lf 61030076833839) (lf 61030076833839)) (lf 16644137080)) (node (node (lf 31339370061863) (lf 954875276826345524) (lf 31339370061863) (lf 31339370061863)) (node (lf 53331750363153) (lf 6125039685380314759180) (lf 53331750363153) (lf 53331750363153)) (lf 140203706269886) (lf 1117009264881107028))) (node (node (node (lf 1269899) (lf 112163608428616) (lf 1269899) (lf 1269899)) (node (lf 93696104703966975552176150) (lf 8265123239698251857992) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122060489179290) (lf 7305631311597431685142) (lf 122060489179290) (lf 122060489179290)) (lf 3473723)) (node (node (lf 1220629) (lf 1008916274136809500) (lf 1220629) (lf 1220629)) (node (lf 15235326147) (lf 720657306387382280) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 972867685371740196) (lf 61029808136231) (lf 61029808136231)) (lf 3260783)) (node (node (lf 15100813457) (lf 1117021358502264872) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385855918090) (lf 972878680487821320) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 140203773452495) (lf 139647305891868)) (node (node (lf 95668988559498) (lf 1144039658134208564) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728659) (lf 7969759128750899150860) (lf 1728659) (lf 1728659)) (lf 3260681) (lf 1117021359777448042))))) (node (node (node (node (node (lf 286725) (lf 12214255644) (lf 286725) (lf 286725)) (node (lf 26941055131661) (lf 1008906378532044854) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531270608053633044) (lf 828739302619283468) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244301)) (node (node (lf 80999653353768227677749252) (lf 126457259802696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101717107859607) (lf 8412724213885960978504) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701855) (lf 7010528442413815775254) (lf 69825498701855) (lf 69825498701855)) (lf 3309887)) (node (node (lf 10182981059645083369476) (lf 1008922871206674460) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 15235375299) (lf 855765297221763080) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012120989734) (lf 7231889380094826070054) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3359091)) (node (node (lf 2886000675) (lf 139646432870444) (lf 2886000675) (lf 2886000675)) (node (lf 129206375243971) (lf 104458973855752) (lf 129206375243971) (lf 129206375243971)) (lf 974931) (lf 100064886702120))) (node (node (node (lf 1597575) (lf 14227767336) (lf 1597575) (lf 1597575)) (node (lf 7449468967) (lf 8265123229802647207990) (lf 7449468967) (lf 7449468967)) (node (lf 16577667271) (lf 7010483405318030360596) (lf 16577667271) (lf 16577667271)) (lf 3326231)) (node (node (lf 1433745) (lf 126458467762266) (lf 1433745) (lf 1433745)) (node (lf 31339772813353) (lf 8412724216084984234060) (lf 31339772813353) (lf 31339772813353)) (node (lf 140202699612367) (lf 6493992588950267789338) (lf 140202699612367) (lf 140202699612367)) (lf 3342667)) (node (node (lf 50031738724379) (lf 136347495268392) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747322053) (lf 720660604922314760) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870067985174806694) (lf 891803991053746214) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 100064618266635)) (node (node (lf 55528894341157) (lf 1117009263874179116) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920055308) (lf 5682263784414951669772) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 8121147447) (lf 100064886702132))) (node (node (node (lf 2483200005) (lf 12214255668) (lf 2483200005) (lf 2483200005)) (node (lf 1369121227842879504) (lf 1117002666804314170) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1777753) (lf 7969741118750436147220) (lf 1777753) (lf 1777753)) (lf 3326247)) (node (node (lf 5435957261) (lf 3892641820) (lf 5435957261) (lf 5435957261)) (node (lf 12819292319) (lf 8634085152666482901082) (lf 12819292319) (lf 12819292319)) (node (lf 15101313184) (lf 882793493264105504) (lf 15101313184) (lf 15101313184)) (lf 3227993)) (node (node (lf 1302559) (lf 136347495383080) (lf 1302559) (lf 1302559)) (node (lf 12027628456416746422278) (lf 792723697592205320) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407411962027) (lf 7453367412465659838520) (lf 131407411962027) (lf 131407411962027)) (lf 14228185172)) (node (node (lf 88859811120685952419553286) (lf 109955995090996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731143) (lf 6272568601973985820684) (lf 7449731143) (lf 7449731143)) (lf 136905708208312) (lf 1008916274136809483))) (node (node (node (lf 1630343) (lf 119858981978166) (lf 1630343) (lf 1630343)) (node (lf 1387139475112755220) (lf 8486421118188385828936) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1117015867454554312) (lf 7453367392674450538516) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326257)) (node (node (lf 5570224147) (lf 918834384642424860) (lf 5570224147) (lf 5570224147)) (node (lf 12416589985) (lf 9372063010803357253738) (lf 12416589985) (lf 12416589985)) (node (lf 1876069) (lf 7305703376888051138596) (lf 1876069) (lf 1876069)) (lf 3539301)) (node (node (lf 12819095707) (lf 1117009263874179112) (lf 12819095707) (lf 12819095707)) (node (lf 44535120437257) (lf 828759092217905160) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943847) (lf 1071965570347958342) (lf 16040943847) (lf 16040943847)) (lf 9328492572)) (node (node (lf 31338833158153) (lf 1026937269984591924) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 720652911562194956) (lf 1728595) (lf 1728595)) (lf 3162371) (lf 1117012563684425818)))) (node (node (node (node (lf 548875) (lf 14630469660) (lf 548875) (lf 548875)) (node (lf 1351106279510458380) (lf 8043681236124437119030) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119311307415701) (lf 675621313334919188) (lf 119311307415701) (lf 119311307415701)) (lf 3244303)) (node (node (lf 79174300680324) (lf 116561923440716) (lf 79174300680324) (lf 79174300680324)) (node (lf 100617327796375) (lf 9371954905720602493000) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913288357932668928030) (lf 7305793441184017317910) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3227973)) (node (node (lf 116558232961156) (lf 1008926169741606940) (lf 116558232961156) (lf 116558232961156)) (node (lf 46734412161093) (lf 81369229328392) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 7010591501604692099110) (lf 16577847527) (lf 16577847527)) (lf 3375481)) (node (node (lf 15235063971) (lf 123151745237036) (lf 15235063971) (lf 15235063971)) (node (lf 8634004080183119200394) (lf 972885277557686280) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 679987) (lf 123154362794024))) (node (node (node (lf 1335443) (lf 15435874344) (lf 1335443) (lf 1335443)) (node (lf 12819243183) (lf 8634085132875273601078) (lf 12819243183) (lf 12819243183)) (node (lf 14967005335) (lf 6125057704176870785044) (lf 14967005335) (lf 14967005335)) (lf 3391773)) (node (node (lf 1695883) (lf 126458870415456) (lf 1695883) (lf 1695883)) (node (lf 16711622839) (lf 9371981929517390020684) (lf 16711622839) (lf 16711622839)) (node (lf 9371954918371161129118) (lf 828746999200677914) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3539277)) (node (node (lf 86871821664394) (lf 123151745187880) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111747289221) (lf 738678302235164680) (lf 117111747289221) (lf 117111747289221)) (node (lf 16711999689) (lf 7969786166841337839658) (lf 16711999689) (lf 16711999689)) (lf 1138716)) (node (node (lf 15302172834) (lf 1035951066443415596) (lf 15302172834) (lf 15302172834)) (node (lf 13758972044) (lf 6272559594774731063308) (lf 13758972044) (lf 13758972044)) (lf 2040055) (lf 918834388870463542))) (node (node (node (lf 13221601413) (lf 14227767348) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 1117009263874179130) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 765693305882492948) (lf 66526963769417) (lf 66526963769417)) (lf 3195179)) (node (node (lf 3288604689) (lf 139646432772124) (lf 3288604689) (lf 3288604689)) (node (lf 140200551833775) (lf 9372063002007264231514) (lf 140200551833775) (lf 140200551833775)) (node (lf 6913040483) (lf 6789149506826970382372) (lf 6913040483) (lf 6913040483)) (lf 3473755)) (node (node (lf 6375612447) (lf 1008916274136809512) (lf 6375612447) (lf 6375612447)) (node (lf 13893181639) (lf 909817289648668680) (lf 13893181639) (lf 13893181639)) (node (lf 130857656139946) (lf 8191246182614638837816) (lf 130857656139946) (lf 130857656139946)) (lf 15033524320)) (node (node (lf 1035923583015338118) (lf 954873077803057204) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 6493947545257412608012) (lf 16040714443) (lf 16040714443)) (lf 140204310388959) (lf 981896878281670732))) (node (node (node (lf 79791760605864921497911300) (lf 139650191573046) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339772698647) (lf 8043735289215570313288) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558297154224275482) (lf 7969885233938512265236) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3473717)) (node (node (lf 14161191059) (lf 109955995090972) (lf 14161191059) (lf 14161191059)) (node (lf 5033730115) (lf 738667307118723080) (lf 5033730115) (lf 5033730115)) (node (lf 195719848296484) (lf 7305739405685070168100) (lf 195719848296484) (lf 195719848296484)) (lf 3457383)) (node (node (lf 14966841503) (lf 1144034160575987752) (lf 14966841503) (lf 14966841503)) (node (lf 13490512069) (lf 96762392346632) (lf 13490512069) (lf 13490512069)) (lf 17114718439) (lf 116557561364508)) (node (node (lf 10920724715757726105608) (lf 1008926169741606964) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6107586579) (lf 7453223273088327909388) (lf 6107586579) (lf 6107586579)) (lf 3318163) (lf 1053965467436007520)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15704342556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719403) (lf 8633977046484216512566) (lf 3288719403) (lf 3288719403)) (node (lf 117112082825364) (lf 6789095454835348815892) (lf 117112082825364) (lf 117112082825364)) (lf 3195157)) (node (node (lf 647185) (lf 119860995244116) (lf 647185) (lf 647185)) (node (lf 135801968320663) (lf 9371972920119112007752) (lf 135801968320663) (lf 135801968320663)) (node (lf 140202833862875) (lf 6125039693076896153626) (lf 140202833862875) (lf 140202833862875)) (lf 3227975)) (node (node (lf 1252017190627065862) (lf 1117015860944044060) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 55530505150469) (lf 738672804676943880) (lf 55530505150469) (lf 55530505150469)) (node (lf 16577781927) (lf 828753596270444582) (lf 16577781927) (lf 16577781927)) (lf 3539321)) (node (node (lf 12013887651) (lf 981894675969933356) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 972886377069330440) (lf 1679437) (lf 1679437)) (lf 2023603) (lf 128652189450280))) (node (node (node (lf 1089541) (lf 426028) (lf 1089541) (lf 1089541)) (node (lf 16040452267) (lf 9150639002936354357302) (lf 16040452267) (lf 16040452267)) (node (lf 16577716375) (lf 7231862348601457147924) (lf 16577716375) (lf 16577716375)) (lf 3277089)) (node (node (lf 1433759) (lf 136354743648356) (lf 1433759) (lf 1433759)) (node (lf 1414164371814629402) (lf 9150593983432754987092) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 8191093047033168429088) (lf 53332689952801) (lf 53332689952801)) (lf 3260753)) (node (node (lf 981871590588432522) (lf 100059450884136) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 7822338331541218279556) (lf 855771894291628040) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2040009) (lf 7305793455477668479024) (lf 2040009) (lf 2040009)) (lf 1105972)) (node (node (lf 15302172804) (lf 1144042956669141036) (lf 15302172804) (lf 15302172804)) (node (lf 5436465227) (lf 7231790286609372577804) (lf 5436465227) (lf 5436465227)) (lf 17114783927) (lf 1035927978913873974))) (node (node (node (lf 882795696851353733) (lf 15435874356) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3959873587) (lf 1026943867054456890) (lf 3959873587) (lf 3959873587)) (node (lf 14564368585) (lf 792714903646765076) (lf 14564368585) (lf 14564368585)) (lf 3375405)) (node (node (lf 11879456909) (lf 128649974349852) (lf 11879456909) (lf 11879456909)) (node (lf 1564849) (lf 9371972933313251541088) (lf 1564849) (lf 1564849)) (node (lf 15772459235) (lf 747687703466000420) (lf 15772459235) (lf 15772459235)) (lf 3318163)) (node (node (lf 4228112407) (lf 1144024264971190312) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 765703198936973320) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 1071957873766563896) (lf 1957999) (lf 1957999)) (lf 15435874315)) (node (node (lf 26940786663461) (lf 1035937872303685684) (lf 26940786663461) (lf 26940786663461)) (node (lf 1071978770998051014) (lf 7305604284502109274124) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 140204243271902) (lf 981901276328181844))) (node (node (node (lf 352267) (lf 15435874362) (lf 352267) (lf 352267)) (node (lf 65425170161703) (lf 8634031099575349706824) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610245001371) (lf 972858889278717972) (lf 122610245001371) (lf 122610245001371)) (lf 3408183)) (node (node (lf 12013756563) (lf 918844280247222300) (lf 12013756563) (lf 12013756563)) (node (lf 13356277955) (lf 891789696731021320) (lf 13356277955) (lf 13356277955)) (node (lf 125909249589412) (lf 891802891542118436) (lf 125909249589412) (lf 125909249589412)) (lf 3457387)) (node (node (lf 10625756950164884652048) (lf 1144037459110920232) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829979623499) (lf 891813885987192840) (lf 58829979623499) (lf 58829979623499)) (lf 140203773485287) (lf 128652189450268)) (node (node (lf 90068884478223274941366282) (lf 1035951066443415604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 6789167508031340363788) (lf 14295916691) (lf 14295916691)) (lf 3178761) (lf 1144037459983581280)))) (node (node (node (node (lf 1335429) (lf 426024) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 8265096208204882935862) (lf 3154468903) (lf 3154468903)) (node (lf 14564352151) (lf 693635711844433940) (lf 14564352151) (lf 14564352151)) (lf 3211543)) (node (node (lf 81605370723245044590002182) (lf 128657088397396) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076626847213796245654) (lf 9371999941716876279880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321375) (lf 7231844337501482516506) (lf 15101321375) (lf 15101321375)) (lf 3457353)) (node (node (lf 12282159251) (lf 109955994976296) (lf 12282159251) (lf 12282159251)) (node (lf 117111478853827) (lf 882787994900283400) (lf 117111478853827) (lf 117111478853827)) (node (lf 127008828350631) (lf 7305793449980110340134) (lf 127008828350631) (lf 127008828350631)) (lf 3359103)) (node (node (lf 29139809902627) (lf 1117002666804314156) (lf 29139809902627) (lf 29139809902627)) (node (lf 44535388872717) (lf 130849266335752) (lf 44535388872717) (lf 44535388872717)) (lf 135255098540210) (lf 123151745122315))) (node (node (node (lf 4630585349) (lf 15033172012) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 1008916274136809530) (lf 1450033) (lf 1450033)) (node (lf 1108007568621060246) (lf 6494001592850987663380) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3211559)) (node (node (lf 1187857) (lf 136355146301546) (lf 1187857) (lf 1187857)) (node (lf 11732412989545260630046) (lf 9150639019429028773972) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510223393) (lf 7305703374689027883040) (lf 6510223393) (lf 6510223393)) (lf 3473749)) (node (node (lf 18143888187405) (lf 1026920777309929512) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172896167501956) (lf 999887084514967560) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630363545429098570) (lf 909823887121399856) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1138746)) (node (node (lf 56628540153895) (lf 981884780365135924) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214727) (lf 7969660049559096819724) (lf 5302214727) (lf 5302214727)) (lf 2039929) (lf 139647305891898))) (node (node (node (lf 319495) (lf 12214288438) (lf 319495) (lf 319495)) (node (lf 31339638464533) (lf 1144039658134208570) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885001) (lf 828743700665794580) (lf 16711885001) (lf 16711885001)) (lf 3178801)) (node (node (lf 1543675923) (lf 123151745187868) (lf 1543675923) (lf 1543675923)) (node (lf 12819243169) (lf 9371999954911015813216) (lf 12819243169) (lf 12819243169)) (node (lf 15504007331) (lf 7969759141945038684196) (lf 15504007331) (lf 15504007331)) (lf 3391845)) (node (node (lf 10805829783) (lf 1117004865827602472) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852103) (lf 891803990382395400) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503516619794991923246) (lf 891820483728162884) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 17046757502)) (node (node (lf 26940786663433) (lf 1008918473160097844) (lf 26940786663433) (lf 26940786663433)) (node (lf 101553310987325458780586000) (lf 6272613637970259607564) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1148553160883421374) (lf 1117009265149542484))) (node (node (node (lf 1400971) (lf 116561655005256) (lf 1400971) (lf 1400971)) (node (lf 101717107957927) (lf 8412697192288196706376) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410617757850) (lf 7231862349700968775702) (lf 120410617757850) (lf 120410617757850)) (lf 3506491)) (node (node (lf 29139004465171) (lf 1026930672914726940) (lf 29139004465171) (lf 29139004465171)) (node (lf 13624729795) (lf 738671705165299720) (lf 13624729795) (lf 13624729795)) (node (lf 65427854647335) (lf 999889283538616356) (lf 65427854647335) (lf 65427854647335)) (lf 3285391)) (node (node (lf 123156108132496) (lf 100059182432300) (lf 123156108132496) (lf 123156108132496)) (node (lf 99740291233317385788735498) (lf 999900278654697480) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 9372022478413690945710) (lf 9328492584)) (node (node (lf 1053937981793255562) (lf 1144040757645852724) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1744981) (lf 7969786150348663422988) (lf 1744981) (lf 1744981)) (lf 3293449) (lf 1144050654123114616))))) (node (node (node (node (node (lf 548869) (lf 475164) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 1026920777309962294) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522401300) (lf 7231979437793722482700) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326221)) (node (node (lf 81000833945388945089052676) (lf 128656283091016) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802102669479) (lf 8486511190180933402696) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451359) (lf 792716003158392854) (lf 69825364451359) (lf 69825364451359)) (lf 3350935)) (node (node (lf 10000416900) (lf 1035944469373550620) (lf 10000416900) (lf 10000416900)) (node (lf 8338874188302428700867) (lf 882786895388639240) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911075) (lf 6789194543922755797030) (lf 16040911075) (lf 16040911075)) (lf 3424627)) (node (node (lf 11208532131) (lf 954863182198259756) (lf 11208532131) (lf 11208532131)) (node (lf 129207314784459) (lf 972881979022753800) (lf 129207314784459) (lf 129207314784459)) (lf 974899) (lf 9328607272))) (node (node (node (lf 1204363) (lf 14630469672) (lf 1204363) (lf 1204363)) (node (lf 7449600047) (lf 9150566945342316298294) (lf 7449600047) (lf 7449600047)) (node (lf 14564253847) (lf 7231844334202947633172) (lf 14564253847) (lf 14564253847)) (lf 3162395)) (node (node (lf 1695889) (lf 136354072559706) (lf 1695889) (lf 1695889)) (node (lf 66524279136309) (lf 8486511192379956658252) (lf 66524279136309) (lf 66524279136309)) (node (lf 140202699612319) (lf 6789149501329412243482) (lf 140202699612319) (lf 140202699612319)) (lf 3391821)) (node (node (lf 50031738740763) (lf 139646432804904) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840344261) (lf 828746997589819400) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 7969885243834116915238) (lf 1892581) (lf 1892581)) (lf 112159246352395)) (node (node (lf 88255274378863047984037892) (lf 1144030862041055276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713566560397) (lf 5903624713299868942348) (lf 112713566560397) (lf 112713566560397)) (lf 8523800679) (lf 112159514787892))) (node (node (node (lf 4630683653) (lf 475188) (lf 4630683653) (lf 4630683653)) (node (lf 1369121227842846736) (lf 1008918473160097850) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53332287332425) (lf 6494019607249497178132) (lf 53332287332425) (lf 53332287332425)) (lf 3457321)) (node (node (lf 2214731785) (lf 116553870016540) (lf 2214731785) (lf 2214731785)) (node (lf 17114325175) (lf 9150593986731289870426) (lf 17114325175) (lf 17114325175)) (node (lf 123709958062240) (lf 891800692518862880) (lf 123709958062240) (lf 123709958062240)) (lf 3277145)) (node (node (lf 2214846491) (lf 918844280247222312) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 828752495148040200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411765419) (lf 882806687403638840) (lf 131407411765419) (lf 131407411765419)) (lf 14228217940)) (node (node (lf 88859811120685952352403462) (lf 123151745237044) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 6051225687487578062860) (lf 7449862223) (lf 7449862223)) (lf 2089087) (lf 1008916277022687304))) (node (node (node (lf 40134926016521) (lf 123157516910646) (lf 40134926016521) (lf 40134926016521)) (node (lf 1499191) (lf 8633995070778330677320) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 882786896194338836) (lf 1794139) (lf 1794139)) (lf 3375413)) (node (node (lf 10134659219) (lf 954863182198259740) (lf 10134659219) (lf 10134659219)) (node (lf 104465954111648) (lf 666609712007053320) (lf 104465954111648) (lf 104465954111648)) (node (lf 195719848542276) (lf 7453277329477995986980) (lf 195719848542276) (lf 195719848542276)) (lf 3359079)) (node (node (lf 14966579355) (lf 1144030862041055272) (lf 14966579355) (lf 14966579355)) (node (lf 48933166948361) (lf 882802288551657480) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718443) (lf 8191327255104513048646) (lf 17114718443) (lf 17114718443)) (lf 100064886702108)) (node (node (lf 31339370061833) (lf 1035944469373550644) (lf 31339370061833) (lf 31339370061833)) (node (lf 6107603027) (lf 6125057699778824273932) (lf 6107603027) (lf 6107603027)) (lf 3187075) (lf 1144034161448697946)))) (node (node (node (node (lf 286739) (lf 15033171996) (lf 286739) (lf 286739)) (node (lf 1351104630041640972) (lf 8265042165009354391606) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 118761551708356) (lf 6051225691885624573972) (lf 118761551708356) (lf 118761551708356)) (lf 3260687)) (node (node (lf 918813498284261508) (lf 126457528238156) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015642742935) (lf 8486529204579442917448) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913288357382577569822) (lf 882787995705966614) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3342661)) (node (node (lf 116558232961156) (lf 1026943867054456860) (lf 116558232961156) (lf 116558232961156)) (node (lf 55530505183301) (lf 972858889278226440) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911047) (lf 7231952430489609371686) (lf 16040911047) (lf 16040911047)) (lf 3408249)) (node (node (lf 11476983971) (lf 139646432919596) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478226456714) (lf 999906875724562440) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1666396739890462770) (lf 123154631229480))) (node (node (node (lf 1597587) (lf 15704342568) (lf 1597587) (lf 1597587)) (node (lf 16040468655) (lf 9150593966940080570422) (lf 16040468655) (lf 16040468655)) (node (lf 14161600663) (lf 6272631656766815633428) (lf 14161600663) (lf 14161600663)) (lf 3490077)) (node (node (lf 1302663) (lf 128657893703776) (lf 1302663) (lf 1302663)) (node (lf 16644513974) (lf 8412724220483030745172) (lf 16644513974) (lf 16644513974)) (node (lf 1843297) (lf 891797393983979546) (lf 1843297) (lf 1843297)) (lf 3178833)) (node (node (lf 981871590588432522) (lf 128649974415400) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311429) (lf 747685501624123400) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040037) (lf 7010591503803715354666) (lf 2040037) (lf 2040037)) (lf 1105960)) (node (node (lf 125355399856260) (lf 1053965465221333036) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713499443340) (lf 6493920523659648335884) (lf 112713499443340) (lf 112713499443340)) (lf 16712130743) (lf 981884783653765174))) (node (node (node (lf 11074183301) (lf 14630469684) (lf 11074183301) (lf 11074183301)) (node (lf 3691421747) (lf 1144030862041055290) (lf 3691421747) (lf 3691421747)) (node (lf 1549291054346960968) (lf 7969759133148945661972) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3244331)) (node (node (lf 5436088337) (lf 100059182366748) (lf 5436088337) (lf 5436088337)) (node (lf 140200551833759) (lf 8486529217773582450784) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181475939) (lf 7231871364596804927524) (lf 7181475939) (lf 7181475939)) (lf 3490139)) (node (node (lf 2080595991) (lf 1026930672914726952) (lf 2080595991) (lf 2080595991)) (node (lf 15503794375) (lf 90165322481672) (lf 15503794375) (lf 15503794375)) (node (lf 130857655943338) (lf 8781541992974418231352) (lf 130857655943338) (lf 130857655943338)) (lf 15301927012)) (node (node (lf 1035927981061849222) (lf 981894675969933364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 6789095450437302304780) (lf 14966972615) (lf 14966972615)) (lf 140204310388927) (lf 1053954472319729740))) (node (node (node (lf 9740205152083120300038) (lf 14227767354) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 34638307680295) (lf 8265096218100487585864) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558297154224209946) (lf 8191246162823429537812) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3506485)) (node (node (lf 10403111059) (lf 123151745237020) (lf 10403111059) (lf 10403111059)) (node (lf 5033746499) (lf 765688905285599240) (lf 5033746499) (lf 5033746499)) (node (lf 15369789637) (lf 828752496758816804) (lf 15369789637) (lf 15369789637)) (lf 3359083)) (node (node (lf 1318945) (lf 1026943867054456872) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 972874282441244680) (lf 14564270279) (lf 14564270279)) (lf 16040911023) (lf 119856096296988)) (node (node (lf 1400875) (lf 1117012562409111604) (lf 1400875) (lf 1400875)) (node (lf 1745107) (lf 7969732107153134878732) (lf 1745107) (lf 1745107)) (lf 3326211) (lf 1117015861950873696)))) (node (node (node (node (lf 1106053) (lf 16643981340) (lf 1106053) (lf 1106053)) (node (lf 3288719399) (lf 9150485880549023481910) (lf 3288719399) (lf 3288719399)) (node (lf 118761551593620) (lf 7010456383720266088468) (lf 118761551593620) (lf 118761551593620)) (lf 3227925)) (node (node (lf 385055) (lf 123159530176596) (lf 385055) (lf 385055)) (node (lf 7010591510958326464662) (lf 8634112164368642523208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195679) (lf 6272613645666841002010) (lf 123710025195679) (lf 123710025195679)) (lf 3260743)) (node (node (lf 1252030384766599174) (lf 1144037459110920220) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 97926090784102505085681668) (lf 747680004065902600) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15503777959) (lf 7969822193439333613606) (lf 15503777959) (lf 15503777959)) (lf 3187075)) (node (node (lf 15235113123) (lf 1008916274136809516) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 999907975236206600) (lf 44535388921925) (lf 44535388921925)) (lf 1859795) (lf 136348770959400))) (node (node (node (lf 872488965) (lf 13422362668) (lf 872488965) (lf 872488965)) (node (lf 12819226791) (lf 918844280247222330) (lf 12819226791) (lf 12819226791)) (node (lf 16577519767) (lf 7305649324896429572116) (lf 16577519767) (lf 16577519767)) (lf 3178789)) (node (node (lf 1695903) (lf 139653278580836) (lf 1695903) (lf 1695903)) (node (lf 1414162721943142426) (lf 9371954912317672259668) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510288977) (lf 6789149504627947126816) (lf 6510288977) (lf 6510288977)) (lf 3293521)) (node (node (lf 18143888236565) (lf 900819985864507432) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412634141899923931268) (lf 891800691847462920) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136354878750920) (lf 882802289357127728) (lf 136354878750920) (lf 136354878750920)) (lf 1138740)) (node (node (lf 1368103) (lf 900819985864507444) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 7305577262904345001996) (lf 5436465223) (lf 5436465223)) (lf 2023655) (lf 1053942377691824182))) (node (node (node (lf 1105927) (lf 15704342580) (lf 1105927) (lf 1105927)) (node (lf 12282388643) (lf 1035951066443415610) (lf 12282388643) (lf 12282388643)) (node (lf 16711885013) (lf 7969786154746709934100) (lf 16711885013) (lf 16711885013)) (lf 3391789)) (node (node (lf 11879587985) (lf 139646432804892) (lf 11879587985) (lf 11879587985)) (node (lf 1564833) (lf 8634112177562782056544) (lf 1564833) (lf 1564833)) (node (lf 15369789635) (lf 7969741127546529169444) (lf 15369789635) (lf 15369789635)) (lf 3342687)) (node (node (lf 6375596055) (lf 954875276826345512) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 792724797103849480) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324327) (lf 7305793463174249873470) (lf 69826438324327) (lf 69826438324327)) (lf 15704612970)) (node (node (lf 31338833174565) (lf 1117002666804314164) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750412361) (lf 693631313797922828) (lf 53331750412361) (lf 53331750412361)) (lf 140204243271870) (lf 1008922873824018516))) (node (node (node (lf 614411) (lf 16643981370) (lf 614411) (lf 614411)) (node (lf 65424633159703) (lf 9150539933640156676168) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060489244874) (lf 999880487445594132) (lf 122060489244874) (lf 122060489244874)) (lf 3359035)) (node (node (lf 14161240211) (lf 954873077803057180) (lf 14161240211) (lf 14161240211)) (node (lf 13624713411) (lf 675621309442588680) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 7969885242734605287460) (lf 1892455) (lf 1892455)) (lf 3162479)) (node (node (lf 1297089471455674384) (lf 1053967664244621352) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 99739700883462732043010058) (lf 909828284765110280) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407411994799) (lf 136348502523932)) (node (node (lf 90068884532267570048622602) (lf 1117015860944044084) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1794259) (lf 7010528436916257636364) (lf 1794259) (lf 1794259)) (lf 3211529) (lf 1117018061242564708)))) (node (node (node (node (lf 1597573) (lf 12214255656) (lf 1597573) (lf 1597573)) (node (lf 4228243499) (lf 8486457137089800208438) (lf 4228243499) (lf 4228243499)) (node (lf 14967054535) (lf 6051252713483388846100) (lf 14967054535) (lf 14967054535)) (lf 3227927)) (node (node (lf 1187979) (lf 136353669906516) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651826838) (lf 9372062992111659581512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862863) (lf 7305631313796454940698) (lf 140202833862863) (lf 140202833862863)) (lf 3162443)) (node (node (lf 12282224791) (lf 116553870049320) (lf 12282224791) (lf 12282224791)) (node (lf 117111747289283) (lf 891795194289242120) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 7453367402570055188518) (lf 135805726941351) (lf 135805726941351)) (lf 3383707)) (node (node (lf 29140078370853) (lf 1008922871206674476) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495239061920104516) (lf 999917870841004040) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2023543) (lf 123154631229484))) (node (node (node (lf 1409392645) (lf 15301640236) (lf 1409392645) (lf 1409392645)) (node (lf 26941055115281) (lf 1026930672914726970) (lf 26941055115281) (lf 26941055115281)) (node (lf 1108004269683425430) (lf 6789149498030877360148) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3227943)) (node (node (lf 1140957193) (lf 139654620758136) (lf 1140957193) (lf 1140957193)) (node (lf 11732696719070832476190) (lf 9372062998708729348180) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123710025179297) (lf 792721500716531744) (lf 123710025179297) (lf 123710025179297)) (lf 3490133)) (node (node (lf 1279039888305635348) (lf 1035927976698888232) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1630279) (lf 1071944679626637320) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098538) (lf 972874282441506864) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 13422878792)) (node (node (lf 56628540203047) (lf 1008906378532012084) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 8191020978444014092300) (lf 6375989323) (lf 6375989323)) (lf 8121147481) (lf 954873077803057159))) (node (node (node (lf 581639) (lf 109963377180726) (lf 581639) (lf 581639)) (node (lf 1387139475112869924) (lf 7822338331533634011208) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 123709622493385) (lf 7969822183543728963604) (lf 123709622493385) (lf 123709622493385)) (lf 3211569)) (node (node (lf 1812111379) (lf 126450682724380) (lf 1812111379) (lf 1812111379)) (node (lf 1515697) (lf 9372063005305799114848) (lf 1515697) (lf 1515697)) (node (lf 15772442819) (lf 8191120070829955956772) (lf 15772442819) (lf 15772442819)) (lf 3424613)) (node (node (lf 12819112095) (lf 981901273039798312) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453641) (lf 91264834125832) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584176538449985582) (lf 7969885260326791331908) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 17046683659)) (node (node (lf 31338833174537) (lf 1035940071326974004) (lf 31338833174537) (lf 31338833174537)) (node (lf 12396576851988690042896) (lf 7010483400919983849484) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1040505) (lf 1144030862645379156))) (node (node (node (lf 1663115) (lf 119860189937736) (lf 1663115) (lf 1663115)) (node (lf 101717107957911) (lf 8486484168583169130568) (lf 101717107957911) (lf 101717107957911)) (node (lf 999919527894007962) (lf 8191093041535610290198) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162431)) (node (node (lf 29139004465157) (lf 1117002666804314140) (lf 29139004465157) (lf 29139004465157)) (node (lf 14161600707) (lf 747678904554258440) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219142) (lf 8781650068370359042084) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3309935)) (node (node (lf 1335331) (lf 109955995041836) (lf 1335331) (lf 1335331)) (node (lf 113813212455107) (lf 1071957873766367240) (lf 113813212455107) (lf 113813212455107)) (lf 1958065) (lf 9328558120)) (node (node (lf 128654538793098) (lf 1144050653250650164) (lf 128654538793098) (lf 128654538793098)) (node (lf 48933972254741) (lf 7231952416195958210572) (lf 48933972254741) (lf 48933972254741)) (lf 3326217) (lf 327708))))))
set_option maxRecDepth 524288 in
private def p25350 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bf431a45e98e3217a2345c7190d15163e384858e8bdf1c142c740158bde00522f5c5eb002917a62f480148bcb179400a4171818e01640b842bd8562054410f82bc9b9701746e54ded81c2016c6f64e1780c6385a6d9c5ad1b65366603e8d989b3701f46cd4d9180fa36421c5c07f0715024e03c80929adb018c6b641cb80c6072a1c6c07f07190e4603f839083a7018c0e941cf80c6073a0e6c0630399074603181d083f701f40fd41fd80fa07f20ffc07d03fd35be03e8d6e840301f4100435380ca0d4a090c0610241023e03c808e812301e4048412f80f604ba096c07b025904ce03d81329ad7018c6b5417182e201a2739c15d0c8301843204e4b89720da47254e7189be00ca737c20f0cda196638186588bf317e43858661048d38360648e0c811b01e40464e6d80c205740904241843203341204e6b8d5e0f82734c04b1ccf01e4069808c9ccb058425f817c9cc716442a846819bfa1a02730c3f708f9397e2b385da8d0b1b54342464384da190a352c6870d49189e38b86269cbb03740894e59830e08e4719c0631cb135c60ae80ba8c9b19340fc460f80fa35c204ec60f0139187e31d80888c331bf430c460d80b2027402c860d0e16187c71981129cb70d7c1ef4e598a22073272bc0751c21379e34885f48c1302746f386088be3016403b85f11c79389671281769c6b0bbc71a41c5838a02726e5c21d1b95395634986a18e321a82729c07d045202ea1c7c07f071d394602c809d0c121c5c2fa806d000a3732259c0d702f9122e259848a9bf702746fd81148d2b0274304860d0e2e1c2c2fa869500d6001c1a2439380fe0e4a727c063045602ea726c36507b9392e0378e1502ed391e0a880731c8d392613986429c8f03841398e109c7738ec1c94e4589f61842721c39507bd390601b80888c23027430886d50dfe158271ec3b500b20bbc71e4e3f80b238f61af83469c7338e404e4e3b804a02ea6e8cdd1013938e63068e1300d9184e309809c9c6f016408a4e358a760df2719c267039538c670986b29c5f182404e4dcd9b9a070a701c05903b200ec0344df9896a0f8a6edc5c90ac1190e02c8df90daa190c0e0800f000a376a6fcc0590bfa188c70141c59bf20712341c6fd0d05377604e8ddd02ed38b632e82469bc7005404e8de30bd1194e36a86529c57052c6bac4b51ae91a36385868c8d371a1c34d4daf9b5e386231dc63b0139182e305809c9aeb0ee404e83e31aea18220b8ce1502e137be0c38dee9c53384c30241f3856207ca713c5e3151936fe0318dbe8cd31c6c3344e259bfa18ca711c6b90d0e181a702c07901aa38122f6c5ed0d71388644e81011029385e11581ca8c8f1c0c3234ae59c2e2b926dfc22b1b7d387e308809c8d771c6c35d4e1d84a2098270dc25105693866128825e9c2f178c56e46158c2a1c642fb4e0f84a2383a326c09d1bc61932325c7170c9518fe385863e9c2b18cc709c70b0bf1383602e81dd1c19384602d8df69c1f097c6d382b48cef1c7c33b4e0d807201a2334c66904bd180e38c86029ba7163c6e986da9c0b012c046463d80ea01740c28e0503ea18f4705c7190c9937e66fc863e9beb0174702463b8c121c5c30045f18d3617b604e85f10c25179e31d86430bce17b42fa86991be93826306809c9beb37d40364e078e161a52702c1850385380e03480030225380612086030e32197a6ffcdfb013937de6fb809c9bfb1c2c30f4dfb8c3e37e6385860c9bef183c6c381128cc717b43314df5800e0d1a6e1c0791b85186e38b861a9be7016c01d80c71be301a46e2c09d1b8a17d26f7c23700c60a040e5462b8dfa18aa4bbc1a512ed375e6eb863a9bdb053c0894deb846e0a726f4c7170c7518a638c86289bcf179c35783de8d231c5c3484de5813a18a46f1c7190c15378631881729ba337443084ddf813a37766e28630826301ec098464181ce0482310c6210dfa19026edc11300d2376630d8dd78e2e17d26eac7190c29374e38f8704836b01f40da4d8180fe36026e8c1c11b9f17b432146f18e361bc26e6c643013a17b430841b5846607fa0d6c1ad003a06d209ac07b0269372e0c281c0826b03bc09a4dc98482371e04e865d1b8b1c5c3044dc3809202326e0c063046e36fe0c381ca9b7b007c01881aa9b77076c2804db980f604d26dbc56d0bad36d6192840e9b4f369c33b4db388ae17126d8c191032616726d7c70f1b5b1c6c3344dab8b5e0ab42e24da9831a00ca339c71f0ce5369e38f86669b4b0f9c20147078e0e163a367c5ab0bad1b262d585710bad17ce2f986c908d519f636786d90cf9368e38f86c89b4311b42c786cb0e221c1a335c7110cd5367e125824901753676016802f09c5366e11981fa9b3308c40fe4d9786560ea26cac3870751364e00d802f066936460c481fa9b1f10cc21580f89ae70bf46b94d8d80fe0f2417e83928cff1c5c33f4d8b814e02dc0be4d839b0610fa6c4c6971b0f1bf43104d8586a61424289859c9b0705842d984ac831b062c0c6859c887716dc21d806507920d4a6c0c3cb072535fe2e184649afb0f4c05d4d7b8b22165c21e4d79876a0f82368c7170da135de2d585c49aeb1c5c3574d7380fe0f241c544418882164c21d4d71846a07fa6b7c18f03f51b7638d86dc9adb14846b5471d8e3e1c72097c0f7025d0fd61f983f5006535ae0c7823103a5) (q (ReplayFast.packedGroup 6 0x4ec6114bdd982601e403e8bad026e2f725e6c07900fa01ec0928083194a2f341018bca982f305c3ba4f67899e07c429f4747804e0064083874708ae3bb27afc07f00f63d7a3a3c7471ece1cea3a3c72d0e6e04043a34f678e5a1cf40138019020e02ac01481cb05463a74730825500f61cdc3a48261024a199c6048c110cee09cc15a4f6588063d8e1308f618ce21b02652c07900fa01ec5e38ca3040a32927afc3f108f93d7664d8273181231e409e8bc29d3b02a474e4f4f89021762283c5070b39326e03c807b192a304409e8bc88cf707c415b853f0dea19ea64bc1a11e09304e03c807d00f62f2c64b813d182532663f382bb0f5d309626784e8982f04943f14bdf80fe01ec1fb84a308fd1e9603f807d1d111e1603c807b17be305a3bfc77f0f0a1e925efcf4f184a04ec5ef4c17982e326a60ac07900f632645e7813d18293d6e15487628f0b0aac3c2477f854e0aa43bf4f598bc61dc2730c07f00f639827abc03700d638a437f4f558bbe1ee27a9c5ad0b892f5e09e813717ad3d462b38580982f305c09e8bd09e9f04dc09c8bb29e9b08c40c781cc9e973764089496384563d124abc96312ae0c3c4a44f49832a065c2ce4f4780ea085470f4f45830e07322f2c05d03021792750c2f51d413d0e1e082ef09f60d2a7a0c4fb06913cfe0708dfa9e7b3c041c94f3b80ee0efc36c4f39844605647044f378962123279ac53903f93cce06b8f3182be02ea797c0d71e5b058405d4f2b84523642794ccc11e4f34cc16e8d409e4701847914f2587320e5c5da4ec19d820d12791c06508813c861e885d49e3f034c5dd4301883e0c042ea851906a53c7601b8399010d3c6e1af83489e33013c0864f1781960ed46fd4f158a76157a789c07d046602ea788c54d1b1918561b383ff0c2a01aa787c0dd01c22e9230ac61502053c362f485f69bf7016c6fd4f0b80a600ca784c2150306080c0fa4e01841238040444efd87923bf26ffc1491bfe0462783c45308b20cd2782c4cd09d13c0e37386da9e030fdc23c411181d204b2085c1110036042a77fc2351b213bf617e8352867b139c36f86f286670ccc00f833c9df719c412f4ef987e2104277bc3f108293bd619584149de716ec2214ef18b760a6a777c3ef08253bb61f784109dd71bbc32a4ee9865613d2773cda71c393b9626a854a9dc7136426b80329dc30fc423b4edf82ca04b276ec57301753b6e1198d909db3094415b4ed7831207f276ac4cf0a813b4e02e86991c0e373c704800b03853b4603c80d301753b3e00d81aa9d9b01340474ecb871e0e4c17b83b09d93013c0d84ec78c061a4a6f3c3471bce01b2300c61b0c013b1626d854a9d8700f41ad83471d83379c0354ebf81de39b275ec3f708ed3aee0b180ef025911ce239812e9d7316cc2eb4eb782c6048275ac15504e6044a759c3f7092211da758c0e91d5f056c0964ead818a010c1ce80889d5704b409880f708ed39c62708e709d53126c26042ff86020bfc2ce4ea78d360d12326c075043e0ac43264ea587de103a365c6f70d9611aa751c5710ba9375e0c08e031bae0702750c36d06a53a7e1dc86d89d3b009c0904e9b80c205a405d46fd809e1bf474cc02d020d3a5e2d9849b0bb13a5601b8365073a01ac749ce29010d3a461b4806b1d1f17fc35c83e29d1b05ac090425d84ba20722bcc5790ba93a2e1ce83de9bc3186c6f04e898ace153a6b8c0611ae135f60b68d7c9b6b11541f78db49d0f0bac1a24e858ad202ea149c293051616726bec23b1af93a0e26a85509d0313c42ce4e7f84a20aca73ec39d010d39ee01881b08bd7361c2f54e798a5e06b273ac6d90c2617d434d8e749cef0da40374e7580da001c1a24e6b8daa157a72ec18d0365396e709806c9bf303241b48df89c9b1b647354e4b8b661752723c2f506da0ce2720c6af07b938fe27983389c6f0bd419c429f853e17f217cc2fb05f2167271ac1530db138be0348dd91bd937e61dd83de9be716cc24d85d49bb70f9c1868400853f198c1214297852e165414f460d80c618326e6c3c71bb5361602c8e4a8c3f01c430f471f80ba37320e2c05d03891c6e0328d848e33034472d45f1877a17c22f3c05f0bcd1c5e0a48df2887710ec21e41f380ea07ca388c0cb1c991c2e1dc8df88e1301dc71a47078446391a382c1491cb91c0e0a48e368e030edc71f46ff80e2390231ec21d0c791bf602781aa80db0164036406980b201a2035c05900d501be02c806e838301740e0408980e202220fac07503e904a60398128825701cc095434780be0d1a042c07101090de603b8378868b017c1a2434b80be0d2a1a4c05f0691071e02e81c6838701740e1411580b6045208bc05b022d046602d81188227016c089437780ee0dda1bdc07706f5021e038808683f301d40fc437d80ee0df20fbc07503ed1bde38887068dd71c4437546df8e221b7a353c71b0d4d195e38d86568c5b1c6c31646c58e161b1231cc70b0c71185e38586168db31c5c71745e58e2e179234fc7170ded1a2638b869e8ce31a24338465b8d12196a324c6890c911afe36c86be8c5f1b6431746f58e061bd2376c7030dd91aae38186aa8d3b1c0c34e46e18e061b822f7c71f0bdd1bbe38f86ee8dcf1c7c37346878d0e1c0236bc6870dad1ae634386b88d1f1a1c34746d58daa1bfa369c6fd0da51b1e37e86c68c6b) (ReplayFast.packedGroup 6 0x14d4397806500c6009400b873f06be0d9429783391a3a077c6a1474f8a6a1cfc0328063004a005c3a285290a5e1cbc3a983390e9e0c445b98b8916b6076c27d8b670afe2e426d0c0651b423b0e1af836518c536860328b0796120d5c5834d278a5e0ce2667c6b907bd1cd613987b48a67349c39f8dab1d8614cc2968ccf0e69359e29a873e9a4f3b0c6428063002e008c5cf8f530b5a34bc6938b610e5e14bc0d88b5103aa2dbc16c857f0d9d349e6d5806500c60d7c6d08d26973f01945cf835f1acd3b0e2d68dab1dfd34261758ec299a301940318b5d19a2078c6844db783aa07645b7426b84d63c12698c065174213ec5ca4d2f816602bc03280611a5e12b2642c5ad1a6232141568db71dfe14bc39ac7350e5e018c00b802303621d3c0d18cd69dff0194030843f1d3a0f943a58745088e1cfc29685330e5e1ce439a874f0ea63bee12781a3099a3c142d48dd29d3b019403083ef087d398e0838ef89cb71a2c18b4db79a620ab46d0c529199f1cbc66787389a6332147a94d2f87ee10fa681c021002e0422675c1c70c42044a670c0af014205f2642cc850e9617843ae4c858b863212667c1bd0ea532a67b08e1c990b32142978b7900c6345400b80230e5e07640d78cee993707740ec8ce0993307743974c85982a31f639c8c798e5e0a9439a4c4980ca2dd40ee8d32982f005c01181b0982b018c03082c7052d30262fd869706be0d14003806a980f085c38f4bf78bce070a5fac18117bb08940e14bd187ba2f3e72d86b297970f441a94bc58a2e3d125e1c5d30af920461d387fd85ee0e2a3fbc0df027604a23fac5b50bad1fb610d80c31c111f8e6d881ca8fc311a409547dd80b6055c70f47d9860a16723eac4751ae51f3e10e81c68f9b3db42ae47cb8662013c27a47b98f5e16723dbc17b09891ebe1e68543060a0e323d6c49b0deb114c26046cd8dea1b323d3cecb07591e9637786668f3719c438a85c08f17214c408810111311e2603181cd005202ea3c2c255024a36823bfc56d0eeb16c42ea477387de1dbe2dd859c8ed30c443b0c4cf09cd1d5e2c285871ec91d262da82c70bb11d1e1fb84771dfa110a3a1c30f09cd1cf60af8f128e7713547418eff0a951cce2dd8438867b133c19e853c8e5b013404945759a02344c29d8d1a875f133c274826b9df61b92087c73d0e760ebc08787330e5a1d1c3b78e9d04d6049403d80791eba020c7b4874284d71d1c3b78e9d0aea09ac0f887570ec2171423087488ec301fc03e8e628e93009c00c81090e923a7405580a900fe01ec609847b05a212fc3c2457585761d8415c876f193216ac3ba85c5097e1762135c76f1d3a02ac054807d04d60b44609874884d7340c642826d1a5d043e1d7873b021e1d1c3d087791ed23a7405580a900fe01e403e802900f61f44041876903e21fec74187730fca04947ae8bcf1786074c13584db17a2154c2ba82d08ee71fdc3e880ab015201e401580191ebe304c3ee833b05a21ff418982bb180d1da674e80ab015201e403e807b17ea2f2c5e2812504d61f945fb8c1305a10ebe087807f00f201f41d787a10ed23d7c3f28f690fa21dcc3fd81f106ea2fe404187788ee7043c1d787470e761da47b48f5f0fca1e843bc87d11d3a02ac054807900f6020c0928bc3179e09ac3d282d117a11da67b487688ee30ae43b6c5b11b6d1dae15c85d68ed33a743a3810f0e760ebc3b5876f0a621e5c3e887dd0f4200ac00c80290fee0cec0d7831303421da23b5c7d10fba1fc4055802b003200a43e4833503960f641868d21191e09b46a3476999d631f41368cce8ecb068427643af8e8e36cc3a3877f0ee211741d787690eda1d940158019005214bc3b98339035e1d8c18881a119e50ebe3b4807f00f200ac00c83d9075e1daa3bfc7470ede1cec74e80ab0152027c01380191cc205f408487890f0a049416887a50efd1e2603d80791eba326c60a826d18f230223bfc0a9013e009c00c879b1b6605f408487e288bb11747a94775804e006408387848edf02ac01481ca875f14bc19c83ae8ecf116c7a9410f8e66178c08787670f661dbc3d78c131ea91dbe092807900fa01ec2ef87b90f4a1edc0f88bcb01063da43d6410f8e8e1ccc2f1810f0ede3d7c3ba85df00f201ec7b4878901062f743bf8bce8f131f3c3d287d28eeb01f403d81f10f161dd41538ca91ed21f323bacf690f4d043e74e87470e66178c013801900fa1dd42ef87cb0f121fd43d287ed03e2043c3d48101054e31223c4c5df0e8e3a743c4876198261d823c4c5df1ed21e243f387d3024a1f523c4c7a50f121f5460b81f10f151e2603e807b0f9a1e243e781f119511f560558079005201ec0418d308f97177c0558079005201ec3ec87e11ed2304c3e587d501060494698c1cb1eb91dd63a3876f8ee2177c3bd8f6918261dac3b78d310f4a1dd2698c07f00fa07c41ba8f5b1a611e2615487888f1701fc03c807d01062fe45fa837505521e2a7aecbcf178609b45e44bdd824a305c3d287e68f0b2f743c282b11eb93dd62748f738dc219b27b8c24f04c12fb6041837517d93dbe2298eec9edb1b5470f4f6b983e04e45d44f5d80f201ec7ae878498f304f463c47cd8ed604943e647478e8e0aba7b4c07f00f20eb2652c1a118491f8e3b787e3184707c45ee4c1380fe01ec24a847a97bb01f46098bdd0272))) (q (ReplayFast.packedGroup 6 0x2c8625a8b248fb704f406080868e8b01943a28b9500c601945ae8061163e02bc05080211cca2e5c17282db16d22e0c5c980d107721c1c59047458e8a111c170806500c2111405780210fb61d2c5958441092236e23edc065166e04dc3954745888a03ec77687448faf1f5c22687da981b0b842644c0b807e04ec0814b27815e00840964b21825a2caa57cc0cf00ca018458f814901ba018c5ae8b2102e618cc6fe8eb515f12c860328af5827a187c57a4af985a62e0a39ac59708290d0e1f7841484e30d0c138873515f12c2e76f8b269613018458e8afb86ae2c8257ccda116191c9e00b802303550d0e39383650686019439a8c6a95ef16dc221472984120222393c2710686019439a8c628da3122436b862486870d7c1ad82710e6a319a138c01706aa00941a18e9d1a06170c19a840904e212040328061088616ec15743439d3a2be436882710e520f0c681806300c22c346068c4302ae0d0c5dd83a718e60b7c62a807700ae354a1a1c39506860b7c62a4343817e00dc0318c4300ae005c01181dd06862e7c61c46d18e520d7c6818271072a0f0c3938f3f00c22bdc0ab80b300ae0b8457d80cf07c21abc3688f3b0db21224585807108ce204457347279d3a340c394835f0b861c9a394cd0304e201947ad8c6b0e5212bc25a8ce118511ca60328b0918a6018460581570772032c0318c4106aa015c01280170e523d7470486130c7e1ae46308337072a0f82630c4f3186e07640c08717038230a413982db18c11ca61aa872900ca01846058b0918a6055c06580631882120402b83951eda2edc1d38c6908ee3cec1f885f517aa380c61b4f6d80ca01846058b0918a6055c1dc80cb00ae01c47264f658d720f82638c3a7011d314e03180651882085c1128c530afe31c27aec0b300ca01c403b8bb7102231a27adcaf91d393bd6360867104c9340e74e80651a0610345818c5b06be3172681ce9d1a062be462e4d039dea0d7c6818b02891b189436b848c9deb3a740328af918b53a761388e6389023c8a6a9c0c903ba085c36c8dfb0bea000c0344b7b80ca2dec6a5cd4b06c20d7c6a94d4b9a960da46a44e45830a1c7a6fac2651baf3dcc2764cc5843a37d2661c1d91bad31de11e81dd19a12dee0328b7516f60d745bc4343842e060410483428c3f028400b808c8687187c04483430c0a31be31f81c2980f07546034c6d8a8e07f2589ccc306be331257cc40d1a0509c639a827109fb13f43a5427184e201945848c6b06d201946378c6d18b6170c3ac849b1a611ca60328b091b42018c6208355004a005c19b84f3186e0764397427184e213f43948af8962307743c64af986b60d7c6338af918722c162798c1695f3018c62181d90f191ca61aa827106b60d841af8c771ede018c0308491181a310c6338c7517aa12fc61c87811856307406380e11c063764381427184e214cc22d8e6284e32c4427e8e4500c62bfc0308af716062c3c20c842104e2124474e8afb161a033c1db878115f21c1c1698b0484e3018c57f806115ee2c0c1aa80570e521fbc5868da1076e3d6c7ae827116263bd427b857f1602018c57f878d0a6e07542798afc9deb1ca477a87ea9ebb033c0688afb05ca2c027adc06115ee05540a48b0505b62bea77acf3f00c62bfc0308af700ae09c477a8b13049a141a79fc06315fe089410b8b130afe2c0277fc635029205da77ace091c0e0d2c00882f305e2384413b8ef484e313ec1128e091c0e0d2c00882f305e2384413b82711deb17042f7870c9d3b12fc731cb0f1c8b0d7458647e98612132c27784e70fd113f62578b2489f31a5c7038d871c12002408a40e58b2e164421f40e3842e015c3058c070bd213f427c80e301ca17bc38685c10eb138fe1118e489ba31d64698c5df0eb934be6a48c9f86b6351a5eac025002e38fa5cfc4f3035d2e465c88c9f02762f8a5c8c13d026e2f525c7c61b02252e1e39186d896ef0fbc77a4b29870e152a592c5331647178c3ac47f988ea1e022e6c06507ae02bc05084bd02fa2cda1ebc35706be0f5c1ed8533016602bc01085cd171e1fe459184ad164a36e45944b258b8e018458e806316b6015c039814f0e0e2e042e98b91044a3912591c3f10e6a10523fcc35706be0d745c6835508c918ee17783768b9b0d54299863b08ca17323dac14f1e7d1e0605780211b711736012801706aa18ec19c84f30a4e0d7c1ae83d707b614cc0318061173e2c8c5b08b7b16a2173469785bb05a62e1c13987b50f0234c40ea857f16dd17360318b610b9a2c942e98d310bc61fe2592c06316c206040308b2300ae2e1c2eb815504e6088c2bf8b6f03aa1c8c6e8463b86ba18ec5cf8b7716491cd60108017020d17360318b6100c22c8c2da85cd0b6217446988735170d2dde2d98e9c964b02cc0578021002e398c256463b881a18ec1af85330e4f02bc0508021002e0b84046812d0e4e2ba63bb8afb15ce04e457c47778eee2bac09d8b248eef04f409b8ae88e4f178c3bb463b86ae0d7c1eb83d907b602bc050806300c2015c010801716b22c6c5b9840d16061c9c77f808d025a2bcc593803f0276021c0a7863a8e4f01c403b872715e60e9c5bb4f558e4237ea77fc225042e2dfc2bf8b649bcf350c5ba474f802600146f345338a66170c29984570e9d321626684e68e9f32143a74d4386be0d946a14c85990a) (q (ReplayFast.packedGroup 6 0x378a011c4fb17b9005e00b81a700c205c40118271160a2c52138c061002e069c13b82df1632018c58b81d50e5d069e00b817100c20d7c13b81a705be321a0d3c01700c205c41af80631932320a011c06116120d6c1af8c8e802f005c1eb827704e20d540118d7f01f60d0a011c3d704ee008c2e18758804709dc2ef875d1d2e126c16d84c4802f0f5c22282770612008c2e18759002e0dac34e87131646177c2e0874b0eba168c3a9802589361dfa00bc3d704ee170c05984af002e031c138814901ba389408a401786aa009400b81a707c20f5c13b85c304e202cc27ec0fb1edd0f862938338834f09dc17083d704ee170c0118309088a05c413887590ea6168c2e087130d3a13f41b540e387ce1002059cb230e95008e1eb8025002e008c3c6874b1e0e0e5413880230f1a033c0a48171076e037408a8f650c49015e0c08c06804705c41af835507ae09c413b80fb0166008c6708aeb0b860b7c2328b3116560e541d38b77167201dc1778057182e2cb202bc17106be018c59780d107ae09dc2e183b7088a09c406e8045030207542f280e30d5e055c2e683e0804702cc0b8827704e20b841af80a1002e2bac047835f004601145828b2c80470d7c57583a716720bbc1ca8063165e0edc06e80231b2e015a011c07705be2cc406884af07c21ac460b8022816705c41eb827101ba09dc07d803f016617447b78355004a005c0d38081075917461eb827102e209dc05980c5007e0d7c03185d10c3e0e541958ce1165e0b7c60b8b31165a085c0ea8e008c3f0d542e8802504e205c413b803f01ba005c0d3c33709ca01c41af806319c22cbc27982df165a2cc40c0821703aa08240d386371bd217941a081c28ba309dc170827102e20d7c04084c50ff21742059c08106be02cc17084c50922187a059c3551afd015e1aa8025002e0cd41ca83b701ba02cc0588057167201dc1778bd505be2cb459880450302034410b80151bf61a6c352815702aa3d0c1a58379167a2cd459f84f70a722f0a2f4c4751b71008e03180570d4217a41bc853900461c940c2818316811c960318b5503022d0a011c0b1004607f2390c149019a37ea382c1ab09e913f61ad835f007203740328063162632ec3828be5160a13f465947058e0a2c14659470580c632ec01c805703022cac1d382df199232fc03b82ef1e1a383227ec18103b201c405f8e030bea186c6f485e5022a0d0404b81c287af13f40b883d706be0d8413b84c90e0a0b9469f470580c6326469544fd9cc613f21ebc27101f60f5c382817107ae0d641ae8b8b04e203ec1aa87210eb2009400b8f6f1a4d1c861eb827101f60194030844b08823dbc24d85df0fbd1c16032806108823bb424085330fae111c22587ee8c3f1e042e8c7770e550f5e1eb8b3b17361e34264874a87af0b8413bc61f04e2018458d80dd16f205c41db827702ae0f5c5b282e30e090f5e0308b1b00c62d6410b80d11ea909de382861f02e22de41ab8b7316f611140318b5900ca01845be84bf07ae14cc3f782770f620a5c2ef87f30ba617445bf829d09f6166429287ea84ef14cc3f78b7d00c22c6c0318b5900ca09cc13b8b710bbe17043f9870f0ba6174436e8b7f09f61fac3f485248e0b187c5bc8171076e09c40308b1b00ae2ccc3908149019e1e343928dfd0e0a37740318b5903721cba392c061163605240318b5900ae00843198e0902e6088c09b8b0b16e1187e30f80670e5d187e0b8835f00ca018c30f8d2f1a2a380c5828cee8c3f17dc392861f04e205c41af8061191603741aa8dd50c0600e405780250042005c588833516560ff46028c0b15f12c460578021072a0e9c602808702762be60968cac8c3f09c40b8835f00c2322c06e80631a2a17d401c8355004a005c6a8807705de179467784f3066e187c1d6474582ae0452392c17106b60d7c6a3417180ca1d1459081711a8635220b8c06516421d140318d11002e008c6a480cb02e217d47018b9f19d905c6590874504e201840328c8901ba05c459b8d4901962be425f8d4d02ae0ee439282b902de3ca403280631a22015c0ee8217170d2be63a28b2100ca09c40308c891a92032c0318d1100ae2c446a6815707722c946998af9042e38345c385f4964b2c843a2827100c2019464480dd02e235240658b111a9a055c1dc82dd0e4b01840328c8900c6344402b82971a82088c13987251bed2c46590806502e2018464480631a2212045928b1116ea0ae413982970f612dd60328f2696231d140328b2109022c940318b111a212cde3a280651642352a595c0a1002e023a590c2e102e301940b88cc116420b7c65e4b2184e201940b88745015e0084590861f025a2e42590c06500c231ec06e8063197238342fb8dd50c0600e408183fd198e019406483550142009400b836516260cd41ca8087011a2f8a57cc06500c63124688478d895e2c820b8c27100ca028400b8171098a13243c6872b15f202345c84af980ca1e0430f84951802170c6e8478d84e204f4395417196562c9c3a282710e4e05c4590878d05be2be20b8c03900ca018c0308d25192232bc67a8149026e07640b84b2b80ca3524590874a95f331dc0328cd103b2339257ac0c702ed1d16032827116ea1d1459b8af5172612bc57c4af580ca018458f827116ea1d1459b814901ba04546fe86331726033c5908af502e5) (ReplayFast.packedGroup 6 0xbdc0194f9d85ee2f441c54f959f2a216a7c2cf85147a112c5254f8588923e127cdc39109ae0bdc27a4c89803a00c46444f9992c206f45584f9781ba04527cac2ab10653e3e06a8f7a86070c0c1c54e639cc611347c74f93846e07327c8c23b0af934e61e783529a6f0ac44104b6d96da34dc1ad8d389f1f282c5078449142d3e362dc8f790b393e2e01c806a9f1305246fd4b2f84023df47724ab7956e2d1c5978ccc9f0f067c0f44f85889a28e27c1c19f1c3125b64b380e312d93e0620c842103193dfe2dd8bdc9efb15442b581fa9ef3095c7bc4f7b8b02323e05280a70af92d966478e24956f2adc5b24f7984b200ca6a9c23903992b7e43e844911012afe02e8d52956f078c0ea8b58951b16ec1fd82590b39293e55f8a8d156d28be5278e1913d528865178a20957f2a7c55f844715bd2a36225844915192d966838b2f16c91a5602f86949d9703ac076859c9baf09441278a048c9b0614326437f875a3b2c1bf8d80991f20e42258836913b22742258886991b375c12f4b1d991e2c741af8c8c9eef0a944184f6d887e3a3421c453d899e14f27b2c24f1e653d8e22c84c8923f068c48f4ac986222b2279ccf3904213d7618787649eb7127c2ed493d927a214a366c58d1bb911be29e86cd08dd3d5618f84149d3b120474e420b847a082a7a1ce2307b93d067b084049b47368c3334ce1834a33822f9c5f30db538ee03f8e3a99c333844c24f3f899e14fa79cc65b0dc93cde0d0881c9e6706941d74f29837a1402793c6cd0a790e7e1ba839e9e2f069465e4c0b86262b260718c0b09d92b1e56485df158d3c36024810c9e0f15542408cb29deb08d475c438f87960e3a76cc37306120ea26d1cda308d9340e127819f1a053ade240853d0aaa32ca758c3cb07193a762aa85d49d2b149c56c4e7d803a00c419a4e7383de02041074e658892112c4404a1f8b4a168c50f4ab7956e113453c4a2f945e111c50b4b3f849e169413c49f7967e275c4fb844713d12cfe7328b3f089a2732732c9d10896278a731ca1d0896283a712c8b11112111c44f473f802e1cfa706c38f1c030f2c1e68cb29bff01dc78b4df789b206626f1c2f7071937760cf825e9ba30fbc22b840e9b4f06340d54da185ee0e426ccc6570e1d32b60d28cac959b162c1314ac7958e17845664d85805e007c08344dd8b7213742ce4d7f8b2e164c6bf493d854e0aac49e4d7f839214926b7c0b71b712ab62ef88e08b4316842d18aac9a9b3dd41324d4b8de61bac2804d4187e2014c02784149a672abc4cf8c9712c12e1e5c381fc9a5f08f42c04d278396149256ac5e315a92e1e26c8b869a070a9412f4a8b8bc22a2a4ffcae113fd2b96029833892332b942ef891899cf0a9c1354ce59ec6101a5aacb550dc533860d1892699a316bc156829899930c4c2734cc78cda1b847824cc1849e16a42f74cbf8b46270265ec24f04bd32e6225844911f51cce1fb8732922b245c48a4cb38b561752657c04b01251f6618187d8995b068c4904c9b8a5214d45474c8b8062007c6454c9989a2155c29e4b4d81060e8a570c5e31699245e2f1891695a72b842f08ad299170c1417b8704991313d42988334990f012c0474b558d7e101a56dcb550bc2178c55f49198bc22b6a48ac9190bc224524ffc9ff0bc227da641cbd1071931ee0d18f0498ef16d42ec4c6985fa0f241c64947928e1102631c5b30b39281e70e8261049e281a261ceb109850c96192810708293186017801f0219314e0168db898930fe40194c17860a0e4a605c6bf0dc530261e6823503fa00c41c94c078892112c544413582c604d25fbc70f1b5a1aec130858d08052f8e080881897bb0fec2ce4bd587f60474779460981a218225e8c3cd0b012f0e76c8b979b4e38625c3c18909e92df61538f7096f7056c05d4b7780b637fa5bac101101d207e15382ab103d2dc677a840696d7178c42c4b55956a177c55b49178bbe245a5a6c5df13f1270e2d085a513852cfe223844913ad2cf60658bd086031094180464d82a2193259dc0cb1b09041602381048d3b032c34e4b3981963022321c1df0c851fb603887ec966f03441234b3580ba3ce2599c3b91e6d1c661dd87188be3032c2f84b3181be302a394c0410e512cbe0ef8c9a8fc3054c3f04b2b878a3d02592c0c51cf92c8e1168f329643031474a41f3843e07ca385c0cf0e151c261de87089637014c31b4377876a0dda1f0c16707c12c660b385e8962f03540d347db807e1f6a58ac0ef1d6d1bfe05f86fe84ef142c13b447382ce11ca589c2311add2c4627d878c9617029405381fd00620e32584cb09169a07746734b0983aa07645b54b05834a083a57cc18703952bae36f84e8928f1ccc73948fd88aa103a3fcc5550fe70b1c3fa47ef85721fd23f5c22b03a104161ff81048d2b1a54000800d1d811fa6073801b005e3bb419c47df830e073a3ebc0c90f191f3e2cd829c8f6337640354241840609023c6c74f17ed1e060c287ce8eef16cc1fb84a308711d4e2518f008e5f035c263472b93a629c408088fc8e4b0c4c18889468d3b0da425c83e28c43188408c463789e606240d7461f87e211e22f2c16702210dde176839706ed17462878bca8b9b063c6cc43e1879611d425643d789be0e142a5436b81ce09fc09042778b22165c6d88271845607320d3c04d011905c603980e1029e)))) (q (q (ReplayFast.packedGroup 6 0x1be61af8ae68ccb3dac5d5818701a21a1c33286f91c0e1b541e2805f209e13dc7a68f45175a08dc7a38bb302aa2e8c80181cf050a2ec2801c1e72005413e1af83c50691391603a8e449fef2eec7b5cf5715cd0d1e27d83c51c0e18fc1a3801300453d5e068822503ba3b9e1af8b108c7b0754101863c9db70edc5dd4e6d88ea363202bc2170e3e015c0c28ba91db62eb2724ce491745399616b8bb302a205545d28fe5174538967ff8bac9c37078c5d44d6188462ef41ae8bba97372e6c5d38e6d01de2e940a88c5185b62eca5cdc147162a2e9237dc22707760d4c219842709ee2efc5de85c902b2158459986d30df514367738e1a8a0f14342834b8d86da174256fcadf171a0d7c6b04adf86ae0d6c5cd48979c4a2b7c732844d112d202e405880f0892205a625cc351896080c6284f27884a106c2ce4f15885610c46d84e918bc626c25c8cb9111413a2e21b859c9d073de4778483990722004080883498e73c946334c1b983631cc1cd8bba98370e741cb8bb8979f032c5e78c1a9c970edc7454e23876e12e41ae83e292df178c4b74c93817e3d5a611c3df183f1ac4350837898370e5c7fb4c0f81963a425f1ce2307bd2f6e1108f1497b337ec27c8bcd80220d125c8cbe310b52bc607a812c8f23094426881250cf51d8e3b1877d18461e54130879095df117c26441b1803200a40d8477b8bbe1dea235c3751e4e11aa103c207040a30c21d2c08307492bb67b58c0e8fcf2f64649813b183d1f4e09d8bda8f7b2e4460d47a395de1e8c576820315e11e8e102820716891dee3de87e70fa61e8c5e6877a96c704e40b94b43881a0ce2577caef168608245b14dc79dfa0eb212dc031005e096a39ac32b0e6a3ba223ec47d1b8e11da130c07d00fe3a0a129c4a31c9503f612980fd04c141367a682770a99412e2ef89d8a09312d40a68176a08f1164754486390c6040440250458bc62142821c5e3137d41062f18828a07f03743a2503d8bbe216212ec1e504b939ee49689f30342260a6e9ce7b067132b665689ab033e25ba33ac58b04bd19a633486748e9b1d3445644e79ba6139a81dc1551f2d40e60658fcc91ff040447f4ea389523a8a81bc5e1117d40d642c81a5116940ce22488ac966f034459b50318b720a82237c37508dd0ade12881f1056d40be26d854c9e5316a4794502d849e16a40de82a51bba14043738666a057068c152824f075d1496292902b05121672815c2370fc5179623e85e508ed40a67a481fc8ed715543b54cf5969e0d8467a50278092024a812c2c70ed91d3641e876d0efe05b42b6852711561d343a58829204a22bc80c8fc6a04b068461286db0cee0ae43f9886710e209547d24fbb87a63eea255c5b30956176280cc3d307963b1264ec1bd04aa09e20bac4b502e90a7e80481e3053d314e1f78eed2032103a2f9c3e7099e0c4c27383750be530a67b78453184f01442074c2189b6314a47ec3ef11f92f862b28ec4979304f409b8bc896230f145884bd397a604ec09b8be097a72f4c09e8c9c9837306c5db4c1198222eaa60ccc190272309a60dcc290272306a608cc1102723082804c03b2011408e01d806aa04307440e682871b61366e0168d9aa03f00dc042501d81c2045280dcf6f081a05bc264501981ce405e0288106a02b3d240fd5013879611d43fe501187961ff2807c0db025906ce27981b2a01b3d246cd500b8a161672804c1e300d1401e01b806a9c2b38540bb50058106210215ac2550569371e0b3812c966f086c6e38b36a0070854123468f8302070a303c68f0c0d400647488c9037a24427ffc18f0462072a769ced3068e0034009871e9feb0bdc75845eb84f63fd402d85ea9ffb08e40e84ffb82023dc27fcc0c9053e01b27fbc3b507bd06ce02981b29feb09e413d815502293fce2d985d509463fc61e5838a9fdf2f442b4854a9fdb0b141734ebd80a62fea33ec4a31d7911b633e846c8faf085c3eb4e3980b238e27f5cdb1039d3fa628b8ea09fcf0ef41778344832f07fc0fd81970a953f960778b188c2b00e430a4fe382ae044a7f0c4d50a99359e2b3854c802f005c6b34f4f85723d3a7efc0c900d93f762fd806a8d2f1a5c6c381149fb706fc2804fd98a8e0e3270ace1500d53f5e2cc859105393f5678185029fa7159c7724fd18e6a13d259cc3b716712cde10d8b369813151c604472981861ca26e6c2271b9913e602d84f89f9f05247cb4fcd86ca00f40354ec196720d7c6c387030022000c76047b580e61ed27e5c49b09893f260288d9302113f1e6cf85809f8b014419a4fc3894213127e0c17b1f713b762b88edc9f7f15cc2ed4fbd870211da7ddc22f1e5d3ee616582c901753ede24a84c4980f301c53a844d15653ed608e843f1f6734e421e47418e9a11343a04fa98a3e1672731c3e7080928867318a209913056c6dc410d80a204321fcc4d919110c1e1fc83069f3f17844144d2d8ad63ea42c0492989223c023d2c929089a24b229fc1f11f061e9429f4cdd86460fcc20a4c538aca15325eec5b717b92ff662981fa97f701fc7cf4bef97de34b45fe820719d12fbe5f7820304122fea5f7cbef040a33727d8cf790edd3ebe11481fe8edf0fdc3b74fad99160e4a7d5cc8b07193ea6114822f0a993e9e11481fa9f4b07c41594b2580862c927d1c5df1f293e8626a857f0a993b3e0168ece9f3f) (q (ReplayFast.packedGroup 6 0x3f8a27cc07504420f1402f82410c261a6c78d416d80be0904309869b06be13dc1a4415b84820b745d3814d1bbe33aa0a2c4f90689019e573814506aa2eec120815b176e019c5d580b706d20d945de8bb51d42107c27b850f084e2efc5e08ba31b9a089448e87b5176605945d24145977609040ad8bb700ce2eac0a283bb07720ed45e08bbf177205ac0b6816705fa2e8c5d98ba504e62b9c6f68d870bf61ec65c685779f9a2ed20a2cae7177609040338bab028a01cc0008009174a058c0b28ba317661ec475a414580ce2eac7438bc1028a085c2bb415d8d720f720a2ce8717822eec120815d00ce2eac0a28e5103ba15da743cbbb048205740ad8bb700ce2eac02e8145044a38247288e1303b23f340358ba9176a00d400184f31c8e3bb46fd842717452c4e5d7829f8afe2f02120c0cb15cd0576573815d00ce2eac11181bf03762ecc589824082bb13dc0ad8bb7016e05740b4cea1176905765dd8067175601740a2803d1f9a0a7c2fa81bd0c361b640398009174a044c0b18ba282b72eec0338bab00ba05140ad8ba302d2058c0b5815d17662e945df8ba7044601cc0678ae706be35d26ecc3571d0d056e5dd815b174e0edc06787079d822b9a0adcbbb076e019c5d5815b02be2b9c5d28bb301961c1a6e6c3c3176e0f1c1df8bc117720bf42e84b139bb201ba14fc067175601740a28df100e62e940b181651c922eca064c0c915cd09060b4816520ee2e8a057c0c904320a7c10180a996262eb2033cae7015209040ae8ba7018e01640b58bbf02d22ecc033814500d2384c0578fff175a414c08dc3b9177502be08f82408153090405a80af015200ec01e8ba9176a061c0e681cb0b720a3408d8f0a8e2f145c0e642419746090438b4d37978a2ea248dcbad17522ebc101891a8e2f2e9c0af8bb302c22efc0ad8ba5016a1c5c0e681cb20ba13dc1338bc11bda188c36a8dcc8e2f2e9c0af8bb302b62e94033818f1a6e2eb2120cae700ce031c38b8bc120ba061c0c78ba9175a00ec03485f50bfa186c3318f4b04822eca7a5c14502ca3c3c08a471795ce031c033814520c61c5c7a58001000600ec7088ba9043608845d78f2b17593d2e0338717018e051483c806900123d2a83cc05900ce051406387171c5e37c45d2822702ca2eca811c1670bb103861e28bc080cf051405a8ae700ce3d140e68f4d03a22ea48118bad04ce41440f28bc100ea08845d18bb1050203845dd8ba720e2032c0ad8f0f1c21019e5738059028a13dc288851717822edc1e28067174605a40b1816b02ba2ecc5d28bbf174e089c2e48073018e1842033c5111782145c5db83c515ce019c05a81cb030e2ea457381e51762078c5d782e505b203845d34067976e2f0427b814504ce0464312869b06920d2c033800d0022384411382c51765417605a8e32848309042bb50239752078c2bb471784ce3ffc5d6822100ea02d40e58187175207445738717078a145c5db40e195ce031c5d98145016a0164070826715f23ffc0e88ba9175a145c2888bb717820f148298e1320ba408a070cae7018e2ecc05a80e11752078c5d7857f1782089c83c8bb70a2e07347a68bad1e2a01d45df83c716ed41e60a28227078a13e45bb80750ebf00345d6834b09ee3d32070cae7018e2ecc05a818715f22f147a28bb70b7214445e08227078a03845d28167177e17742e4875f16ed41de6f68ba48c1b3ffc03a8bac81c303840398145016a1832824c267039540be1108bc1042a2ebc2888efe9e8f1ae43124ef9806a00ec01e8ba9176a2e7e0c38b9e88e711cc5d24e6d8456258c0e89051175135c606b8d7099d7032c8244379876a0bb41bc45778afe2eba1a8cbc10776034427b821301720d3c1a88ba300b6055448e8bab046214745d68f470daa15742b0853b0b922ee45df8f11083e15da48ec15500b609cc37d8e091c2218fc00781c68df700240058cea8c7b08dc310cff717550d461a886fa8aef124477c8bbd0a52225a058cba302ae2efc0a78ba509ee06143108bb3045a2ebc11d8bc10b6e02e405880ab087e0d442bb8e6d177214ec31e8ba9031a00cc07a871a8c43084c0aa82730c42071a2bbc1ef0aee40ba347c4f7177a084c0298ae71752032c1b490230bea37a448e8bad04622eac0ec868e923b2ea427b81c3175608ac5d7820303c62472807ce1f0d0a099c14282bd17462e948078e10a0eb05240a5907397460a3c5d941c3830608740ec81c2a0df2eec1db83b920ca2eda77fcae701ae2e9c5dd80bd014a41bc5d58eff20e2073277fc0bd15ce035c5d3906f175602948398bb71dfe0732839c0d7174e2b9c5dd80bd1d813bfe05e8ae71776035c5d3906f175606440c98031014e0d4c7938355177a408c25c8eff0bf541c61db83b9176e3c545df506f829208740ec86431c7e2ec4836c2d9176541ae0908ba29d7f055c0a9814d17462e9475f8ba6a0d308dc01680f520d216747bf85b703a541a601682370a360732833c61b20ce099c14781191745419e2888d6aa0cb10cc5df506387762eea830c64320bf0b645d8505d86be2eea82dc14b04321b6282cc14b00ea087c04e868320af0af482ac12d1749414e03a821f1c1141460f281d917620a145d54f0b85f23c2a804c063201201a45d48035030e00f401982f91769090e5d781e301a2086c7a6824304062eb2801c0cb00d9) (ReplayFast.packedGroup 6 0xd4c6c78355177e1c2c5dd4437852a2eac0778ba500e6366c013802100ce09bc05d80bd05e207cc21b8bb2838b122c5dc837b17820bc4013802100ce09bc05d80bd03e62ecc14a8bab00ba03bc5d2807301e6366c01784fb078a141c5d381471c3e11fc0e286d50ca2099c29c90850ac5122e1bd8bc105e2009c010806704de02ec05e8295175601740778ba500e6366c01683c10916171c2478bb709f6141c5d381471c3e391436a85cf975a3cd42b14507817a3c7c37c8b1115cd123e24585c706f62f041e080270042019c13780bb017a0a545d5805d01de2e9403980f11b36363c5df815308d20274369848e8917019c0f9848b17650dee03381f317660dec245c11d05a111fe6b08ed2886f071413382d086f70bc4013802100ce09bc05d80bd03e62ecc14a8bab00ba03bc5d280f301e2366c01785cf0ba616745df815306f62ee479d865d1b3e091c5d7437b8a861942137c26f05e30a545d581f3176609d657381df03ba420c5d8426f852a2eac7d4826f175a03bc5d280f305e22edc1e783c907a22efc23f8bb91782054c234853b04ea25a2178cbbb052a2eac7d4826f175a0ecc0f98bb300ba03bc5d280731b36019c1788bc107a60f345df8bb902a611a404e8e1f0da6373c6e5826705a2171c24542f1830a0ecc0778ba51b36008c27d86451c8a1a6c0a982f1177e0bbc1e58bb884df0ecc0f98bb3052a2eac0778ba51b3609bc0a98bbf07a60f3c5e08bb717762b9c27d86f90f1a077c5d882bf85062e6a137c3b3052a2eac02e80ef174a01cc6cd8e1f0c261b54352826f17820afc1e48bb709f60dec29c855c86f700b40fe42f18e022b9a15fc0ef174a01cc6cd83b3052a2eac02e86130d4a09bc01681fd04eb2ee45e083b300e6366c02e86130d4a387c36a85391dca09d42348bbf079e2edc27d855c84eb0ecc017801b06fa0dec17782ed072a2edc5da836d066d09be1d9802d07a20f4c1e68bb7177e2ee423482ef1efd07ce14a8bab00ba03bc5d280731b36036c016815103e63ea4178862b04ea0ecc1e883d3079a184c5db8bbf17721a9423487e105de0ac4137837c84eb07cc07980f10a0e00bc0f984371f5203bc5d28d9b02a20a545d580f101e609d41788683005a17740fe857d175a171c15882be8bbb017429c84350b3a15142ee443783e63ea40778ba500e6366c0a882951756017401780f101e609d430986a505e218ac06d802d177e19345dc84690fc20ac45d681fd0a8a14e42ce837d05de10dc5db464d974a1934328c4790725193602e85390a8e17763268bac84eb09d45df83c3077e2edc5dc851da1023a2a179cedb176d0bc67d480ef174a054414a8bab00ba01cc6cd906f013909d65dd83b708662eda0f9cfa903e509be29c81fd175907ce5e080ef174a054414a8bab00ba01cc6cd81f30a36387c04e8e091b9e1b4c703851d176e13ec595834b00260bcc17881c704d209d41378bb10bde2b9c38683610b822ef42e188b88a3b03bc5d281510866109c5df8bbd0b922ccc5dd451b81e203bc1e383c5177e363c5db41f38b6e13dc5e080ef174a054415c82951756017403980f301e2366c06d802f003600b42ce84db09a607f45d681850562146c0f981f90a762ee4831809d1c8a18ac09581af08ce2ea46c081a1177e17742e48a5c8a3701cc6cd80db0ca2382c315860b02560f141e08467176e36345dc429581de2e9403980f301e2366c8438267052a0a3c2ce8bb302a214745db805f1d8a146c26d8bc10b9a0f145d68fa9057b387c34282bc9f5309045dd451da10e03c407982950b3a00b428e81cc8a471474291859c9eff3cd41be4e338b6e402a6cdcd9b1c662f02762c02d0399366e1098d9b005a072c7628bb91f5208845d6854915193b167d48d9b042600b41b9908904b23dfc5d9828f20d23b140e6506987f641a407c4f7f84b23ea4113821f17822eb42a28f7ea113366c1099087805a072a7d4cd9b1c662f0411085cd175938ce6cd8213005a38ca28dc51b1f51366e5d58223176608746cd8baca10b171c168508385b22eba840c3cd0a863cf2788c15917360a0c5d94ddf9dfa2b9c6e2c36d176a35fe01e8c1f89620ee460745ed80b20ee412085ec869b3c545df819103263c9c5de84b11782063c5d6822100ea0eec1208031069a0d4c7f48355176a2b9c02c84871e220fdc6d884371746055c2f6cdc51f99121e1dd8bb91836377c29d82ed183d0d365e08bad044201d412083c9069a2ee42a9853b15ce12c41dd805906d22a246f98eb3153a2a041f184870bd935d60a68d7489bb095c6bf84dca0ff036c0968f0ea0fb0554709805b0482414c5d685f500121b641118bab0a223d3283dc15520ee41e42fa861b023141e6120806b06be0da45db8bbd04ee3c9a83bc15500b609040008007000600ec0898ba90c4a37f44b1869b09ee1c045db8521178241761dd82271c112cd602e80750482077c1348dcb0c7e2cd48298bbf02aa2e8c2118fdf9cee2ef27a5c05d175a01d45d985f51bd21b6475a8bb103be09a46e54eb59766052c6754e8783ba3f7a736c1e51751377e1208bb918360ed41ee4ceb85ca2e9a3dac0c700d505b61e2805f044201d40b6815909f3056c5d9416d86be09041e2805f044201d404e86d90c26361c2fa869b02da13e427d8bab12c61fac5d48267007601b47368ba3179a))) (q (q (ReplayFast.packedGroup 6 0x3dc017801b0042009c01681cb039a142c7c64095805a02545d58117046e412404a8bab022e08dc02e8ba302ae00145db8057174a03dc07a8d9b01b600b47f186250d363ea4708807500ee00345d68bb9069613dc2e681d30a920a442ce4117976600145db80db00ba2e8c08b8fe30c4a1a6c6fe80951756055c02d8d9b1f523844829875e822f02545d5826700ba00142408057174a03dc0168af7039d025602e8ba3012a09cc08b8bb2812b00145db8095178213ec02e8ba302ae366c06d8fa90df6384208bc117175e01745d1826d20bd025608b8baf045e04ac04a41c585ba2eca095c02d00ea01dc5d68c6d177102567d48094822f01745d181571b36036c064812b178237ec0168116825700147fb8bb6822f01d403b8bad1772027611a8c6c812b01745d18d9b02ae036c6fd4057813a015c5d5805d1746053c0398005176e366c06d8fa915ce2eec32183b717620254708409d80ba2e8c04e8057175609cc5d9826d05a62ec204ec005176e3b6c5d780c9022d0256139906c80af00b402b8095019209c45d7409580ae04ac01681c5046208dc5d68bb3013a02520e2c0571d8904ae00282f280af048c02e802d00ae08dc0e5825907f603e208bc05d022e2e8a02bcfa900ba2e8c27b8bb30a222f042858057000a2edc1e28117829e366c03980db1c21025602e8ba300e6053c6cd805b0579015e0028bb717820f1402e8ba3029e01cc02d8d9b01b600bc0168267038a2ebc06481cb1ffe182c30980b9175a18a434d82b10256119c2a6839317720bbc1a54005800a01745d182f1175609cc1368bb31762015c0a482db174d015e02e8ba3000a0bc45d5826d176209cc5d990831b36045c04a84f715ce077402e8ba3000a09cc5d980c900ae091c0058c6f0cc10bc628b809482d32eec1dc8bbe822f02545dd83bb0a1e2f0204acbbb005e02541a9835500ba2e8c1208169177e2b9c08b8099029e2e941b68bb51f9a17fc35c83df072a1f5460d4295807a09045e783df17720e543ea4117805e017457382411746036c08a81171b0e0eec2fd87b1178105a6120805d1746055c1dc8ae7022f00bc04a835306aa01745d18d9b01b604546fd8d8700023f7204ac05d1746366c06d83b3079e0f245df8bb91776055c03b82411bf5001600283cf177e01745d183b302ae2eec12080db1b360f245dc80771c2100165dd802f012a0d4c27b8d9b04820a545df841f177a2b9c178811706d22ebc3118d8702d2373c2fd8bab00d600140e342f1852a2efc20f8bbd1b36045c3118d871b9e0da42fd81f304de2eaa14ac241005e02541a984f707f601745d18d9b01b6055c1dc8e1100e61bec5d28bab01ea148a04ac1171b0e17ec5738095175605a45d78bbb03e703247e68fe9176905a60168169045607ca04acae7022e361c2fd86231b9e0d546cd826f052a2ebc04a8168852b0db42bb8bba845308a4036426f83ba3a1c114c0050381045e02e8ba301b6045a0b4c05d1746016c6cd80db04de08b41148bb3175a055403a81691f523822137c05d1746366c06d802f0042009c03380bb017a035c5738ba70292044c7088d8700e600042fd8ba500d603d407b829483e7418c5e0852103990716115802d209105a66fe811281e7384404ec267039d01766cd80db005e03bc07880f3174a01cc0e281f302d22f04117823b046a08e45d78bb3175a2eac06482b100ba02745db8433177e14745dc87e1077e379204ec1c502d22f0411c8bab046a2eb46cd801b045e2ebc137805d01de2e9411d8bb30562032407881f300e603cc06d802d12360bc4095862b013a0f0c5df81af086a3a02178c1c502d22f0411c8bab045e2ebc6cd805d019207cc0778ba500e60bc476d860a85e3119c0e28169178208bc11d80ef046a2e945d98bad0562006c5d78239175609bc48d81851b362b9c05c802f005a382c34581f90a7206bc1c984e509e62ee45da82ef06ea0d6c01e831882d307140b48baf04562eac02e81f301de2e940398d9b05e2146c7d4860a85e303bc5d281c502d22ebc1168bb304522eb4158822b175606140f980b91b36036c0178e0b0c5207e409585390a76119c1c98bb882d303cc078802d02d22eac1788bb70a4604740e742f181de2e940b48bab03e601cc5738059078a00b407880f305e22cdc5dd42f183ce2ec41428e33039d05a60b4826f83ba2b9a0b4c0c904de2efc1e38ae703e601740778ba500e6366c7048e071c3e373c0b48bb709f6008c009834a82d307cc0778ba500e6366c0e280b901e603c40178169052b0d5438d41699ca238e427b803d02d109be83180c915ce07cc02e80ef174a01cc6cd8e0908662edc1a3836108462ef20f9c1c5017202940778ba50042009c0a9814702a22efc5d38bb31afa2c8c11b8bc115ce2ebc5d58433176e3d5c5dd41c581de2e940e28bb703e6054c83241f3804e0084033826f017610dc5d38f1f06f62f046b88baf07760bc405e81f317660a545d580ef174a01cc23f8056886f0dec5e0906301de2e940a3847f06f62f0417880270042019c13780bb017a0a545d5805d00e6366c0168e1f0daa10dc72285ce88ff07145db826f01de2e9403980f11b3613dc6c78ea1177e2ed45dd85ed15cd10de0778ba5028e01cc6cd80270042019c13780bb017a0a545d5805d0c261ae40e28bb701e200bc2e3843709ee) (ReplayFast.packedGroup 6 0x7645d48bbb04822ebc011806500b2019c7298b1b079e0f241e882e505b22ed45df8bb917822e9c5d9836500ee0894715405d977609045d7802300ca056c033805d176205b472980a907660f3c1e483d117522efc5dc8bc1030201dc5fa82251b9e0dec38f416d80ba2ec45dd8241175e008c032815b15ce01640338bad00ea0874662863f1b9e05b40e180bb07660f3c70f8bbf06f73c443ee8ba283872eb403f879303862ee20b6cbad00ea09045738059045e08b45e08bb31d6a417202ecbbb175e008c032815b15ce019c02e8ba901522eb46628de90bea05b41bd8bb900fe02ec117822d17822ecc1dd8b3486f701745d480a9175a2ebc0ad8cc51bd217d40b68bbb00460194573806706e60ed459a8bb3045a02ec3c981c38a12143c2a98bc10a761e520b6c21d00ea2eec5d7802315ce01641d983cf166a13e45df40a997762ebc011806515ce019c7298b1b07922ed45dc803d06ca2f3a02ecbbb175e008c032815b15ce019c02e85f51bd2070c5fa8bad17820f44729405d95ce0904701402380462edc0ad8ae700ce2eec120835f076e05b45dc8e3d1c0e1acc02e8bad00fa393c5d5857f07be2f04792822501522c6c0ec8ba880bb2edc0ad8ae7177605b45dc8e3d0d32373c02e8bab043a1e04662837b0be2099c0ef8ba304ef2e6c5d8405d83de2edc0ad8ae7177605b45dc8e3d0d261a84011806704ee01747278553178201ec110853b0e122e942f881270f750dee1db8ae706be090402c821d0f1a077c5d882d917663ad413990530c7e1e020b6c02300ce01fc7278bab17762edc573857f1782089405481d917521c9c6cf40a995ce0904773402395ce008c16f8bb103ca077c5d48bab035a149c4b140238afe0ecc5db8ae702b62eec120835f0bce1d3c5e0802317560dec5dc83cb177e05b4054437b87662edc0ad8ae717760d7c120874f0bce2f040118bab1c7a381c34d86b30bfe05c41ef803500763c945cf8ba882e30d7c801415b82e22eac27b8ae700ce15fc1248bc11776089427d8bb700ca056c1aa836f06da2ef45da803d06f6394c05d8bad086e01fc24382dd09722e9a1bdc3cf078a2efa0adc24100ce418c573805906f63bf41e78bb9177e01dc0ad8bb30b92056430986870abe2f6c29c8faf175910de5d68bb315ce0d545dd824107763d2c59a87b519d62ec21e2c36d176a0dbc5de8d7f15cd0dee03280bb00560d4a0b8cbbb09ee3d345d680670afe2f04110822b0f120dec5db8ae7076609dc120835f02da2efc1e5855117720bbc29d8ae712c62ea401d822b039a05fc3f58059078a41440f28ba3176205c42399020878b254449789230a6225da1bdc22b15ce07cc5dd434d9b620732179d065174508a65db8bab042e017c12083b31ed62f041e683d317722efc03b82ef0df20bcc002806702ae2e8c5738fe70d321a6c6e785ff048e08a21a3c14d174d0b4e5e083cd17720f4c5df86f905de01dc02f82410766063c5d6821505a60bce70482f19c0e0d12169cebf02ae056483941f383e60f44143c34d0e2d07ce14a80670f11046603383cf023208ac14a878882330f3c5d784331e2a2e8c0f985f50c36073c0e68267046e04640aa8bb2843f41d4063826700b20014033821f175e0a1c5d8905920c62f045dd82bd16760edc1dc82f0857b07945d4851112c50a1e10f8baf04e22eea10fc21f03de01d483a80c704ce018c02c800500ce08f414381e3057a2ea4807818707660b4c1bd806b05e62ed4029834686f70ecc0318005006a00f45da834797f63fa45dc83bd176d0bce1aa835b06ce3734178cbb7177a107c5df42d3800a019c2fa867f20ad0a1e83a8267175e0324002806705e20bcc1a38285050e09f45d182d320110d1e5d782f1057a2eca179cbb3175a01ec5d282b10f0d0bc683a80c9000a0a3c148828917460bc4398900885e3099c03382d38bea186c83f8112857b05bc15c82e6852b1fac4b18ba90076035c5d38bbb00b202f4052907504e22ec40f280691c2607347a69071175a414c77f907284e3099c142828104fa2e8c83d8bb280db00ec05e87b500da2e9c0f180d7175d09b60ee80c91c2601ba123c267024108c606483e2838b2ed401e836903ba2f3c5dc85ff0d7217d430d836903ba00141e48efd1d422ed46e28bbf08662e8c0e2811516323c3a0e2c099029e0a545d2412b97460554724411789aa13d2079cedf1749025617a8b8c80bb08e42888788804308ac0108bb7039a13dc2888bc120c63ea4684402184561c5a00dc14d1e7500160028bb71db62eec00d81c5174d006e00d8fa9000a2edc37c8ae700421a6c2ff806e804300145db86f9022e2f0404a8bbf00362b9c02e8ba31b36016c0798fa9025639d47f38e651771006e08b8bc100362eac04a8bbf0042009c0e28ba71f762b9c0ee8bae838b03cc08b8bc102563ea402e8ba31b36036c7c441179f5200145db805d17462eec08b8707174d045e08b8baf00ba2e8c00d8bab1f52366c0028bb709f624740e24117800a2edc00d862081e7006c5d58005176e01745d18d9b1f5203cc5e084fb123a2ecc116863d175d03ce00d8bab00ba2e8c6cd80db047608d45d98bad02aa09cc72b40578df22eea00dc01b00ae2e9407b80f51c65006e00d822b175e032402e8ba3046e2ecc0aa8231175a01d46cd80db005a03ca00dc057174a)) (q (ReplayFast.packedGroup 6 0x2ed47e6857f0bfe2f0435c906300fa1a745de40af81522eac02e8de900da099c6e58bad0b76008c02b80d7174e2eec0528ae71f4e40540bf841d03822ef404b8b3a81532b9c011805701ae2e9c036828f1766087c5d6829503923e9a036c05700462b9c0548bab052a16dc03640a98046015c06b8ba701522edc2198bbf029a2eec1dc8427177a12e457383690e5e017405e8059015e03241a7894d141e1f1405840c992e228ac3aa80b183721b62057c02300ae035c5d38bbb01522edc2138bbd097210cc3978bbf00ba02f4573805909ee377c5dc801b037606fc49d40a980ba1a4402b8bbb15ce0d7c595829e80db0174348802300ae2eec0528ae7052a13dc3f1842f176e41bc78d405d8046015c573805d17560a542db806d177a10746d88e170046015c5dd80d7174e01b45de8423177e12d402e8bab0c6202f483a817680db008c573805700ba2eac14a85b70bea2eec05e80a1013e00141b4806d1f9a2ea45da8dbf030e0a34785405d8d861abc2fa802300ae035c5d38bbb017a2b9c02e81d903be2ea45d8807d177a0da425c87b51f9a113c01a8bb507fa2c6c2798bad1c8e08745db83b70d2a0afc75a407d8046015c06b8ba717762b9c2138423176e2efc1af870a80bb008c5dd80bd15ce39dc5de8427176e0d7c037405780ae2edc2138bbd15ce01741b48bba80bb015c5db8433177e109c5de8ae7175e01745d58023017a09b43598bbb077212c41f1405780fa17d43488057175e01745d5821715ce07746f4800500ce2eec1db83450026091c0e0407d800a019c0908ae7175e01745d581dd004602f4133807d177e108c5de836100dd01f610b8ae703ba008c1e1807d029a2e9c78f86f902e209bc0038ea70c8901f601180bd15ce01645dd835f00f901765d78023017a027c573800500ce04842dd8285051a2ec40f3805d0bea402203ece75000205c202ec07d176e2ebc033800502420a3c5d98219051a16ec05484f70a1601742ce842d177d02a6033800502420a3c5d98023014a3d145d480af15cd01f65738baf00ce0014090828f1766008c05280af1a6d01761e18691004602f4573805906920d2c1af800d1e3e0d1c36c402380fa02a45db8023079e2efc0ab811b1745008e5dd80a9176e0194573802300ba2eac0ee80c900ce056c5d98f13175a05a427b8cc51bd217d405884271fbd02c6573802300ba2eac0ee8bbb00ce02a45db806502b62ecc7898bad02d213dc6628de90bea049c5da834f00fa2e8c0a78157174a2efc03d842b083e02ec34780b082d301f45dd80a9176e2b9c011805d17560774064811b1746055c5df841f177a0da40378ea10389046e5dd811b01522edc02e8bab00462b9c2138433177a2efc1b484b104da1acc118415b80fa02a45db815502b20bca03ecbbb023602a45db8065004601745d5821715ce0774064800500ce05a45d6807d176a00f41b281271c7217d403b800b1bd22ee40e083c904ce3c4c172407d82d22eb403e8bbb023602a45db8065004601745d5821715ce032402c806705ea056c704807717720f2478980bb176608d41a880a9176e01dc5dc83c91d41056e0b48bad00fa2eec0548bb700ca008c033815b02da0d4c78980bb176608d41a8416d95ce016401180c900ba2eac10b80a9176e0f245dc81dd079e2efc79d8e2c82d32eec08d80a9176e008c02e8bab042e2b9c0ee80c900b201d47228e0909ee384c0938bb505ea056c5e58b371781056e573802300ba2eac1aa826c824f00f41b2900282372eec08d8bbf004601745d5821701922b9c0ee812702562ecc0548bb700ca0eec1da8bc1177201fc6be412781522edc219816881532eec19f802300ba2eac10b8ae703ba03240338f5704520d7c1db8bc101522eb403e8235017601845d181270e46056a093c15503862eca054c05d17562b9c01181dd042e0edc064835f0f1a13dc7ab8bc1067e08a40c280a9176608ec0b681c317463a6c03d807f174a2ee40a982ef177e174c7c8826d0a72193c35181f9024e0df20e1c23b00ce053c5d2807b164e02ea0b6c05d175601d41db8ae706be008c10b81dd0192056e02c86d90bea01ba054c05d1756061403a83b715ce0d7c011821703ba032402c8e75076e2b9c1af802300ba2eac10b81dd015207043228de90bea3a1c0038ea6815305545d1805d1756099c134827680bb008c02e82391a5d01765dd802315ce019c02e8bb7076e02a427b85110a2a142c5e0821b02b605b40f181e717522ec43328def15f20a142b0855d176609f45d185390b9216740aa8bbf0be22ee41e584711c7505b65738ef902e1056e57385f50d22413a054c05d176e008c11e8ae700ce3d145d4803b03c605c42fe866304860734169878880bb145c143851700ce0f443c4402395ce2ebc0118bbb00ba2eac115851703e501765dd8baf0046019403381c300ba0eec1da8bc1177208bc03f80ba80bb2ebc14f8baf02b602a45d6821d17760904573805900ba01d4704863f0f02099c0e1802300ca0014033816d177201fc05d822d05cb2ecc139906a82db2ebc0ad80a9175a08745dd824115ce01640b6805d95ce01740ef8bb1175e0b6475a41c381522eb410e8ae700ba077c5d88bbb04822ebc011815b00b20ecc1e783c907a22efc5dc8bc102da3c440ab8ba282db14ec03a87cc81532b9c02e81df1762) (ReplayFast.packedGroup 6 0xd667b0826286a30fdc25187530b661764631834f82ca2bc21a5c3470e8d0d2649484911d5e13121a3c4231d763c02196c9290922130a17dc56704a50bce2ca859b20510b964df844d136d0b4e2548f20828f03d409940c1828e0302115c5a704550afe0678e22857b0ef431d42b7872e0de214fc3b71bb10a7605f9006853316cc751429587de30a2148c2c91de90a3e1538f76851b0a9c59f42878da23e5a142c0d31d990a0e0278da8818303045b14281829e407213bc205203d09d611a85471dad09ce2c987ce82b305642e4861080db01b456f836106ba0d645c5406d80da09cc1b38363172509ce6ae8369171101b60368d5e84e3379c6a44237846e0742137c4a30eee31a4770426d88ae05ac6d942698b5232720e4c1c90331091e2258dda84871334794424185c6160211dc17b099108c6629843e80db01b46b1422f8202101a116c4e91ee607e2115c4d10aae1402114ceab08f508960288b4284473aec21d421f9d9e3c6210ec25b05fd085e21f80e71ed907e6128826283e716bc6d582ad0e921fcc163852908460a6c14b82571aa5074e14d829d046e0d320e5c23703a505ae1f78eed081e014419b802f05f60bd421c843f02d604841b58772838f3ae42a682b90151010e02183170c0e021a0e2cacd09d1070e0d286dd1b5a19d427441c19a7a33e40ea8d28837f0edc76041bb84a232320dcc3f1070e179420a41919f7212ac76e418f8a223ff20c4c5b1093e15ec2ea417782ee256c4ab8177061a253a0c2c209040a336a0bbc72512ad05b6409889b020221520b4c0d30121056e2b387f28257037c30a40ed81da312208dc0e91911023e024808e8233068c6a64103806207ec100823507ad03ce1c38e8881c33ce427440c98ace175a058c56b1d0902be1968414815307bc15940a189361d2204dd0331135025e03f83cb1e5901f62c9859b053501be64c84d11a9501b656f8365172901a60388215040a3722033c251034a0adc0f88b050276098a02ec6170205015e1c38550806b16642c8829880470ee40ac86d8804308ec798400f81d236e2005c0cf1d3d002620e84291b610016002826700422eac02b8ba30012008c0058dbf175240bc712400b801e02a2002c00f004603640108bab0012015c5d180230142027c5738005052a019c5d9800b175a40bc1108ba9178236fc0c3851f05120172005c067176600845d5800b00ae2e8c5738023017a00140c78edf174a38bc01a803b03562ea2033c023177600845d5800b00ae2e8c57380090136025c05e822720ee2f0403485f520fa2e3a010c0210011002e004800b1756008610b82251625002e004809b15ce002c5d98219044e2ebc5dd8bc100da09c415e8bb08017002404d8ae700ce0a040058e6d1761003e004809b00462b9c06b8baf042e08645d58bb3001e019c0f1800b1751003e004802301ae2ebc10c8bb3042a2eb410d8bc1042e2eac04b800f00463c7c57380d7175e00845db835f017a01ba010c00904322ecc10a8bad04362f0410b8bab012e008c05e809f15ce00146b6828905224024007d0670be9002602b8ba3004602f457380090132003c0578f1f00422eac321812b18a22ec2007c07d175e2b9c0ee800f175502be03e80a981b2008a007c07d175e0024573800f1c3501f60049063053d008676d8bb715ce0ee41dd8bbf1782148408c400f830e008c05281cd178a14440708bb68017008c0528187039a16e4050809f15ce0014140828917623c2c0f38bb500422eba004c0230142027c57380050012002c5d5800f00ce0a0414482911762079c0f28baf1752061c02ec05d00422ed2033c0571746008c05e80a515ce07446e08ba903c62ebc06b851717762e9c7608bb6801f003c02b8ba3029e2e9400480051dbd003e004800b1756003c02b8ba3004602f457380591be2000c01d8e111752099c033400f800a01cc079400b8016008c05e800f175e17e40058023017a2b9c03480a9000201f2054c02300ae2e8c0a48ba71e3e055c5df80bd15ce01bc37c8369176e107c5de407d801e2ebc02b8ba3157e2b9a007c00900ae2e8c01180bd15ce035c5d3814920c1002e13a800980ae2e8c01180bd014e2b9c02c8bb302aa2eec0058bab04e6330c0048ba88017002c5d7800f176601b65738dbf175200ec011805717462eec0aa80bd00b2385c7ff8191175a414c70990788017003c573800b03c6077403e8ba9030e2eaa005c023017a2b9c02b8ba3176605540058e3f1755002e0078ae7001600ec5d48067830e008c05281ca8017015c5d18bb302aa2b9c02c8023017a37c40078bb300ae2e8c01180a500ea00040058bad00ce2ea40c4807d00da17d46f480a915f22eaa054c273038101f601180a515ce07740e58baa80db008c05e806915cd019e007805717462ecc57381e300ce2eac139878280cf1834007cbb3001e01cc5d2800500ce04b202ec1871e15003e01180bd15ce016402b8ba302aa38246fe8267000a019c6f690548013002436c8e091c2217d431f8003001e3f3403581c7176a0d7c27b8ea1176d00260118bbb00ae2e8c05e8ae700ea00245d681131636361c5da85fb1f99015e0548bab00da41bc02e802300ae035c5d380bd15ce016405781df17620a0c5d9814b04461b6403a8bad01522eac57380af03b22ea4011805701ae2e9c5dd80bd1636))))) (q (q (q (ReplayFast.packedGroup 6 0x220a0b5c16b1471057e00b815e838b14a40e288f9139e252c53f81a30202133411641c587ce14a442f882310923bec442416b802e050c00a8a3f1476250429483e71482271477d8a0102bf056c15682c70fe61b242b9857f0f4e0b9c0af8ed08287050c5368a3914e229dc4c988f7139a04940d2816b055625220b5c25104d6383c3b88a728287005c0a1829902d611243e481c482d7005c0b582990f8e07160c8824b08de16020b5c4451d51050e0a185f909ce05ac2738143076611ec2f18997038a27420b7c5e3141d050e00a84e7056629f44ca88f9139e06940808251028a07e4184866f076218bc040814302de3f2a0b5ca93133a275c2e781a502d50ace15984e68767274c39583b30556253a292c2a709c1139e51f8a3b131623b44e281c5834a04040e28da488f7178c47d446f8ada14da1f6c5e314f50cf65828eeb1da90c0e26084c906fe034c73381a7003e3602159c837109220242ee810102d705ac0fc41c58d7a1b043708671038902a60f7854c802b02a4181801514ce28dc52f8a63099e17f44c8401581520c0c1598a6d147229c453a84cf067a1d243f9852909021554539846b0b0a005219ec94914160c5681589cc856702a41818e0d06660cf415983151502133c1f68dab088a11ec1eb88f887db005c15983151502133c2d5894b0f860c4c506852914fe139c0de8c8507ca1b6c7f586e71a3e0a640c88f29014a14ec8148d04862b0c4c2f98951062a28546d58445181606844cd431587ce139c18a433d94fa28fc54883e706ea0fb42408c9b09a20cf423587f914210fb63bf8749151e284419ec4d106790c0e2d58567019232cc0c0c1810466065c181900c867b09542d486f70d961bcc75b43158a522a5a159ca3b0be6290a0c0ce890b92359a054c18114c229a451b8a5f14c60f9c19e80a90ada1dfc3b6830b0fe6120415c8a671412133c2d286cb099e1bdc33c82b3062902a619e83e714c629a453284cd0b4602a453386f7062a19e42aa85b30baa175c24082b90d960ace29d82b2867b09444e543158dee1bcc79f81f1132102a65348a650b46298c26683e702b6282412a86f70cf202a4240878511e902a60ad8a0904aa159c72f85d5057216440548d6686171db42b685b109b614945f041818c12220c29b85b10ada1dfc3b687f3059206041858a830bc6009453d430b861629dc01286108617167c2d885790bc60094544418189b62f8480c8d730c1a0e2a00aca75099e0dd43df87c10aaa0cf429e830b062a1bcc36f86eb1e0a13fc28081810bde0fb400a869b068a0f0c237812511ed17be303846a8b3f2a6c26783e706261d842bc86db0b3e16d42f78255142d18462f18a6e89cf133412a85a909cd18360188d26867b0dd419e45259ae60c0c2924609947e28e451d8a450c12290c2d985788c13159c2f18df31479181e37b848104aa1d2450545f386260dd42f98f07067915e61ba83130be63a7419e43038b260c0c23885788bfb272c47a81a5020208b22fcca7b0bc62a0a2f8c5e31479105619887cb082917b6049872d0096045a2f3c4ef0b39177642481a51105174e00b8e708b9f23fc53b45c989be3fc22dbc5b31e022c543a3431f863e103a2bbc35b1a410bae17583168a67094413542c183ca077c66c40b38d020b02030cc3d160207646184017802e15dc059853309020a8c0308c7c816702cc2bbc01718f215dc00b82a30ece1d622bbc5df0eba005c1518c150e71005e00b87590e7e178c3a584590aee34c2139c3b706890196248874680c705340b9406180ca018c03082731de5076e0ed8b448aef126c791456b83c62d82033c6db0dca19dc32d867100cd158e1e685d48ac3168c2d2893e846b152c2a8823520290bce11982f28aa7095412889be89570b3c255419183223ee475c454987321bfa291c5e3129914862ef8ad48a3f2b440f88a548a3b32b473d451b8a362bb209bc137027604e46154137800a04dc5f2407b80f62dea28dc7e7027a04dc5e3451981060012168c5d505a10d6656180e315610516117810106b100365ec800d028911c623883cb060501ce03a80731955006e25a801a8a2f0eec1f1451589920584260450b9e32043427a4507879a3f6227dc29f1d8e3ab227cc0731c69006e1da80cf00363902271c35f0fad13866d785c081cb03946bd44c399c224cc24fc1a103462612247c3f70879122e1dd8608840f081c002448780ea0854704447f834a09aa15ec2bd1caa3f9a23dc31316aa33220d3c3ad034e0ea223bc3cd0ff908c6266874282d73d846d2413590922144223884c826714d4297816a81ef04cc098813501ee00bc05b8353088505ae2d683ef08ae37441188db318a605ac18f8fb282cf059c09842d38b660bd4169835282bf057c25544739ef200cc270877288db1344794443b9216112c48044398b32165c08ec11d01f1039669c80e4856b11b415a442981563de4214443780a613cc72344298b7637ac74143d7912a0404427437b86f6211a1e2c5091d410ece6548da486fb227c40b810110b10cb6229832d1edd0d462cc81d284470fdc11143018b760fdc25182530ea617641a882cf06d611dc1e68ebb060a150c0968ef3005a0c0428c853109c50dee403810110dd088e111847686f31244260436b87ee128c3a985b31d7610f2118c5ad0461088e1fb82231e01) (q (ReplayFast.packedGroup 6 0x3f5464b48f98bc624ea39ec5e312c11cae395873c8fa736441fc81fa8e9b2db43e9874c88af115c6bb48f597a6306400248f38c1e06d42eb48ed8262059481140ed806603b4073843c80930ec4024808d0752029c60b4171807605c244dc207185d2266808854a912b0b3c2e445d381621532081c5d3020600ca447c4cd0a01050e1b58455028506062b385b305f60602441c8b50622227a43fcefd10fe00c4447416b90fa05ac44144df81b202ea1c2c4df0207040c1c2488f89be21ba446c88d06ba0da45cc488d973a0d846b242238922088a443c8f31492020c4c7487f86a62f2c77e80b9032d21be7be854a90c3178c4594385870a1542221c43d06de110a40fc5e1116d120e4b0848312bd201e06983aa8ff313cc29b47e78fce07940ef8cd48c83190421e47e7969e075c5af47e38fc6389c54f47e38c862a2a3dbc861037a223a3b8c7b70ee11f862f189ae8f83127424c83b28df71bec574474b8e9625ea284c5091e4d0d6e3f087c106b60d946ad47e19ab22e041af8d5687eb0fd42c047d7837a204a3eacec318ce0d6c63547d386ca0d7c69a47cf960e2c323e6cc1b18e631920eacafd03aa2bfa320c0b70c811f2e82088308f8b2dbc69f835f1a7505be0b78a928f87136427a46fb8a36076437d47c197060d5c5c247b18f622d623a1cb1d0e862bec58f47bf80a60cda3ddc76905cd1ede3db8b5f06ce34823dbc36906c62d6a3d8cd1106be34522a7c54d0a9e01fc2e9456b8ad636dc5a881dd19d115ae685856b19ad042602881088f2b2d4467d835f19ed1e4e34788308f1b05ec2e44785910621f443d8c0b10fd1dc63b88b608f07178c490478199da0d7c677477792aa1dce2ef89528ee3348c1b28d2a8eab13cc6e9400d82aa00322bbc5770ea91da605280b502f91d862ef8a6a8ebf079c0f281df19951d765a58b4f06ae2d223aac75516bd1d661af8cd48eab2d6c1ab8b5c8aef15dc1b2835f1a3915de2bb8d248e9f00e401b80048e9b2d9c1ab8b688e870d941ad8c9084e309c43a18c9f16f11d2e4ae837512d51d1e1888b550ed11d0e6a1835716e517ce2f9873f8b0a1dca39ec735065633741d8804b011a029c378c3931b2d14f636e86f10ec23b6429e47398e9a22ca399c4d10aae3ca2397c9a71a06259a395c32b1ded1c9e0d18cbc8e4b097c2c385c08e471fac38fcffd0b011c6e00a8a788ab7178c4f9451789a2156c7ed40d181a2145a13bc0bf04ed05d60678174837f031c0df45218a422b4a38bc165026117e600a8a948bcb0fcc7aa426d8b5a09b2034c0c300d10466155811880df155c037448b8436122a066c0cd20b5002e0a6800a82eb05340ba41118bca0e3405b81110bf11c2e188830f111917be22588a089533ae425485ee8e1319c468147078b4a168c519470189a219ea37dcc1117921f4c64a46f98b4a32fa24bc81f10390f1e0bc849682b30f1c0ac46f78bc623a236fc10119c91b4e2f189f48da3127437a46cb83e2020c5fc46c982160012352ce9709361edc2f746a38bbe178c518469b8bbe1a662f1897482133b2c08442cd859a15cc3fa438786460e1a349ceb318d21942347c5df10650e1e2698331070d1a1e17184c4892f125c262468589aa2a32341cf4d1aa61532340c5690ff919fe2f188c8894316ec7da42cf8b6a0b3c25046759b3a2a32332c8ab08922262331c07d069917e630f83cb0bc9065e0cb854e8bcb0fc42f24387870e17e232ecc27082108ee11d80ba87a71d241e987f28ca3124439946218c42387209fcf6f08a63a9407d813e8c9b2e5c73f464587ce3d0470e46438bbe389a31dc5df0c7518fe2298ea4827f406c09f463b802a222a318c3731d6518462f08a8482df00542ef8a94802b00540b786110c2f0ab46d941338a5204ca308c6110c2e208a308c16f0b5603262b380c90be30b542c044cf9e92080217fc2ff0e3511ee267847a88ff092c2c0416f911218440b7447b80ce13a20b7c16f0c62220c2f885e314f6283c23f81230ea505be308863b0c62220c23d812502de178c23fc255132e274415381a508fe1dc4707447b8c6211ea23fc997150e11fc4e8463d8bc6220231dc5f10c631eb400a4629834a339a311c24f04d518461638610830303240c085d48c4304946d140f98db61bbc79f40af81f202bc01941438946050a30bc8831092217c815888687370e6c30b8399072e2ffa30bcd45073a300a1cdcc051aa20e6c6a345d9858e043c2f744a18942176230ac23310111836125860c8c231db429b419185320642306c3b30b923d6a304c17b017501ee06a8090802f005c03d4473802e11ca141c017050510a600b8428812f005c04b40ed802e03b2058c0170161064600b81908c0f005c75e4021802e00822fec0171d0517e600b8f8c8be7005c77145ef802e3ee22eec0171f81173e00b8fc68b93005c76e45b7802e3eea2cfc0171f61161600b8f788af3005c39e453b802e3cba273c017164511be00b8ed087eb005c6be43b3802e367a05dc017017500ce00b8032870f005c1fa43158aaa0ace15c8eb884670404424416b862621ea00ac16b002903ce2b3838701e62ca40cb8591046603220b5c4a302d5071604880d50b0105ae3bf81438e9216da00ac017002a050c0af810f02d629c44a48a0b0532064412585810ace0c5453a416b82d600540a1815f038a) (ReplayFast.packedGroup 6 0x264c2e0870f1b5a03f4127839f033a26843cc83e906810836106852701fe003450f85c10e261bb449589e710ae1ccc23689eb0aaa178c6f989e2841b149c07f800d143e170438783f9039e16f408b872d041a13546d685df0e5e0b9469687d2841b24ac4f388db13b609bc4c0400d841a112c07f800d0b7a177c29884451442084450c422f820209e2106c20d001a149c117853104f20404472830d11c509e63ab8bf70b8108be117870f0b82161c2d186df11d508be6d686bb045e100446186cd119d0836006820d089609e2106c00d13722364821897d0a4e27042d185c10e1e1aec353820d04f314c44db420d861a038c5a686311379003607f800d0b4a083413d85c10e1e1aec13c81170612038c2de85e313fe0bec4f6427981fe149c006820d04f624ec42b86d315c216942e0870d0ce61c4c376870f0d7606f42688f290aaa09e418484f50b22175c15c82690bc6271a13cc55508021634159827884f716f429889f6841b03fc00683f904f6083418a8aac841b230429388df037a169442b820d0b821c4c376846d045615546f988e084f703fc006852707f2073c2de828d022e0c5439685df04f624ca146c00d103a003407f820d0b4a170438786bb0e261bb429888570a4e0a341d1846d07d315546f943a393be2754186816d080d0a3600680ff07f2149c0e785bd12a2177c13dc9e1130a27f4137c083037a0abc5f8420d888a112c298821120950036106800d022e1354298826f0ace152c17b8ff284df0fa42258642801b08342d2826f001a17043878dad1ff619fc1cf85a50b821c3c6d68ffb1235003612785a50a4e03fc22584490a62301c47d8a87129a1f1c7fd81bd09a206443368667017a1bb4339851708da140c146827b0ab20032137c20d0b4a09bc1d143e98b4a0e8e2e0870f1b5a3fec48b426f889614c4321420d81fe0fe410683150a6217bc2ef826e862b0b947d38f50841b169429380ff041a170438787131b5a1bb42ef826f1be615547fd8f711c4205b423687fe84df16942e0870f1b5a3fec40c420d888a083429882110bbe10ea106c44b088a149c7fd866d0cce177c3768531041a084454e420d888a0834108c49b1be6043c3c684c6841b19cc225824f0b4a255454c81bd09a211b46608503051a09ec2ac83e907d60d140aa8696838b06f40cf808317cd03fe2988963038a03fc11e8963041a178c2ef8527049609bc18a82110f3e06444d843158bc61ecc0c886a28423067c681866d0c8e19647c38211037a40040418aa684df178c2de87a9032227fa106c963041a03fc12585e30eee1e3c0c8423f8bc62622106c20d01fe258c2f185df0f3e08fc4d8420d841a09bc07f823d12c6067c1cf85e3143623a429380830a0a0c54108439f8b4a1e6c681420d92c61e0c29385610b821c3c32b80ff12c608f42f1869b11922564041820d03de0b944b981f112850b962b38fe084df03fc4b185e30f52177c4fc823f849606420f4c1e905560a9c49b41e98f4a0aa417240ff92c603fc0e2c1c505560a9c47c41c592760aa482140ff92c6178c41e80ff12c6266c29381c50b7e178c0cf826f0c862a1c5078f51037a340c1278a890cda19a426886470dda0a3413d902d03d207b428b850302aa156411f869484df07144cd819f12c6149c2ef85e304de286c5538aab1a06093c0de83a30cda19a41468aa90dda0ae4480846c84df03fc0e2899b033e258c29385df0bc611142de839f0d460fbc14c85b307463fac5168fab04de28941ba8b0919a50e7e0cf84450a4e340c33686470cb21aac354891520020e8c0f6891304de0d9c1b4839f12191aa62938083041e0e840f681bd15b20e8c56b81f114ad0e861b38369074907164b180ff088a149c4cd85bd12ae256c4e283ef0bc627fc4df88dd13a20a642d981bd01063fac1d086a90dd60e8c42b8fab04de11b44f6855506ea07145f943a3822e159c77282fb1f390e8604184451ea2215c13789ed06ea0e8207fc5271336258c1d185eb0bc6177c46989890f3a265c4d685051362093c0de85c10e1e1c346d6867301fa2df465e828d01fe067415c8901068117ae2f189828747149c4cd89630746067c2f1850509c217043878dad1a062812282c5a30b4a28aa1d1c9630a4e266c2de85e313fe26fc4fa85a50b821c4c3768f5110ae11b42aa8580868306f438686730e261bb428283410bd50e861d083a2938b25fc22689829337258c820493b8bc624b249bc93b089a24da4b1c963132b125c1548991855621124b1c96305c6262e22984c88c1b0b8c16a8fc30c1925de0cf8bec92c718fc087872d12c616f41578581031e2adc3c94969956e177c49949638b021e347e185c88f1b05e43c6495f8b02132428a895d82f602c2088cd8502210e861b183a092b7277422689ca92af275422689f491cf236c4688d0311cd1dde2de87770bbe11344ba45ef8bbe17ba4a8c091191e07124a5c4d51cfa21bc4a4876f1f3917be2f7888a92933e9c7d0428782ae0a1a49fcabb157224fc4b342b5824a0ad24a0cfe11dca07ec05c87fc927f325c4d34787969e2d4c25a8b2c8efb01e42b5877c8ec71d8c3c3477d97de1df2497c4590a6d248e29888968b9315fc2e4491d914e0dd444845c981b2172207cc0f91849246e2f188d2862b36642e0424384d20c5412149018aaa3ae247fc5a9037a))) (q (ReplayFast.packedGroup 6 0x132c2c4831506a21dfc251877f09021db415c830b158a296451682b512250d461918aa71222359c04181ef16090c566eb898d062a159c0e34341831224ec0c4816904fe17ac0d085e3138e26fc1a089f50efe128c2d888dd138e0c2c4f688ed10ae23cc1a5c12503e2328a1a0cc9706631b6c33986e704850c8e516862315ad0c564c4902b135d0c36127825112690b2e15782e684ff05a4006821104fe056c4b7855b0bc626ac28e8aa5121e29541658f8284ff08440b4800d0302178c4d5851d154a243c13f82cb8a3e020c737421182d202840c4c169021e08440c4876d0ada09ee16585ce842300342de8169125e084213cc5670c1a1602106c5bd03462f0c2f18917024a2b1a0b4c5df112605a413d85df19c2083474885e30d3209e437286711c32296a13cc5e319c23c147ae8ad90a56190a106c00d04f6177c13c816919c2210c18686e50ce20832186c4ed05670c2431f41698b7a27fc006827b0bbe09e4499849f13c226142de8169048a2fa415986e50cb6083c0f789c903e2215c61082e115de14da159cf051eba27f429589d884f3216c4498ce105660c3433686e109da09e41898966861b2e4413242798eca09e4189852b127d0ace4d388d7062604046fa428d8b7a14da0b4c169131509fe28e89f3197a28a213ec7090dc909ee2ef800d116d09e6189830f0e3509be2de85e30d4627fc56c825b99c2188a122c8e10106278208cc4cd023108060858b911865072612d87d8838b13542a886811fc101962dd8065068e19420dac40701c60f5c40640358b2e0d42006c5310a4e06d40068035088a16f40428896836b0034050804081ff113445940fd86620c8c2f94041808200d422280ff001a06d43a083ef010a03f420741b5801a03fc0208f6f052a18fc07b8107004e03f2020c5ef006b149c020800d028e067400680f7001a01040e281b507f2092427a81cd05aa00d20e2c1c5008200340a3819c838b07141718040838b06d473e8041001a09240e682d5052e131421184c8836b0b7c02041478afe1fca020c527008103f6269838701fa051a088c1111ded06a626284190991051e12b81c881fb16e40da85cd0402183c267819509ba10bc8184041808203fc00680fd03520b1c2da874905ce23cc0a38769010a108c77882970307095c0e641478e920b1c173816107a61fcc0bd84bf059a22543c4877c81fb003402080ff01fa051c0d482cd058e16d43a482e1030623b400684e507de021481084230542166412c84f5082a041c39683230b0a1d8c37d8f588353051c0cec5df10c102161f78eed0cba02120c1c11107e211f47e884ef1519051e00680f7008103f65e88faa81ef3dbc14a83ef08a602166c284a1020d01062de800d01fe03dc02083f90402119404282cd058e0734173816917de15ac40d408581fe0fe41008fa3010901062de80f7001a119415180ff07f208040428041059a1fcc3968093039a007c2b585d100da148a042c0ff12a2010608584e517de20e40028c3b189e315c0208183042a030c12286610cbe18e430181a9010a08bc07e40f7833a051c00684f5021607142c884390262127407b41c5833a051c00680ff0142042c27a84d709b2254402a877b0065067600680ff0389051e27780ff001a02840e28e7d0612051c2ef8f9504de168c2e0870f0d7625b455b8d530b01051e07f800d014225440e28fc90b760c24151827904fa051c2ef826f0b46170438786bb05c2067213cc59d07ca177c13785a30b821c3c6d686bb12da10044d389eb033e28ba137c16d157609e44fe419d833a25b20e2c5bb0d2612441a540ff801a098408b84d501fe0c8c198873e81ff071407f85bd124507162988527022e00342de80ff08ca39f426a868302b625242b5869a81ff045c00680ff088a30340e2420d9066216c7c18878838b17b426a8261041a34b40e2857f11321a1a0e2cfef038a05e4304420d841a15fc343854b078e0f2c2e7420d9fde07140f6c17902f602c42c041c59fda0b9c16184de81ff045c07f800d09aa0cc413083230e7d067637d881881ff03fc151800d0bda135408b82610a620fe46c9886f12922f447ce819d05860b5c16284de833b0b9c757892881ff1354006852702b60fe4341819d01fe252455b85df119a08bc4b3419d8a4e13541fc8683001a056c07f894912d103fe00682df022e0fe426a886f1f3a14c4293894b0b2a09fc03240458b7a2462006c00d092e01144c8800c808b003415382a91039003607f8527001a287c02289bb1272177c2f18a23143a09bc4c3819f09c2280a022c20d001a03fc022819d0a4e287c1fc81cf0bbe0714146827b1212241c47388d1037a1344336819f0c8e1bb429881ed0a060d8447b428d888a178c108896084f703fc29383f9039e0034022819d041a177c0e284450a6209ec52f844d04222a8213dc0ff0a4e0fe40e7800d008a067410685df038a16f41378b651a06067c33685e30c8e1aac5378f99074207b2137c445042107164a881c4841b01140ce800d0a4e03fc1fc81cf022e1cb418a85df038b259c551890b134e071455d419d81fe003422285df13d6178c10889e2808b083429380ff001a287c2e0870f1b5a06742988044833b239c46340458b821c3c6d6804501fa340c39e40fd8bc6267a022c5c10e1e36b42ef872f197a3dc40228825073e) (q (ReplayFast.packedGroup 6 0x20943ff8823105e04043a3407d80aa13940d68dab05461da46c5852900fa076c192801d006200242fe82c7058a15f423f817c80fb0a8c3b48d8b0a5214d402a807b00fa07fc27281ad1036047c2c081690afa0c040af407d9cce11bc00e81cd00f905a6199817719c606145f5411f82160974058c005040e0824623407b854636ca02bc1a103ae068c2bb897e80ab14d4151852909ca06b46d9810b00ae09242bf904d032e01f41d98383071201ec199805505aa1614668407d858a047c14b4057854614a427281ad0b5e015c03e83f704d6076a03ec05700fa0a8c7f682e7058602c40538db30a5214d443f815b09ca06b425681db028b042c27281ad05460c9400e80310672096c0b481e70e9a051440441698eba1e1c44041458e9a30c4119887c80af0a8c03e82e7058636cc0ad85350a5213946d584450b5e07840b483f7068e40547eb81d300ae09340bb825b028905a615185290a6a056c03e81e11fda0b9c16180b1014e36cc43f8dab088a12b45ea815b10660a8c0f282e7057213940d6858101b215540da830902ee0ea41c2808b1812150c2c2816883c30a8c17382b91b6636ac22285af1e9a0c94135801d005a0fdc2a788330aaa096c4128823062206d203ec2a30a5214d443f81e109660b7403e41e189ca06b40f081db02b620cc0f085290a6a21fc0f282d7068106d60a2858b0b0e13ac36d86e30e3a1afc2e581b509050d066c58dab0ed20a8c6d9844509ca334403e824d08de051418483b102ed051641287ff028a20720f2c4e50bc214720f0c2a31b66042c294853510fe056c27281ad036e3d34192801d005a00c473383390a9e15541a081e106a205b45c88f050b4e3c0c44741e1821609740f081e516010d067cf883285830b045a9426b9b620c920edc34103b505ae272833302d609ac3c243819962077c59641db8ebe076c5a0434183c2075c0f28b5684b7096c1a04351800a30bc61b8c39186a081c27d418998622bf461b8c39031230b21a0c81b034620d212ec83904ba1e8a192c1cd1f261eea191c8bd04de205a18fc7d50f9d0b3e2f08b9080fb047c0b0807d1de50a466c285e4816302ec0588bd1032d09e62498381045103de2308daa804f009c07b426f834a11ea135ccf119e60d7c3ae423f81762f440d341af847e139400c8029035e3da4070423f9f4608fc15187f3058e0f4c16783b30f1a0b9a12dc1a51e6d08fe1a0823f208a1fcc2aa85c70bc61ce441e880f114621c4266812504a219ec0ad88ae847f0c041a0411d87f60472106c4a51f79025e04b8562833312942bd877482d306640194045835a05a2012c995004a0114106825b047e40ac3c1425b9e66178c6eb420d8bbe0094022820d021e13942f18983138e07c40c8847f0aaa147407c420d95c21a8c7b28e90808b043c02281b985321a92022c0250bbe216c436824f20563ccc493402584b6043c01281b9041a01143f081a50bc60c8c2b6877f08fe12a2106c31f0b7a139410680c90ace164c2c885b10a9a0a440fd801d005a0c9429b420d8bbe0c7c13785e309b615946108a5b0d322ca40f7820c8373096c3d6825b063e009408785df08a61304264851502f6069c1e580970766257c2c08869136a15bc12781a504d62b8a012c25b10ae0094570813f8b660322012c31f021e177c0128279027e1c3c1d0413f9392238436e862d037227c4092813e83730d440dc8565061232144fe430d91aa08bc4d1425b84b60c341d183c70fc213940d285e306462acc29581810c750f1e08785df078e0f5c1c38e9087af169408781c30e1e17041c385bd04de14ac52743c7821e0e1c35143a384b6043c42b8ae1070f159c18ec47f03210c3618686f7049e16942f1890511a623bc18e81a50a5632e4270425b870e177c1d188571c4221a42d28f710ce21c542e08445113a3aa4295825b15c50e8e08785df04f2216c450810f04f213940c0863b0a5622ec12d886c870f205418f810f10060e1c38788050b4a0e862e08445073f13044af84c90492092c04b81a6870f36b40e188391ee2233a1a8c3c71ed211fc2c081a707020eca18fc4e505290c560bc895c80cf019c78240258df200944e1430d8bc6237214ac1ad01c303840068169062a0a54155855a852b0034070831512dd03860b4829505560c5418680e10b7a40944ff4295862a038418690250d3503860b48315001a0a5418680e10bc60aac18f88c91242250c033815b12e503863f985550bc6147418f892d13ea260c4ee88dd0db6168c26680830dce36ec070434195c20aac34d431f8a3a3c144b882ab13e90c7647489110c52234a18ac30d01420a567d1816882d71c2c0b540659d663bf4032402788be16ec31f86d1052a3bb418e8107005a009c07380ed085208ee24c823a861b26540b4430b899a23fa15ac2a50e4d06260ee818884ff0fcc18f40af8bca02ba0acc22702b108460678d7483130edc271406f8b4e01ba0c0c44b045d05a60b4827f030208440ad9025031224ec3c181a50bc6250c128830a8313056c812874909021fcc2aa81890346178c15a830b0b1616341288a4714b20c042358a5086173ccc1358ad6856b263429989ac8313215c2f581a101f2178c0f889c68303062413f816906820ad418687831e66178c0c08972856b068c2f18dd7075e09ac12f866d0cce1b8432c867709d2) (ReplayFast.packedGroup 6 0xee401e8145072e2cf435986b10036078c34686a1042a0c6407c82b6824f344c03b80d3196e0354683805f1a2a01a409381f91a01049e02680d51a2a049c31b817196b205ac0b88ccc8017002c093c5ff0d72049a005cd15077201a405e800b07c5049e0348d15077208ca005c0d3196e2d6468a8069017a002c06a8d070436085468d8d010a8e2c2c06a8d07042a340410d8d1b16b2049c68a405b9a2a34641dc805b0512344c17e82b317e203545ac8d07043608541348d1b1a021acc2838e13024f0e9c13a8d0f02d6049a159cd19052f2d6468a83b900d202f4747806905390a2668a83b900d20a2435986b11c261a8414b8d0701aa0a6e11a8bf0852f345410c821b1a1a346c141837708ce11a438b8ca6851301a468a80bd07ba0e641cb8bf11a1e0354683821b052d016e68a8d190772016c5f880d304d22d6465b8d1500d202f4005c0590d661abc709800b000201aa134c0691a2a08ce05e83e280b7345468c83b900d202f403882331902016c0ab86d90c261abc36b83dd072a0e646898d7308ce1222119c0711a2a34641dc80bd014e029404f8269196e35c45ac8d0700b20a2427c8023194e08cc6864297812a346a144c0691a2a02f435783dd01a20e7468d8283812a343a135cd911a0109a60388d151a3209a4122800a84d301a405e85f5200e2d62122c05916b101a668a80691a2e08b61b48b5882b330fc084c2451a2501a63d880a700d2143c11640698f62345405e80a704d234641358d0f1d420bd41e284f70a12144c213841b1902055c0348d0701aa035c5f88cb7096a056461f840d0211056609e8de11f9d01a605180a5013e08f40348bf1009a034c2c282d105cd01a668a8d1b043608f468c815700b60eec05e80a700e21f740ac86d51a1a157429c82f31a0215d40348f3d030a05aa135c25d1a2909a620f87b084bb0d945ac425985ee141c1c683371a0214e42798f091999095e04a8d10848b04e465380e90bd109066498729040a333413a8d00846b0a745ac423381de3b7a116cb591a2a1ec41b28ea11a1d0886357869c840f0024012893c83ff0e0c1d641f9842a08420f3c78b004a0df20f2c61510f9078623a8ff083bf102419c40b18162226a0ebc01d1d31074e6aa8b7f06be353a0dac465112e317a0d8c2bb04d106be1af81ae820f1e5467a836906ba2d2a03dc07f020e13c46de8391071602e405380b700f5041e7cd81170a5e1ff40538ecd038a00340d88073003a00b41578107106205ac17186fb102d06c60d88f9b022e1ff40e280b9016e2ff20d8cdbd1d9e35bc1c541af8e9e01aa0cbc2451309064e2cf8120830b16740c680f50c0d060e0c182e5030a3cac7a841858306135472f83cb00fe13d43fe84a707663d420c1c18305ee0c140c284f48307060c1c641859b7a3eac0c1ceb1079a176a0bbc0e705f20a0a0b5c1db156d01ce039894082d321040f8887682bf209422488288187030c2434145876a0e5c38841378c361a441e18bcd0e89031e01e806b2072031c65d411f897e3abc23c411d8fae2012081c2371ffa1b3a055cc0115e60d7c602408b8e6a0032013d0351081002601380090e621d6c1558736801314bc0048751004d015e2318daa806b23d43de8357026e328409b8bd71839009e02b80a11f46015c05080270a4e047a013c11f0a620a8c02b811f004e042c05580350b760514032807d04963dec0d484c509aa08d46458ff0806b16ec7b184c9098a06a4032849d0932108c09883b30b9e00d408e82e70b3a057c7c8825701b2022c08140ab8546015c0138145023e05ec03e817b0a6202ac0d3806519160e4c1718bd0823b096408e415f87ea13120a2c52f023f015c00482a30ece22d2055c315048101f6420889102160df40488519102d015e02b807d10a20276155882880fb178c02bc07d00ae22c203ec07d0602015c42c807d013a149c02b87f302b6210445388171172155443b87911179027602b8009116901f602b903680f736442e940738c1e151404e8b2e80df061c34140578a5236ac1518057058e1d24166842302d1015e297800900ad019e190832f0b09015e40f88aa805732940f886db01f219dc2aa87ef1cfd00260158009035e2162015c009035e015c0d1802b06fa21dc44f84e503f208b43378589099a1afc20288b9110614ac444402b8056015c00481af09fa21040d1887703f219b437082b30ec9015e00481af106100ae00481af116221042f088bf02b60c8c43b40098012006403d806709ca06c405680ab005600a41518dab088a117419c8529039a0d4c02b8e6100fe139400c802b067201e41d580ad06a605aa033c7310013002402ac2a30ecd00262728dab00aa01f4151811f00f614a40d6857f0fe6051412d86750216092c1248faf0b5e019c004803502d20b141d9812d00de10640e982890fce12f41c0406f8012099c3c381df00e6057c0e68289003a3c9c04683d50a360dcc409881500de20620b4c5af0cc60a5a039ccb519be33f467f8c7f00e6031c11083bb16ed002621180090582057e3f384b50701019e4078851115a20f44388067115d002600481cc828b1ffc40e8821103609bc417411f8b5e1da46c582dd1ae20a6c14b8529030501f602a84e5035a36ac2d782a300fa0b9c294853500f6047c0ed8325051209ac0c98f270832051208fc445103a)))) (q (q (ReplayFast.packedGroup 6 0x32dc00980a30272003a00dcd15073a006c687400b9a2a000468c8003196e12d41dc8069017a00fc09e800b1a1e006c7a180868037004c68a80a7072a0e643fe8d128007001c05380a3014a11bc06b8bf11a0e000c00d860501460294053846f17e22d6401b80131a2a02f475685490112343c68983950ff9006e05180a5014e11bc1088bf080270004003859b08f2001c0518af080170e747a18b24800708241028ccd1a02062c0fd4001800e34540008d0f16b240e42fa85ff0d22186c34486b9053e344420f84331a2e320400182811a1a329c81d80f5187e002c65b811b08ce11d41bb8d12801712e40a28b191a25000668a800107760edc12b8d1a8003001c68a80010016345c20f84231a2232045ac8b391b0e00ea005c001000e2d6400580131901002e68a801b196e000c31286b90d39000e00d8cb7029201a468a80bd0e06000c005401b800e01a405380a3014a11bc5f8829d0bea186c00d8c8100770a041a78ca68037001c009c28b01e23a32000c0070b3216542cd80691a2a029c052809f1a1a00045f88013196e14ec5ac8d070432006c0a88155194e32042198d11053a17d434882731fce0ba468981e1030a0e540b8401b96b200dc038800700d202f471c816b031606ca009cd0d16b2052c0008bf100d2345405e80370026002c68b400180d2345405e80d501a62d646838cb70296004c68b800b00020262009c41f03ea3442005c4b91c29001e68a800b00362fc402d8d0f000e0eec1db83b51a363444689842b08620e9c3dc400780362fc40098d1716b2034c65b8d150972303c02d8d0f00362fc40698cb716b2002c68a809f007200ec61f8ccd000e346c0618d11037e320421a842d02ed030e02d8282800f000c00380010026345c00d8bf101a632dc68a84b901aa341c00580690436034439086b31902381c21983451a21026602c80cd0441016e0098d1716b2006c5f880d3196e345425c8069018e17ec2ff86350d7209a404c8af48037030c687801b013e029c00580a500b632dc29d8d0716b2004c68b80691a2a0a7464985f50bfe082410286890d7233346808df91dae346c29c8547056e344a061c01b013e029c00580a500b632dc29d8d0716b201a40c98c92815f0ed4689401b813e029c00580a500b632dc29d8d0716b200dc0098d1700d234541ca8399073a344c6878ff50a72006c68d83bb04360a742fa869f0abe1784607401b872a002c68a83991a260e7468782f703c2329c7fa8539013e029c052805b196e14ec6838b5900d2049c6808215040a02bc0fb801b0c9d02be15882d71a19016e5ac80370026345c00580691a2a12e43da85f70bf617fc30186350d720304653805b1a1e02bc1ca839904b102be0348d15017a028c3ed808707ba30fc1da810880b72d640098d17006e01a43da85ff0d7217dc3018d150972002c051839d164a05143ed8158801f003c653401381862fc468a80131a22002c03480a70146029404f8b5900b632dc25f853b02fe05c41128d0f06e202bc2798d13002a12b423382bc844b32dc68a82250c0a381c14f4225813e029c052853b1a0e1bfc102826a83bf333c2ff41719a0e33340b88e290e5102be17b8371097e014c2798ae5044a00540ef833707c2108c7c080ae82ff027c053800b014a004c68880c300b632dc29d8bf11a2a0e541cc839d1a26343c17b817f1c2608cc0b8417f872a002c0618bf11a2a0e64689839d1a1e0bdc0f08ca71fea11c404f80a7014a004c688805b196e14ec68383b700be1084211859d1902150c0a787ed1a35016e5f88b591a2a0edc03480bd00b618cc3598e4b1a1e05fc1ee80c1072a0e6413acca704b3404c689417f897a3452061c0131a2201a468a80bd01aa2d640618d0f009a05fc0b8806b007230fc1b8840d0ea905fe68a80131a22030c68783b700d202f42fa85ff0d720f7c1ca817e83eb108c0df8c8082ff1a44325804d01aa341c05380a3013e0dc42e78069014e09647f38d1281872d646888069017a00f403585f51a2a1a4414f4013883e002e68a80a71a32002c2588d17002634441b7842508360bfa009c0a3014a029c68a8d19096a32dc2378bf116b200dc06b8d070962345c03480c31a2605fc1ca839d0026343c68d82f7043607d47fc816b046713cc1b887be83eb34541ce8d0f1a0e064e1048205199a2c6c680417f8186344c05180a5014e345425a8cb708de2fc40388b5900b2035c68383b900d205fc1048205199a340413a8ed71a3614e410d848b0e32121473586b682ff028c05280a71a2a12d465b846f17e22d641dc8069017a2f8c37f40c39a2a12d465b80d71a0e028c05280a708de2fc45ac83b900d20bbc06185490c0a03be7038fe6818734541cc8069017a02941048205199a340476b85391845002e68c800b052e2fc2009c0d71a0e01c402f8d15077201a405e80a70146027c1ca839d024e1ebc6878d0105ee1ff410a838d0a72004c3278e0b0ca6384c30587dd02e2054c6408053194e03bc0c94013840a085402f81f51e1205fc0098ccd0c0e0bc4061815302ae329c0778c808423016c5ac4127872a0e7428382f71a1d016e034801b9c260a72005c05b1a22017c68c80691a2a03540698d07196e002c68980770036346c10d82108037344c17780d3196e03546838b5900be345468c80690aaa006c0938d0e8037) (q (ReplayFast.packedGroup 6 0x1c61f8d1707fe011c1b1804b16b2333481c85f70d16375418d8105034a247a017c00317e200040484017806e010a001c007187e000c01e8cb68007001c61f8017194e04ec0014017806e346423a8b591a2e005c688836102c20f2c68a812f1fca360c0178c80802f00dc68c816116b2345c00b8ca708ea04c200bc2fd017e001c61f813b025600ec00b8d0e805f001c61f84af005e010e68c847502cd00be1db8157026e00bc36185df08a100fe0038c3f007b04f400140379a2e001c61f8b590072307c68a401186ce002e1ff887c800734540628007187e00fc01e8d170016343c1b183ff164a000c302801100b9002e01e8d171a2a001c61f803f006e344c1cc83b5045a002a01bc03d1a2e34540038c3f007e00dc68c84b10772016a01bc043002e00f468b8d1500be32dc25c803716b1017e021801705ea2d6401dc07f000e30fc01f829d00d20e546b981e108ce00ec6534043807a345c68a80c5000e30fc01f80811a220d741db800b072a0e64689807f05ee010c65b805f03c24044653846716b200ec0d7405f9a2a34441db8d171a3212c402dcc0f16b1010e1db8007187e00fc1ae800b0732344c1ca80c509720afc35a863502e603040a68ca703c2346201ecd15000e30fc01f8b591642343c01e806907320084689403d9a2a2d645908d0f018a1ec400b841f1a26346478e86051bfa008e0038c3f084e40fc640402186e2001c61f8021002e107c2138d191902055c7cb8d870bf608d2010cd1516b203143d88d11076e001c61f803f05ee2ce403586190c5617d42fb85ff0d22180c35c8345002200f464084231a32008c65b8021194e054c09d8b310fee021c1fe8467072a368473e833308ee2502011c007187e04f425a803680430bdc68887b1018a001c61f803f00d617fc35c83b70bea1a441a28011007a32040b184231a32107402f807100fe000458a8043079a02ec010821300463432021cd11076e001c61f803f018a01ac2fa805f00e2346c0218d0d044e008a021c007187e00fc062806b0bfe1ae470982dd0526341c27780d10fda0054242888a807b2ce46c383b705021d146538d191c86078200bc01700862d6200bcd19007a0f2402d8d7308ce005c68a40638a4e3dbc1994017800e30fc00083b900ea320414383db07b2005c7668bf080b70f241ca83a71a2a2fc406283b9002e01d4640401780e2001c61f800101ba055c6fd8f970426187400b86030fb632da01ecb5900860d540038c3f0072329c02d8395074e345403a8bf1018a320409d803d010d016e77e8d730c3e149c1994043883e010c68b403b800e30fc09d80df0bea17dc31386030252001c61f813b0002054c0a88d191a1a0f2c2bc84e7011100be06e848d0e89006e1ca8399066a01345f8400fa07238c40a24007803600bc687803b1902039c68a800f0c7e2d640038f0d17e100ee68a8b59007603a4653802f1a1e40e42fa861b050100ee0178d0f000234540078b59000e027a017cd1500b6344401d8d1700020d7401786b31c260264689829b074e023a017c05b1a2200bc630803b1a2e0d741db8051003612bc5ac80cb00c60f745f88395053a0cec2fd86c709e6038422840998076345c1ae80ee805f00ec0008099005e0bdc13f8d131d9a2fc41cc800716b1026620583fd1a2200ec68b835d076e006c257844f0d861b1434886b31fce344c05184910131028e4a384c681330f2c7f88811072a2fc406283dc80b72d6468a805b17e2026417a803b0036001c1ca83991a2635cc1b68222800f00ec68b8369053a17fc35c85fb0c6a17dc30180bf003612bc1ee83b907760ed468c8d1b1a262c6403f8241194e341c0608007196d026606d80e701d23204653814f01322fc408a86250d722d64031cd150002023c01d8d17003612bc065836900c502660738c8101d2329c0a780db0076345c08a8d870bf62d6414e804386d2345201dc03b00b602640218d0f00a2103417a810d1c6e3f140758dc709a62f72021cd1500762d6402183b9083e346204cc36f0077000400d8b59095e344401d8d150f620edc06580431a1e103404c839507ba1acc709829d013f370c5f840998086343c065801b095e00047668fc517e20bdc14e8d130bfe0e640ae403b9a2234545ac83b70076010e00d84af0085018e1ca83a7015e0f7201bc0bf053a00dc2fd8d190c6a018a044cd0104ee341a03acd1516b20da43d884271a2d01a614e80bf1d25016e0008dc2806f033c01b829d0bee17ec3018635010e3c74060839504e9010e81c85ff0d72003c388403d8c020a02007c001072a003a01dc3711a1d006e0858d150036345c01d822d1102345400d8d17000200f201dc01b007634441aa8d171a2a0ff40008b5916721b1c227803d897212c465b8d1902c205f201dc36d11f9006e22a8d1500760e5400d403b9a2a1034687825d07fa22045ac803d207217d42fb861b0d160bac18b831b1a2200442728015083e222c2138d19090a0454640401b881a343c000800e802740e41cb82ed1cb617da007c39d011e2fc2005c0c517c6021a003c3bb0772346c2db8d1880070e74021400180162fc45ac80d51a0e000468c8003196e3454034800f000e3402007c05900ea07e2003c007032a02940fd400b800234640018cb71a2a12d41dc8069017a006c1ee86b50c6a05d40058c3f0006) (ReplayFast.packedGroup 6 0x342c0819b1d9e3e4417382a30bbe13cc278863f0a1613242228b91000a1f340cb88870b421382035c52f093601043e0803b0086149c7bd805b131601f2020c04300760e3c297849b0a6201e400c8029035601043f287d10ff61e5c3d5877912ee1e82034c0091329017e1528a348077016c7e5803a80bb322c6c0403b80b61314293804300ba3e3c046803b003e0f2c026839280bb016c2628043009a0dfa02dc05b09e6017c171805d0086016c298817b190e01a41718dbd19060b84297802f09e616041cd85d104e21d82034c52f0a4e22e4298802f05c6016c27980431b7a16042aa85d100ca0b841384065948a2a6c4ce89d712a6018e268853e80b714bc17182e100b600342c08f6900ba05ec0bc823f047205ac3c9405b8b02016c11c804680b7149c02d8ffd008d016e021852700ba14c42be8bd107a205ec004803b0122016c444405d8b021e34050810e80870984021805d03d9017e73483b080bb0b8c021c05d09aa010c02f8e0501aa13d4197808c80bf010c26281ff04c21354696805f093a02ea02fc24b00bb131426a8d2d04c23fbc02e849d09bd017602184d500ba13d41d384c51a5a13242a881a90842405202ec043098a132427983b100963e040d5405b815601664489005102d013624884c4808f05ac418404389aa010c27a80471fc23cac2c04047808615a42988527008e01940268c8b0715013626a873b09e9011e26a804309ea011c7678348808f135402184f50a4e01bc03d873a808713541308d2d00861bd422986d10475010e2798043038a0fe4039404389e614bc298852700ca0cb449483f91b263abc096894902ca0b2a01fc1e5036900f626189791366067c4fd400784b6001a01dc3ad1f1e069a01cc5e110d900de1be86c8805f00244ca8859051e21aa010c85310ae1344011885b0aae169c010802f0a7a1ba427f85df067e216444681d30b862e841af8d68805f008c42b885309a2216c2ab85a70a7a1ba411584ff0bbe06dc19f88590afe214c0d6825b02d6170c083402380463d4442b85810aaa00bc2978853106a096c07c81f1108d00be42c802f0e6e0f4c3529044805f008c010802f10b20094429852710aa211440e82af037a1c7c000402f908a14a442a85a9004614bc40e8853037a13342c085550ace140442b853d0dd1008e010857f028e211401185290d9e215440e8103037a0b640004023828e21140108859004a214c293881d0fd60abc42a81bd000100860048845004214a4297885510a6008c11e824903a220d412d81ad103a325c18581bd0dca192429a81eb0eb22122011c023004214bc429852910aa133400488450b5220740de802f08fe155428086e90dba325c41a402f854614a4004802f03a208dc05a817d05cd00be297802b835a076a010c0090041008e00480550043265442c401b8bc22142009c013002f2154423884d04a6213c1f384cd0fe6211412a85a90b1e1b8464b881c8027213412d852d1be6094c42481351592213a008c5e110b5003e297878a8017267c0058adb001e25844f18011143a00242948a4b15623e0c7b98d328023003c557896113c60684681866d0dc214a47828ab0801f14bc56d800b8016056c2b38a4b143a09544b0800f0a5e135455a82a913c63e0c3338677038d003e005815b12c228745578025156a14a455889e304fa34ca005cab312c2002c55a89e3033e0aac52582511c320ebc3338aaf0cee149c7d28ab105721344480853e80172acc4f1819f0a5e2abc8158a1d0056292a003c83f10a6067c415400386f60992000c001001e000c1b68d0e8007002c68b800106aa001c61f8b590072000c68983ff00263452005c00106de003a000cb590002343c00583651a29002e0088d190002343c5ac800f0016008c6c385fb20723452005c0011a1e001c61f8d171dde002a008c0011a1e2d640078007187e107c2158d1708260042000c007187e2d6402c800f000232dc0018d1300ee025468d8d150196005c20f84271a32320401180dd02ae37f46ff905d0436343416e8d06802f005c68a8b591a2e0da400d8d190962220200dcd1516b2345c1b48021001e0bd40018d13000e10ac43d84110035005e00b802180060eb402680011cce32da00bc4af16b2345406580031a26003c04a8d1b0782001c61f8039002e0f3c68c8c0f1a2e00846bc8f47004500865ac8d150006344c00780951a360f040038c3f007212bc6078d1705ea114c00d4017801e001c0318ea0801f2d6400787b1000e30fc01c80031a2634441de8d150196077c035400f9a2a0e540018d13000232dc1cc839717e20a146874001807e2fc40078d0f0002005c1ca8ecc802f091400b8d15096a033c0018d13077e053403b8e4d007e2fc40078d0f004200bc04a8d1b04362c5c683402f8f62384c68a80cf000e30fc7c58b588043005c68a84b5019e000c68986b31af1003e0018d13002e345425a800e802f000c6898017076a345200bc0171a2e001c61f8d1509722d6401c8c0e802f346420f87b1002e3462007c00f16b1005e20f8d110006344c0038c3f08463f9c6408d891f9d000e68a80171a1e000c2fa903916b1000e00b8d0f00061a4430d829f1a22107c0118d18802f000c00b802117e1005e026800118e1000e0038c3f00062fc401783a71a1e345420b8395002e329c06f8001011a))) (q (q (ReplayFast.packedGroup 6 0x30840f78011035a06ec5e180e1061204946ca8ac6807700242e087250b063dd2018c445010900b603b80108053097c008401f9c3221c200cc02d0532007c0188de30cfa00b400c801f09e6003418480090052160429784ef151a03f4021810d06fa018403d4029803200a2018c29905f61ff47e9401f858e1fd42bf801f005a0b1c0c1803b18ee1fd429880190a5e00c4255800909e201d4025804f0b9201741708271007d01762e382671dde108c02b874d06b61d0c18f821901ba055405981128077135c18340318a6200b400f82c70b6a045c27a85990a5e00341668527006200243fa8c7705421554211806d00c900c60e68f450f85007e29382990a62007a016c527053214c4016801f85a60d4c018801f09ae1c12016c0230032149c297806b00ce03542c08f5100fe1554298800900c61d24180805d0216119444b83a909e600ec00887c5020e078c0cf802c80c73d44004806300c901fe14c8d9702860a441c9406391723d44004807f10823d440088009033e018c43888f1088e04045b8830908ca01b2031c00900c622f203fc9e9134a29340318abc80f725ac4b289450c8a24c2033c01900d60a6403d80d71ea20ec427780670ede1e9a032c065117101ee00c806b01b200a62558299076500667b48bdf0a620b340148527039a14bc130807f0fe615fc00c800d0fe21f943fd87d10f921e5c1ba83d9038101d654685b50b0a00cc2ce8187054210b43a44051804a1992016c839161d003e01185290a6a00b407d8dab1dda20e4008800f0cda340c431400f8dc205b464b800e805b16b47a982a31b5601446b581cf0fbe07443f5801d005a00c40eb80a5016a02e40908353087e11041f283f709020234058801100062004310883a80a301447a982df1b5616b403a8e7900c101462d68dab00a2361408583531a720fbc32040518b5a01446d58f5300f6048405b821d06a501ee767808880a33d4c6d5807b023a01442d682a31dfa021c04087cd07561eda043c01100063874337862f043a34e42478141024a22940de886480a316b47a98dab1d420bd405680b7079e01440438121087a0fbc21b808985be0182043c3fb087a03c42f387e880a3075c02880ec80f716b4043808905ea023c03d9016811f2bfc6228c4306d2015a044c5ad1b5601d457f8c4518820d8402b407580ea042a043c77100ad01ee07380e51d9501e6002853680ef3874438406180c207540f181dd185901d61f7821680a7014c72e40719f0621c200cc029003206aa035c29909560b3405d400380e221cc00188770bc6177c438887901420092001c023000614a443a400380e221cc008806b03463c143728671056a2174004800280d701ac439807180e214bc43b40718bc60014438406b80d621dc2f185df10e21eb443c406b8022008c0d1852910ea3c143728671056a185c42e4057906e01dc00a888b00221784440805700ea22240d2806b10be1d9c29482a300e22212035c077002a222c03a88890bc201ac44040778a5e222403ac5df11160054002863c80e705ac011c81b10420044039882b034a01d44188077106616ac1288529105a133457586790de6008c064882e80ef01d4418801100e620ac4108251000e01dc12f866d0dc214a4782882c80ef01d441885e100aa20a203ac68f00e620ac01287ff0b6a056c41785e31052006c479882711da206c00381ad06962082039c0050a5e1f2a038ccc71e2d01be08083e7024a18847a7850c80b7254c3b98955002a0014291405780ae002450889d3054a253a02bca3f13a605bc02b8e190cce19cc2fc805b0c2201ae156876680b705bc2fc8a11129e06c42948a8e80af253c0cf8998809b060400540478f022d1a011cf670ed63e92010cc5d0b8631d200dcc13092a006c7db81790bba05ec7df80ba80373edc0cc80b7014e02e424a874904f208a41e68e01012e13042ed8593023e0b6c16e802d03963b3c0708046802f09941318009049e21aa009cee90019004600b88530026004200bc00510a214bc5b5401190b6004400b802110a5005e426801710b214d4424802300360c4400b885908b60de4427881d01c61af4370876510690086002801a8023216c010884b009a0042010c85b207a14d442480570e6e0014429801710b21184294885500422072008c395002221440028853002e09b442c40578036216a011c01b009a212402b8859088a207429488550a5e1cdc0118021873e0082011c04d1092015c42c852910aa14bc011884a80af005c2268853000a2142026c5352079008e00d8853002e216429a884904621b6c339876708b60a8c40e8dab108a06c4423401389ca004a00bc4e50bbe216c009c0231096001c026884710a6005c02d884d106a0c4c00984ed0aaa1b6c377806a802f0134423885310920c3c27686db0dde015c2948835002e1554035c57f1ea23d9c42b405790a6212418784ed0db61b9c339804d108e207402b884500d6115c151824280d714a442a405b809a16ac423881d10a6015c231852d108a171442a82a306623c1202bc009055a015c07b884910a206b400383d919dd01361ca8859005e0112002c00500b6013202fc00912f6017c42b40438a4e39641fc8d528083247445e403b901221f41178848800b001402d84c4800b010401d8043071e016c24c849b0a4e1f047bd809100d6) (ReplayFast.packedGroup 6 0x340cd801e802300940088008804f002c00440258012006e00e80690a62006a00fc5e3003d007600280098012177c00e400b8a620052004c5df004a000c3878dad0012002c2728027131e00f470c8984804f0094013800900061c3c0e186570dba002c272803d008a215c78284ed13fa0c241d88e731841009e01280030e1e1b7400584e50062309200ec00b116d006e00e8056800f06b401f8007008d0056034801500ae001400d801d801616f42f189ff009a245a00dc015004e00140ce40158bbe002c01288b68027098434284d507de1054239400183b20002005c0370032002a008c72b0dfa004a005c0370a62006c2d980350532010c00e83a9006e007408781b9006a006c2d982990086365c47985bd06120c8419780150546002c2938723005a00a427784f30aaa170438787131b5a1aec376802f049a00cc02d85e30022013446440338bc600441ac8ddd061a11b44c4402f8b3a37dc1fd8032802b00dc00e810f037200d400d85b30532010c6cb802e80173e142f1800b08960052017c5bd00a600bc08581b48027004c045832b009100d601d8036805316942d18a1f0df223ac0c08a12803b00dc0028037001a32bc2d9801b11da066c2de8dbd00a2087c29380190a6213cc14c83530052007402081e90072208c16b80348053178c006819b002221c400580290cde1afc00a804d121a091c48140158022171c00a806f11f50146013803780be081c030801b00be01642e3805506aa0054012870700a200dc6da80e0806f16cc22a803680a3009410385bd00a2079c2e0870f1b5a1aec503805c80c3000c3878dad0bc6147400fc01f0021017e823805480bb36944f240598a560156146804b8eda15b42f8403787de00da021c1c90725006e251801a805b09ec2eb402b81f600b200dc749004a010c025801b0bc6004451480f30ace397c15380e10baa0ae40cd8591015200aa025c043052a1d4c02585550bb6175423f8593041a1762025c77f0e920094021801b0246178c56789ab15a221c42a987008087006c0138053004e16f402580430336006c2f180110016027413287570f35014e2f1804f80222dd4005404380860034013801b0b7a0c9c232836a8087009c2de84f50b2e16441b5801b08ca128c1a38442805b178c016403f803a008a01cc8cb1182230c46285610a4900660028018804f009c29784ef0652149c3fc8013002d009e2938143007600e45c3803f0ae216cc7d685311b2e0d0c81383ef000a006401d85711f5a1554293852f008613d400684d7004e01941a982af04e1010e0278da6807f1fcc087831c804f0074013403b84c20e1a01cc2c90ae63ae2018c5df0079000e0188005000600242ef85bd007617042d1803908a6116401f803d035a042c5c882df00f216042878511031100fe018803908a600242ef8003000a00f40d68200807300e4018403b888a00e601c80050012011201ccf6906f213043e0895f060500c600185df006216f42f189b10086148407f85310fc500c600185bd0bc600242ef89b1008614842e085a31d29000e3a4849b0032409400185e30e92126c0088251094600fc2da8009008a32b412f866f0d7e00e46da803109c200ec2d18ace807300442de800b07ce2dd4037880b080500de0c680531d92104a015c0110c9a21c200ec069002200dc2978039003a0024294810305aa00aa01cc055054a002401c4055854a002402a8866806f0a94004886a802b22a402c805d002a14d429589ef159622e44b58037034631ec37286711c32294a02ec5310a5e2a0a02cc05907da14c402c85e3007d01660029047002900fe560803f135100a60088dd7005100de01b896a8083007401740378012289c15289ee804f232c49288910e96017c3658944803b002415186cf031e14bc2bf81ad00e5005e03188b1206e007433e8373002d007602e801d0082005e00b801d00b1005e00b805d108222f445a801102d20cf200bc05d117a05a40088017003a2104013805d00b2008c0cf806102220102013c0631162205c00e805900222104448801706120ca402b83d9074a1ab432d802700ce083a013c05d02d222f200ec063116240dc00b884100ba22f40088003102e007445a802708f50076148852702860a64378401780220df4420801d0d8219c40338016803b018c45885e1117e0074085837d00d60dcc44f875b032219f44538e631b4a0c2425d84b7100e30aa00ec8411122042c1be881700d60174041807d006e029406a872d195e024c00e81fd18960e5c61c8c5504063132035c05d117a05a4420801100ce004402e88bd00da22d40358ed480db004402e88bd0a4e22e4268854100d71bcc335837d002d018602e88bd041e1954377854109a20182033c19f1061018e0018841102e018c00288b480c7017445e826f0021018629388b880bb0174458813f206d01760088005116a0174011802f0006386433686e10cb2210464b88b9184215940f7820b0b01017600280268097006c49140438bc600fe40780250bc600fc00884e50a3a00240e1870f007606b40708025204a004427285bd0a6e36d4005815f0136040408c403f8bc6177c4ba8025007e2b7465286e50ce200240388010807f178c2ef8975034200940048871007e2b6464b86e50ce23864008403f8bc616f443885df12ea0684012800909ca)) (q (ReplayFast.packedGroup 3 0x14007845b00020b3c02740018006003c01f800b0216111401080030016042c01f800f001a2c0c2d680070012316420d8ea1086e02e4619834d00010026581800918b500362948002801704cc001400986be015a003c36500ad0016002804b003200240f98536800b0a6400185ab021e00b402580030b5614d40028057001e170c2978006801314d40014005843a2f2a001c0170012001400580e1033601a4298801500061c3c6d6801e8017003400583850026006a006c025001a009c001870f1b5a00740048069002200ac0454011804a3d7c01380091d9e36f46a085f2801b007401380030e1e36b400480690022) (ReplayFast.packedGroup 0 0xc00785c3000614d400180230016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25350 : (runProg 6 (evenMask 217) (s25350,get4 s25350 0) p25350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h68 h76 h84 h94 h96 h104 h107 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s25350 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z4734 u12 12) u76 76) u78 78) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5419 u93 93),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6994,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3372⟩,⟨⟨Z247,(R (R Z4842 u12 12) u76 76),Z247,Z247⟩,⟨Z1372,Z5683,Z1372,Z1372⟩,⟨Z2401,Z7217,Z2401,Z2401⟩,Z3609⟩,⟨⟨Z459,(R Z5001 u78 78),Z459,Z459⟩,⟨(R u65 Z1701 65),(R Z6737 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u52 52),Z7568,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3825⟩,⟨⟨(R u1 Z814 1),(R (R Z5198 u86 86) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,(R Z6848 u68 68),Z1899,Z1899⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1145 7),Z5471,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2221 107),Z7069,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3427⟩,⟨⟨(R u71 Z319 71),(R (R Z4867 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1393,Z5710,Z1393,Z1393⟩,⟨Z2437,(R Z7302 u104 104),Z2437,Z2437⟩,Z3663⟩,⟨⟨(R Z540 u76 76),(R (R Z5066 u84 84) u86 86),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1744,(R (R Z6759 u68 68) u104 104),Z1744,Z1744⟩,⟨Z2658,(R Z7607 u104 104),Z2658,Z2658⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨Z877,(R Z5272 u86 86),Z877,Z877⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6880 u68 68),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z3019 57),(R Z4248 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4782 u12 12) u76 76) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1203 u32 32),(R Z5527 u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u107 Z2240 107),Z7100,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3503⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1578 u32 32),Z5817,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z7446,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3715⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5103 u84 84) u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1768,(R Z6793 u68 68),Z1768,Z1768⟩,⟨(R (R Z2744 u54 54) u61 61),Z7734,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4004 u12 12) u76 76)⟩,⟨⟨Z938,(R Z5322 u90 90),Z938,Z938⟩,⟨(R u7 Z1993 7),Z6900,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3095 u52 52) u58 58),Z4475⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4802 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5655,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2280,Z7138,Z2280,Z2280⟩,Z3547⟩,⟨⟨(R u1 Z398 1),(R (R Z4951 u78 78) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5862,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u121 Z2551 121),Z7512,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3780⟩,⟨⟨(R u71 Z740 71),(R Z5150 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1827,(R Z6814 u68 68),Z1827,Z1827⟩,⟨(R Z2850 u56 56),(R Z7808 u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4048 u12 12) u76 76)⟩,⟨⟨Z981,(R Z5372 u90 90),Z981,Z981⟩,⟨(R Z2054 u56 56),Z6938,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u64 (R u62 Z3267 62) 64),Z4588⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4739 u12 12) u76 76) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1088,Z5443,Z1088,Z1088⟩,⟨Z2164,Z7037,Z2164,Z2164⟩,Z3382⟩,⟨⟨Z270,(R (R Z4847 u12 12) u76 76),Z270,Z270⟩,⟨Z1378,Z5689,Z1378,Z1378⟩,⟨(R Z2423 u43 43),Z7250,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3620⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5017 u78 78),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1712,(R Z6741 u68 68),Z1712,Z1712⟩,⟨(R u116 Z2642 116),Z7581,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3839⟩,⟨⟨(R u65 Z843 65),(R Z5215 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1909,(R Z6856 u68 68),Z1909,Z1909⟩,(R u57 Z2945 57),(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1158 71),Z5488,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2225 107),Z7075,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3443⟩,⟨⟨(R u71 Z324 71),(R (R Z4882 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1403,Z5734,Z1403,Z1403⟩,⟨(R u107 Z2444 107),Z7333,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3674⟩,⟨⟨Z621,(R (R Z5076 u84 84) u90 90),Z621,Z621⟩,⟨Z1752,(R Z6771 u68 68),Z1752,Z1752⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7618 u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3947⟩,⟨⟨Z889,(R Z5285 u86 86),Z889,Z889⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z6887,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,(R u57 Z3033 57),(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5541 u93 93),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2254,Z7108,Z2254,Z2254⟩,Z3515⟩,⟨⟨(R u7 Z340 7),(R (R Z4914 u78 78) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1588 96),Z5822,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7474 u104 104),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3733⟩,⟨⟨(R u7 Z710 7),(R Z5128 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1790 u43 43),(R Z6798 u68 68),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2764,(R Z7749 u104 104),Z2764,Z2764⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z958,(R (R Z5339 u90 90) u93 93),Z958,Z958⟩,⟨(R u71 Z2016 71),Z6919,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3231,Z4508⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4809 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1346,Z5661,Z1346,Z1346⟩,⟨Z2310,Z7152,Z2310,Z2310⟩,Z3564⟩,⟨⟨(R u65 Z418 65),(R Z4959 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1659,(R Z6715 u68 68),Z1659,Z1659⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7518,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3786⟩,⟨⟨(R u71 Z748 71),(R Z5168 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1836,(R Z6832 u68 68),Z1836,Z1836⟩,⟨(R u120 Z2854 120),(R Z7845 u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z4076 u78 78)⟩,⟨⟨(R Z992 u52 52),(R Z5380 u90 90),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u57 Z2091 57),Z6949,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3319,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4745 u12 12) u76 76) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5448,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7055,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3388⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4857 u12 12) u76 76),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1385,Z5694,Z1385,Z1385⟩,⟨(R u107 Z2428 107),(R Z7273 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3642⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z5037 u78 78),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1726,(R Z6745 u68 68),Z1726,Z1726⟩,⟨(R u116 Z2646 116),Z7590,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3861⟩,⟨⟨(R u65 Z851 65),(R Z5247 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1922,(R Z6862 u68 68),Z1922,Z1922⟩,(R u121 Z2955 121),(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1167 71),Z5493,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2232 107),Z7084,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3469⟩,⟨⟨(R u71 Z328 71),(R (R Z4887 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1461,Z5769,Z1461,Z1461⟩,⟨Z2459,Z7398,Z2459,Z2459⟩,Z3690⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5086 u84 84) u90 90),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1758,(R Z6782 u68 68),Z1758,Z1758⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7646,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5297 u86 86),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z6891,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,(R u121 Z3055 121),Z4342⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1242 57),(R Z5559 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2267 u12 12) u43 43),Z7120,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3522⟩,⟨⟨(R u7 Z344 7),(R (R Z4927 u78 78) u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1605 u93 93),Z5839,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u57 Z2518 57),Z7494,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3750⟩,⟨⟨(R u7 Z719 7),(R Z5134 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1805 107),(R Z6802 u68 68),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7754 u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨(R Z968 u84 84),(R Z5356 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),Z6923,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3256,Z4548⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1355,Z5666,Z1355,Z1355⟩,⟨Z2332,Z7157,Z2332,Z2332⟩,Z3570⟩,⟨⟨(R u65 Z427 65),(R (R Z4977 u78 78) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1674 1),(R Z6720 u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2590 116),Z7539,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3803⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5173 u84 84),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u116 Z1858 116),(R Z6839 u68 68),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u120 Z2859 120),(R Z4096 u78 78)⟩,⟨⟨Z1032,(R Z5396 u90 90),Z1032,Z1032⟩,⟨(R u121 Z2115 121),Z6961,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3328,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4750 u12 12) u76 76) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1137 7),Z5453,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2216 107),Z7060,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3417⟩,⟨⟨(R u7 Z315 7),(R (R Z4862 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1389,Z5701,Z1389,Z1389⟩,⟨(R u107 Z2432 107),Z7297,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3649⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5056 u78 78),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1735,(R Z6753 u68 68),Z1735,Z1735⟩,⟨Z2651,Z7594,Z2651,Z2651⟩,Z3868⟩,⟨⟨Z859,(R Z5252 u86 86),Z859,Z859⟩,⟨Z1928,(R Z6868 u68 68),Z1928,Z1928⟩,(R u121 Z2962 121),(R Z4215 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4774 u12 12) u76 76) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1174 71),(R Z5522 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2236 107),(R Z7090 u104 104),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3491⟩,⟨⟨(R u71 Z332 71),(R (R Z4896 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1553,Z5778,Z1553,Z1553⟩,⟨Z2472,Z7416,Z2472,Z2472⟩,Z3696⟩,⟨⟨Z654,(R Z5092 u84 84),Z654,Z654⟩,⟨Z1762,(R Z6787 u68 68),Z1762,Z1762⟩,⟨Z2719,(R Z7713 u104 104),Z2719,Z2719⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨Z922,(R Z5316 u90 90),Z922,Z922⟩,⟨(R u7 Z1986 7),Z6895,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3059 121),Z4368⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5568 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2273 107),Z7129,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3531⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z4937 u78 78) u90 90),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u96 Z1637 96),Z5846,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2542 121),Z7498,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3763⟩,⟨⟨(R u7 Z725 7),(R Z5141 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,(R Z6808 u68 68),Z1820,Z1820⟩,⟨Z2837,(R Z7771 u104 104),Z2837,Z2837⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨Z973,(R Z5362 u90 90),Z973,Z973⟩,⟨Z2041,Z6932,Z2041,Z2041⟩,(R (R Z3260 u125 125) u128 128),Z4564⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4825 u12 12) u76 76) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1363,Z5671,Z1363,Z1363⟩,⟨(R (R Z2344 u110 110) u125 125),Z7173,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3593⟩,⟨⟨Z436,(R Z4994 u78 78),Z436,Z436⟩,⟨(R u65 Z1694 65),(R Z6732 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2629,(R Z7552 u104 104),Z2629,Z2629⟩,Z3821⟩,⟨⟨(R u96 Z794 96),(R Z5182 u84 84),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1894,(R (R Z6843 u68 68) u104 104),Z1894,Z1894⟩,Z2865,(R Z4116 u78 78)⟩,⟨⟨Z1049,(R Z5402 u90 90),Z1049,Z1049⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6976,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3353,Z4702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4735 u12 12) u76 76) u78 78) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,(R Z5421 u93 93),Z1077,Z1077⟩,⟨(R (R Z2159 u46 46) u58 58),Z6995,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3373⟩,⟨⟨Z267,(R (R Z4843 u12 12) u76 76),Z267,Z267⟩,⟨Z1373,Z5685,Z1373,Z1373⟩,⟨Z2404,(R Z7222 u104 104),Z2404,Z2404⟩,Z3610⟩,⟨⟨(R Z462 u12 12),(R Z5005 u78 78),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1703 65),(R Z6738 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2637 u52 52),Z7569,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3830⟩,⟨⟨(R u1 Z817 1),(R (R Z5201 u86 86) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1900,(R Z6849 u68 68),Z1900,Z1900⟩,(R u57 Z2939 57),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1146 7),Z5472,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2222 107),Z7070,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3428⟩,⟨⟨(R u71 Z320 71),(R (R Z4876 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1394,Z5716,Z1394,Z1394⟩,⟨(R u107 Z2439 107),Z7308,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3665⟩,⟨⟨Z599,(R (R Z5069 u84 84) u86 86),Z599,Z599⟩,⟨Z1746,(R Z6760 u68 68),Z1746,Z1746⟩,⟨Z2659,Z7608,Z2659,Z2659⟩,(R Z3903 u84 84)⟩,⟨⟨Z879,(R Z5273 u86 86),Z879,Z879⟩,⟨(R (R Z1949 u46 46) u54 54),Z6884,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3020 57),(R Z4252 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4783 u12 12) u76 76) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1205 u56 56),(R Z5528 u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2241 107),(R Z7102 u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3505⟩,⟨⟨(R u7 Z337 7),(R (R Z4906 u78 78) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1584 96),Z5818,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7461,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3725⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5108 u84 84) u93 93),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1771,(R Z6794 u68 68),Z1771,Z1771⟩,⟨Z2757,Z7741,Z2757,Z2757⟩,(R (R Z4008 u12 12) u76 76)⟩,⟨⟨Z940,(R Z5326 u90 90),Z940,Z940⟩,⟨(R u7 Z1995 7),Z6901,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u116 Z3117 116),Z4484⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4803 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5657,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2282,Z7145,Z2282,Z2282⟩,Z3550⟩,⟨⟨(R u1 Z401 1),(R Z4954 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5865,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2556,Z7514,Z2556,Z2556⟩,Z3782⟩,⟨⟨(R u71 Z742 71),(R Z5151 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1829,(R Z6818 u68 68),Z1829,Z1829⟩,⟨Z2851,(R Z7823 u104 104),Z2851,Z2851⟩,(R (R Z4052 u78 78) u84 84)⟩,⟨⟨Z982,(R Z5375 u90 90),Z982,Z982⟩,⟨(R Z2055 u56 56),Z6939,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u64 (R u62 Z3276 62) 64),Z4636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4741 u12 12) u76 76) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5444,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2171,Z7046,Z2171,Z2171⟩,Z3384⟩,⟨⟨Z286,(R (R Z4848 u12 12) u76 76),Z286,Z286⟩,⟨Z1379,Z5691,Z1379,Z1379⟩,⟨Z2425,(R Z7252 u104 104),Z2425,Z2425⟩,Z3633⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z5020 u78 78),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1718,(R Z6742 u68 68),Z1718,Z1718⟩,⟨(R u116 Z2643 116),Z7584,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3854⟩,⟨⟨(R u65 Z845 65),(R (R Z5223 u86 86) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,(R (R Z6858 u68 68) u104 104),Z1919,Z1919⟩,(R u57 Z2946 57),(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1161 71),Z5489,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2226 107),(R Z7077 u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3446⟩,⟨⟨(R u71 Z325 71),(R (R Z4883 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1409,Z5737,Z1409,Z1409⟩,⟨(R u107 Z2446 107),Z7340,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3675⟩,⟨⟨Z625,(R (R Z5078 u84 84) u90 90),Z625,Z625⟩,⟨Z1755,(R Z6772 u68 68),Z1755,Z1755⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7623 u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R (R (R Z3974 u12 12) u76 76) u78 78)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5292 u86 86),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6888,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u121 Z3045 121),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5544 u93 93),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2256,Z7110,Z2256,Z2256⟩,Z3517⟩,⟨⟨(R u7 Z341 7),(R (R Z4919 u78 78) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1589 96),Z5826,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2507,Z7490,Z2507,Z2507⟩,Z3737⟩,⟨⟨(R u7 Z713 7),(R Z5130 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1791 u43 43),(R Z6799 u68 68),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7750,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R Z964 u84 84),(R Z5352 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),Z6920,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3237 u61 61),Z4516⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4811 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1347,Z5662,Z1347,Z1347⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7153 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3566⟩,⟨⟨(R u65 Z421 65),(R Z4961 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1663 1),(R Z6716 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7523,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3787⟩,⟨⟨(R u71 Z749 71),(R Z5170 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1844 u52 52),(R Z6833 u68 68),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u120 Z2855 120),(R Z4080 u78 78)⟩,⟨⟨(R Z993 u52 52),(R Z5381 u90 90),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u57 Z2093 57),Z6951,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3323,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4746 u12 12) u76 76) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1129,Z5449,Z1129,Z1129⟩,⟨(R Z2186 u122 122),Z7056,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3390⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4858 u12 12) u76 76),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1386,Z5696,Z1386,Z1386⟩,⟨Z2429,Z7293,Z2429,Z2429⟩,Z3644⟩,⟨⟨(R Z514 u12 12),(R Z5038 u78 78),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1729,(R Z6747 u68 68),Z1729,Z1729⟩,⟨(R u116 Z2647 116),Z7591,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3862⟩,⟨⟨(R u65 Z853 65),(R Z5248 u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1923,(R (R Z6864 u68 68) u104 104),Z1923,Z1923⟩,(R u121 Z2956 121),(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4767 u12 12) u76 76) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1169 71),Z5494,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2233 107),Z7085,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3471⟩,⟨⟨(R u71 Z329 71),(R (R Z4888 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5770,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u64 Z2462 64),(R Z7406 u104 104),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3691⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5087 u84 84) u90 90),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1759,(R Z6783 u68 68),Z1759,Z1759⟩,⟨(R u116 Z2706 116),Z7690,(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R (R (R Z3984 u12 12) u76 76) u86 86)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5302 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1977,Z6892,Z1977,Z1977⟩,(R u121 (R u107 Z3056 107) 121),Z4344⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4793 u12 12) u76 76) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1245 57),(R Z5564 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2269 107),Z7121,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3524⟩,⟨⟨(R u71 Z362 71),(R (R Z4930 u78 78) u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5841,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u121 Z2535 121),Z7495,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3754⟩,⟨⟨(R u7 Z720 7),(R Z5136 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1814,(R Z6803 u68 68),Z1814,Z1814⟩,⟨(R Z2771 u125 125),(R Z7759 u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨Z969,(R Z5357 u90 90),Z969,Z969⟩,⟨(R u71 Z2023 71),Z6924,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3257,Z4552⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1358,Z5667,Z1358,Z1358⟩,⟨Z2334,(R Z7158 u104 104),Z2334,Z2334⟩,Z3572⟩,⟨⟨(R u65 Z428 65),(R (R Z4978 u78 78) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1675 1),(R Z6721 u68 68),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2602 116),(R Z7541 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3805⟩,⟨⟨(R Z780 u12 12),(R Z5174 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1871,(R Z6840 u68 68),Z1871,Z1871⟩,(R u120 Z2860 120),(R Z4100 u78 78)⟩,⟨⟨Z1044,(R Z5397 u90 90),Z1044,Z1044⟩,⟨(R u121 Z2117 121),Z6965,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3341,Z4670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4751 u12 12) u76 76) u84 84) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1139 7),Z5457,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2217 107),Z7061,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3422⟩,⟨⟨(R u7 Z316 7),(R (R Z4863 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1390,Z5703,Z1390,Z1390⟩,⟨(R u107 Z2433 107),Z7298,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3651⟩,⟨⟨Z531,(R (R (R Z5059 u84 84) u86 86) u93 93),Z531,Z531⟩,⟨Z1738,(R Z6754 u68 68),Z1738,Z1738⟩,⟨Z2652,Z7596,Z2652,Z2652⟩,Z3875⟩,⟨⟨Z864,(R Z5254 u86 86),Z864,Z864⟩,⟨Z1931,(R (R Z6874 u68 68) u104 104),Z1931,Z1931⟩,(R u121 Z2963 121),(R Z4224 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4776 u12 12) u76 76) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1175 71),(R Z5524 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2237 107),Z7091,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3498⟩,⟨⟨(R u71 Z333 71),(R (R Z4897 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1566,Z5782,Z1566,Z1566⟩,⟨(R u64 Z2473 64),(R Z7418 u104 104),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3708⟩,⟨⟨Z657,(R Z5095 u84 84),Z657,Z657⟩,⟨Z1763,(R Z6789 u68 68),Z1763,Z1763⟩,⟨Z2735,Z7714,Z2735,Z2735⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨Z924,(R Z5317 u90 90),Z924,Z924⟩,⟨(R u7 Z1987 7),(R Z6896 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4798 u12 12) u76 76) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5571 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2274 107),Z7130,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3534⟩,⟨⟨Z387,(R (R Z4942 u78 78) u90 90),Z387,Z387⟩,⟨(R u96 Z1638 96),Z5848,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 Z2544 121),Z7504,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3775⟩,⟨⟨(R u71 Z733 71),(R Z5142 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1822,(R Z6810 u68 68),Z1822,Z1822⟩,⟨Z2838,(R Z7777 u104 104),Z2838,Z2838⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z975,(R Z5363 u90 90),Z975,Z975⟩,⟨Z2048,Z6933,Z2048,Z2048⟩,(R (R Z3261 u125 125) u128 128),Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4838 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1365,Z5680,Z1365,Z1365⟩,⟨(R (R Z2345 u110 110) u125 125),Z7195,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3594⟩,⟨⟨Z440,(R Z4995 u78 78),Z440,Z440⟩,⟨(R u65 Z1695 65),(R Z6733 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,(R Z7557 u104 104),Z2632,Z2632⟩,Z3822⟩,⟨⟨(R u96 Z804 96),(R Z5188 u84 84),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1895,(R Z6844 u68 68),Z1895,Z1895⟩,Z2868,(R Z4120 u78 78)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R Z5407 u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6978,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3355,Z4716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4736 u12 12) u76 76) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1079,(R Z5424 u93 93),Z1079,Z1079⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6996 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3375⟩,⟨⟨Z268,(R (R Z4844 u12 12) u76 76),Z268,Z268⟩,⟨Z1375,Z5687,Z1375,Z1375⟩,⟨Z2411,Z7229,Z2411,Z2411⟩,Z3611⟩,⟨⟨(R Z464 u12 12),(R Z5014 u78 78),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u65 Z1704 65),(R Z6739 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2638 u52 52),Z7570,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3833⟩,⟨⟨(R u1 Z823 1),(R (R Z5207 u86 86) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1903,(R (R Z6851 u68 68) u104 104),Z1903,Z1903⟩,(R u57 Z2940 57),(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1148 7),Z5481,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2223 107),Z7073,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3430⟩,⟨⟨(R u71 Z321 71),(R (R Z4878 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1396,Z5732,Z1396,Z1396⟩,⟨Z2441,Z7309,Z2441,Z2441⟩,Z3670⟩,⟨⟨Z609,(R (R Z5071 u84 84) u86 86),Z609,Z609⟩,⟨Z1749,(R Z6764 u68 68),Z1749,Z1749⟩,⟨Z2665,(R Z7613 u104 104),Z2665,Z2665⟩,Z3915⟩,⟨⟨Z882,(R Z5275 u86 86),Z882,Z882⟩,⟨(R (R Z1950 u46 46) u54 54),Z6885,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z3022 57),(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5530 u93 93),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2242,Z7103,Z2242,Z2242⟩,Z3506⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4907 u78 78) u84 84) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1585 96),Z5819,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z7463 u104 104),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3727⟩,⟨⟨Z705,(R (R Z5113 u84 84) u93 93),Z705,Z705⟩,⟨(R Z1787 u43 43),(R Z6795 u68 68),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2758,Z7742,Z2758,Z2758⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z942,(R (R Z5328 u90 90) u93 93),Z942,Z942⟩,⟨(R u7 Z1996 7),Z6905,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3120 u122 122) u128 128),Z4487⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4805 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5658,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2294 u76 76),Z7146,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3551⟩,⟨⟨(R u1 Z402 1),(R Z4955 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u96 Z1649 96),Z5871,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2560,Z7515,Z2560,Z2560⟩,Z3783⟩,⟨⟨(R u71 Z745 71),(R Z5155 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1831,(R Z6829 u68 68),Z1831,Z1831⟩,⟨(R u120 Z2852 120),(R Z7826 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R Z4056 u78 78) u86 86)⟩,⟨⟨Z984,(R Z5376 u90 90),Z984,Z984⟩,⟨Z2083,(R Z6941 u104 104),Z2083,Z2083⟩,Z3317,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4743 u12 12) u76 76) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5446,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2177,(R Z7048 u104 104),Z2177,Z2177⟩,Z3385⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4849 u12 12) u76 76),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1381,Z5692,Z1381,Z1381⟩,⟨(R Z2426 u43 43),Z7265,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3635⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5029 u78 78),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1723,(R (R Z6743 u68 68) u104 104),Z1723,Z1723⟩,⟨(R u116 Z2644 116),Z7588,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3858⟩,⟨⟨(R u65 Z847 65),(R (R Z5228 u86 86) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1920,(R Z6859 u68 68),Z1920,Z1920⟩,(R u57 Z2947 57),(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1163 71),Z5490,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2228 107),Z7082,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3452⟩,⟨⟨(R u71 Z326 71),(R (R Z4884 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1427 96),Z5746,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2451,(R Z7357 u104 104),Z2451,Z2451⟩,Z3679⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5081 u84 84) u90 90),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1756,(R Z6779 u68 68),Z1756,Z1756⟩,⟨(R u116 Z2700 116),Z7639,(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R (R (R Z3976 u12 12) u76 76) u78 78)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5293 u86 86),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z6889,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,(R u121 (R u107 Z3047 107) 121),Z4328⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,(R Z5549 u93 93),Z1235,Z1235⟩,⟨Z2259,(R Z7113 u104 104),Z2259,Z2259⟩,Z3519⟩,⟨⟨(R u7 Z342 7),(R (R Z4920 u78 78) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1597,Z5837,Z1597,Z1597⟩,⟨(R u57 Z2509 57),Z7491,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3738⟩,⟨⟨(R u7 Z714 7),(R Z5131 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 Z1796 107),(R Z6800 u68 68),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7751,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R Z966 u84 84),(R Z5353 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),Z6921,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3254,Z4524⟩⟩,⟨⟨⟨Z164,(R (R Z4812 u12 12) u76 76),Z164,Z164⟩,⟨Z1349,Z5664,Z1349,Z1349⟩,⟨(R (R Z2318 u46 46) u61 61),Z7154,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3568⟩,⟨⟨(R u65 Z422 65),(R (R Z4967 u78 78) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1666 1),(R Z6717 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7524,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R u71 Z751 71),(R Z5171 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 Z1847 116),(R (R Z6834 u68 68) u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u120 Z2856 120),(R Z4084 u78 78)⟩,⟨⟨(R Z994 u52 52),(R Z5390 u90 90),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u57 Z2102 57),Z6953,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3326,Z4660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4747 u12 12) u76 76) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1132 7),Z5450,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7058,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3413⟩,⟨⟨(R u7 Z306 7),(R (R Z4860 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1387,Z5697,Z1387,Z1387⟩,⟨Z2430,Z7294,Z2430,Z2430⟩,Z3645⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5040 u78 78),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1731,(R Z6750 u68 68),Z1731,Z1731⟩,⟨(R u116 Z2648 116),(R Z7592 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3864⟩,⟨⟨(R u65 Z854 65),(R Z5250 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,(R Z6865 u68 68),Z1924,Z1924⟩,(R u121 Z2957 121),(R Z4176 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z4768 u12 12) u76 76) u86 86) u90 90),Z35,Z35⟩,⟨(R u71 Z1171 71),Z5504,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2234 107),Z7087,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3472⟩,⟨⟨(R u71 Z330 71),(R (R Z4892 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5772,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2463,Z7408,Z2463,Z2463⟩,Z3692⟩,⟨⟨(R Z651 u93 93),(R (R Z5088 u84 84) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1760,(R Z6784 u68 68),Z1760,Z1760⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7705,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R (R (R Z3986 u12 12) u76 76) u90 90)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5309 u86 86),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u7 Z1981 7),Z6893,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3057 121),Z4350⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u57 Z1248 57),(R Z5566 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2270 107),(R Z7123 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3527⟩,⟨⟨(R u71 Z363 71),(R (R Z4933 u78 78) u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5842,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u121 Z2538 121),(R Z7496 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3756⟩,⟨⟨(R u7 Z722 7),(R Z5137 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,(R Z6806 u68 68),Z1818,Z1818⟩,⟨Z2825,(R Z7762 u104 104),Z2825,Z2825⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z971,(R Z5358 u90 90),Z971,Z971⟩,⟨(R Z2024 u104 104),Z6925,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R Z3258 u125 125) u128 128),Z4560⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1359,Z5668,Z1359,Z1359⟩,⟨Z2336,(R Z7163 u104 104),Z2336,Z2336⟩,Z3574⟩,⟨⟨(R u65 Z430 65),(R Z4991 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1689 65),(R Z6724 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7547 u104 104),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3806⟩,⟨⟨(R Z782 u32 32),(R Z5177 u84 84),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1879,(R Z6841 u68 68),Z1879,Z1879⟩,Z2862,(R Z4108 u78 78)⟩,⟨⟨Z1046,(R Z5398 u90 90),Z1046,Z1046⟩,⟨(R u121 Z2119 121),Z6972,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3351,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1141 7),Z5466,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2219 107),(R Z7063 u104 104),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3424⟩,⟨⟨(R u7 Z317 7),(R (R Z4864 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1391,Z5704,Z1391,Z1391⟩,⟨(R u107 Z2434 107),Z7299,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3656⟩,⟨⟨(R u107 Z535 107),(R (R Z5061 u84 84) u86 86),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1740,(R Z6756 u68 68),Z1740,Z1740⟩,⟨Z2655,Z7605,Z2655,Z2655⟩,Z3880⟩,⟨⟨Z866,(R Z5256 u86 86),Z866,Z866⟩,⟨Z1937,(R (R Z6877 u68 68) u104 104),Z1937,Z1937⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4227 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4777 u12 12) u76 76) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1182,(R Z5525 u93 93),Z1182,Z1182⟩,⟨(R u107 Z2238 107),Z7096,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3500⟩,⟨⟨Z334,(R (R Z4899 u12 12) u76 76),Z334,Z334⟩,⟨(R Z1574 u32 32),Z5784,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u64 Z2474 64),Z7437,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3712⟩,⟨⟨Z663,(R Z5096 u84 84),Z663,Z663⟩,⟨Z1764,(R Z6790 u68 68),Z1764,Z1764⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7718 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩,⟨⟨Z926,(R Z5319 u90 90),Z926,Z926⟩,⟨(R u7 Z1990 7),Z6897,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3071,(R Z4420 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1302,(R Z5576 u93 93),Z1302,Z1302⟩,⟨(R u107 Z2276 107),(R Z7132 u104 104),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3545⟩,⟨⟨(R u1 Z389 1),(R (R Z4945 u78 78) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1640 96),Z5849,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2548 121),Z7508,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3776⟩,⟨⟨(R u71 Z736 71),(R Z5146 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1823,(R Z6811 u68 68),Z1823,Z1823⟩,⟨(R Z2848 u56 56),(R Z7798 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4046 u12 12) u76 76)⟩,⟨⟨Z976,(R Z5366 u90 90),Z976,Z976⟩,⟨Z2052,Z6934,Z2052,Z2052⟩,(R Z3263 u125 125),Z4584⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4839 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1369,Z5681,Z1369,Z1369⟩,⟨(R (R Z2346 u110 110) u125 125),Z7207,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3595⟩,⟨⟨Z446,(R Z4996 u78 78),Z446,Z446⟩,⟨(R u65 Z1698 65),(R Z6734 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2633,(R Z7558 u104 104),Z2633,Z2633⟩,Z3823⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z5193 u86 86) u90 90),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1897,(R Z6845 u68 68),Z1897,Z1897⟩,Z2877,(R (R Z4124 u84 84) u86 86)⟩,⟨⟨(R Z1072 u86 86),(R Z5411 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2136,Z6988,Z2136,Z2136⟩,Z3357,Z4732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z4737 u12 12) u76 76) u78 78) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1082,(R Z5425 u93 93),Z1082,Z1082⟩,⟨(R (R Z2162 u46 46) u58 58),Z7001,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3380⟩,⟨⟨Z269,(R (R Z4845 u12 12) u76 76),Z269,Z269⟩,⟨Z1376,Z5688,Z1376,Z1376⟩,⟨Z2417,(R Z7243 u104 104),Z2417,Z2417⟩,Z3613⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z5016 u78 78),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1706,(R Z6740 u68 68),Z1706,Z1706⟩,⟨(R u116 Z2640 116),Z7578,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3837⟩,⟨⟨(R u65 Z840 65),(R Z5212 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1905,(R Z6852 u68 68),Z1905,Z1905⟩,(R u57 Z2941 57),(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1149 7),Z5486,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2224 107),Z7074,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3441⟩,⟨⟨(R u71 Z322 71),(R (R Z4881 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1398,Z5733,Z1398,Z1398⟩,⟨Z2443,Z7322,Z2443,Z2443⟩,Z3672⟩,⟨⟨Z615,(R (R Z5072 u84 84) u86 86),Z615,Z615⟩,⟨Z1750,(R Z6769 u68 68),Z1750,Z1750⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7614,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3931⟩,⟨⟨Z887,(R Z5276 u86 86),Z887,Z887⟩,⟨Z1957,Z6886,Z1957,Z1957⟩,(R u57 Z3029 57),(R Z4272 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5535 u93 93),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2253,Z7107,Z2253,Z2253⟩,Z3512⟩,⟨⟨(R u7 Z339 7),(R (R Z4911 u78 78) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1586 96),Z5821,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7469 u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3729⟩,⟨⟨(R u7 Z707 7),(R Z5127 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R Z6796 u68 68),Z1788,Z1788⟩,⟨Z2761,(R Z7743 u104 104),Z2761,Z2761⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨Z943,(R (R Z5333 u90 90) u93 93),Z943,Z943⟩,⟨(R u7 Z1997 7),Z6918,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3211,Z4488⟩⟩,⟨⟨⟨Z160,(R (R Z4806 u12 12) u76 76),Z160,Z160⟩,⟨Z1341,Z5659,Z1341,Z1341⟩,⟨Z2295,(R Z7147 u104 104),Z2295,Z2295⟩,Z3563⟩,⟨⟨(R u65 Z415 65),(R Z4956 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z6713 u68 68),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7516,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3784⟩,⟨⟨(R u71 Z746 71),(R Z5156 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1833,(R Z6831 u68 68),Z1833,Z1833⟩,⟨(R u120 Z2853 120),Z7827,(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R Z4064 u78 78)⟩,⟨⟨Z987,(R Z5377 u90 90),Z987,Z987⟩,⟨(R u57 Z2089 57),Z6946,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3318,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4744 u12 12) u76 76) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5447,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7054,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3386⟩,⟨⟨(R Z295 u78 78),(R (R Z4854 u12 12) u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1384,Z5693,Z1384,Z1384⟩,⟨(R Z2427 u43 43),(R Z7267 u104 104),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3641⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5036 u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1724,(R Z6744 u68 68),Z1724,Z1724⟩,⟨(R u116 Z2645 116),Z7589,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3859⟩,⟨⟨(R u65 Z849 65),(R (R Z5234 u86 86) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1921,(R Z6860 u68 68),Z1921,Z1921⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4164 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1165 71),Z5492,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2230 107),Z7083,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3456⟩,⟨⟨(R u71 Z327 71),(R (R Z4885 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5768,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2454,(R Z7378 u104 104),Z2454,Z2454⟩,Z3689⟩,⟨⟨(R Z647 u78 78),(R (R Z5084 u84 84) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1757,(R Z6780 u68 68),Z1757,Z1757⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7643,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5294 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6890,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z3048 121),Z4340⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1239 57),(R Z5550 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2264 u12 12) u43 43),Z7114,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3521⟩,⟨⟨(R u7 Z343 7),(R (R Z4922 u78 78) u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1598,Z5838,Z1598,Z1598⟩,⟨(R u57 Z2512 57),Z7493,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3739⟩,⟨⟨(R u7 Z716 7),(R Z5132 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 Z1799 107),(R (R Z6801 u68 68) u104 104),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7753,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R Z967 u84 84),(R Z5355 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),Z6922,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3255,Z4540⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4816 u12 12) u76 76) u93 93),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1352,Z5665,Z1352,Z1352⟩,⟨(R (R Z2319 u46 46) u61 61),Z7155,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3569⟩,⟨⟨(R u65 Z424 65),(R (R Z4972 u78 78) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1672 1),(R Z6719 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2589 116),(R Z7526 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3801⟩,⟨⟨Z758,(R Z5172 u84 84),Z758,Z758⟩,⟨(R u116 Z1852 116),(R Z6835 u68 68),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u120 Z2858 120),(R Z4092 u78 78)⟩,⟨⟨Z1023,(R Z5395 u90 90),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6955,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3327,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4749 u12 12) u76 76) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1135 7),Z5452,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7059,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3415⟩,⟨⟨(R u7 Z314 7),(R (R Z4861 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1388,Z5698,Z1388,Z1388⟩,⟨Z2431,Z7295,Z2431,Z2431⟩,Z3647⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z5041 u78 78),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1734,(R Z6751 u68 68),Z1734,Z1734⟩,⟨(R u116 Z2649 116),Z7593,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3866⟩,⟨⟨(R u65 Z856 65),(R Z5251 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,(R Z6866 u68 68),Z1925,Z1925⟩,(R u121 Z2961 121),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4772 u12 12) u76 76) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1172 71),(R Z5521 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2235 107),Z7088,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3488⟩,⟨⟨(R u71 Z331 71),(R (R Z4893 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5773,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u64 Z2471 64),Z7413,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3694⟩,⟨⟨Z653,(R Z5090 u84 84),Z653,Z653⟩,⟨Z1761,(R Z6786 u68 68),Z1761,Z1761⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7707 u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R (R (R Z3988 u12 12) u76 76) u90 90)⟩,⟨⟨Z917,(R Z5315 u90 90),Z917,Z917⟩,⟨(R u7 Z1984 7),Z6894,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 (R u107 Z3058 107) 121),Z4356⟩⟩,⟨⟨⟨Z88,(R (R (R Z4795 u12 12) u76 76) u90 90),Z88,Z88⟩,⟨(R u121 Z1276 121),(R Z5567 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2271 107),Z7124,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3528⟩,⟨⟨(R u71 Z368 71),(R (R Z4936 u78 78) u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5843,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u121 Z2541 121),Z7497,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3757⟩,⟨⟨(R u7 Z723 7),(R Z5138 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,(R Z6807 u68 68),Z1819,Z1819⟩,⟨Z2836,Z7769,Z2836,Z2836⟩,(R (R Z4036 u12 12) u76 76)⟩,⟨⟨Z972,(R Z5361 u90 90),Z972,Z972⟩,⟨Z2035,(R Z6927 u104 104),Z2035,Z2035⟩,(R (R Z3259 u125 125) u128 128),Z4562⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1361,Z5670,Z1361,Z1361⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7164 u104 104),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3589⟩,⟨⟨(R u65 Z431 65),(R Z4992 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1692 65),(R Z6731 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z7548,Z2613,Z2613⟩,Z3818⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5179 u84 84),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1893,(R Z6842 u68 68),Z1893,Z1893⟩,Z2864,(R Z4114 u78 78)⟩,⟨⟨Z1047,(R Z5401 u90 90),Z1047,Z1047⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6973,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3352,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1143 7),Z5468,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2220 107),Z7068,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3425⟩,⟨⟨(R u71 Z318 71),(R (R Z4866 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1392,Z5707,Z1392,Z1392⟩,⟨Z2435,Z7300,Z2435,Z2435⟩,Z3661⟩,⟨⟨(R u107 Z538 107),(R (R Z5063 u84 84) u86 86),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1743,(R Z6757 u68 68),Z1743,Z1743⟩,⟨Z2657,Z7606,Z2657,Z2657⟩,Z3881⟩,⟨⟨Z875,(R Z5270 u86 86),Z875,Z875⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6878 u68 68),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3018,(R Z4228 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4778 u12 12) u76 76) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1194,(R Z5526 u93 93),Z1194,Z1194⟩,⟨(R u107 Z2239 107),Z7097,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3501⟩,⟨⟨(R u7 Z335 7),(R (R Z4903 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1577 u32 32),Z5788,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2487,(R Z7439 u104 104),Z2487,Z2487⟩,Z3713⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5097 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1765,(R Z6792 u68 68),Z1765,Z1765⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7723 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨Z935,(R Z5320 u90 90),Z935,Z935⟩,⟨(R u7 Z1992 7),Z6898,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u64 Z3077 64),Z4473⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4801 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5653,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2279,Z7133,Z2279,Z2279⟩,Z3546⟩,⟨⟨(R u1 Z392 1),(R (R Z4947 u78 78) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5852,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u121 Z2550 121),Z7509,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3778⟩,⟨⟨(R u71 Z739 71),(R Z5149 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1825,(R (R Z6813 u68 68) u104 104),Z1825,Z1825⟩,⟨(R Z2849 u56 56),Z7799,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R (R Z4047 u12 12) u76 76)⟩,⟨⟨Z978,(R Z5368 u90 90),Z978,Z978⟩,⟨(R Z2053 u56 56),Z6937,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u64 (R u62 Z3265 62) 64),Z4586⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4841 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1370,Z5682,Z1370,Z1370⟩,⟨(R Z2347 u125 125),Z7212,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3606⟩,⟨⟨Z457,(R Z5000 u78 78),Z457,Z457⟩,⟨(R u65 Z1700 65),(R Z6735 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u52 52),Z7565,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3824⟩,⟨⟨Z811,(R (R Z5196 u86 86) u90 90),Z811,Z811⟩,⟨Z1898,(R Z6847 u68 68),Z1898,Z1898⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R (R Z1073 u86 86) u93 93),(R Z5417 u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2151,Z6993,Z2151,Z2151⟩,Z3359,(R (R (R (R Z4733 u12 12) u76 76) u78 78) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25350 ok25350)
