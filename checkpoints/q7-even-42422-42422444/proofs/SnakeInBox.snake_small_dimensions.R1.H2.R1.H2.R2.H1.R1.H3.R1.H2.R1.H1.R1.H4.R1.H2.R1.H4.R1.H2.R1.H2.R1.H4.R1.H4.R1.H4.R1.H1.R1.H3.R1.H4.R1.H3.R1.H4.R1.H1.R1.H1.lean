import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s37871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 14966595743) (lf 1117012562409111592) (lf 14966595743) (lf 14966595743)) (node (lf 106115691372703) (lf 1103500665894404116) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 6125057705276382412822) (lf 1826911) (lf 1826911))) (node (node (lf 614411) (lf 963856091224653852) (lf 614411) (lf 614411)) (node (lf 88859811120685952352403462) (lf 112157300195380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 1103496269055787046) (lf 1630279) (lf 1630279)) (node (lf 15906480301) (lf 8560081971703559094304) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 14630469643) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488437388) (lf 119859250413626) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301325) (lf 6493920521460625080328) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023615) (lf 8560289140584953397286) (lf 2023615) (lf 2023615))) (node (node (lf 972878685320413320) (lf 8412670146501176623132) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 135801968320663) (lf 136353804124246) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 7969687071156861091852) (lf 65426780905495) (lf 65426780905495)) (lf 3326247))) (node (node (node (lf 1204359) (lf 3162463) (lf 1204359) (lf 1204359)) (node (lf 106113677910173) (lf 1116987273641361452) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691389089) (lf 1103503964563554326) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789635) (lf 7969786155846221561878) (lf 15369789635) (lf 15369789635))) (node (node (lf 918820095555379332) (lf 837764092583575563) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 31339370061861) (lf 835636) (lf 31339370061861) (lf 31339370061861)) (node (lf 15638143175) (lf 1103492971191943216) (lf 15638143175) (lf 15638143175)) (node (lf 1666396739890462770) (lf 6789167521225479897124) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10182981059645083369476) (lf 837755296490520604) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953460909) (lf 954868681233039424) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 7305649318299359805448) (lf 1712209) (lf 1712209)) (node (lf 3211529) (lf 8560181059691454447664) (lf 3211529) (lf 3211529))) (node (node (lf 981871590655615122) (lf 1116978477548781596) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279119913) (lf 1103458883646619656) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798002144061571222) (lf 6789149493632830849036) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3309873))) (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (node (lf 11476983971) (lf 116559775957036) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 1103472079396962336) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 6272613645666841002010) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1187975) (lf 136348502523956) (lf 1187975) (lf 1187975)) (node (lf 102815948431523) (lf 8412580088802280210486) (lf 102815948431523) (lf 102815948431523)) (node (lf 1044953874094915720) (lf 1103500668712976446) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 8121147495) (lf 7305766427282834440228) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282224791) (lf 8412490002516081475612) (lf 12282224791) (lf 12282224791)) (node (lf 31339638464533) (lf 1116998268758081600) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698586323) (lf 8560181037701221892104) (lf 14698586323) (lf 14698586323)) (node (lf 3326223) (lf 8560226100085774745656) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 136347495333928) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399648923) (lf 1103503963624030216) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711885013) (lf 7969930265536739541004) (lf 16711885013) (lf 16711885013)) (lf 3522875))) (node (node (node (lf 1122439) (lf 3375481) (lf 1122439) (lf 1122439)) (node (lf 125905692565637) (lf 963870381587218484) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940565911115702276) (lf 1103483074781839396) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 66527500754985) (lf 8191120065332397817882) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10805715085) (lf 12885426183) (lf 10805715085) (lf 10805715085)) (node (lf 103915728511147) (lf 12214648886) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921869) (lf 1103503968455868496) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500640313) (lf 7231952430489609371686) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14564139159) (lf 819740900933943324) (lf 14564139159) (lf 14564139159)) (node (lf 93696104730989123407855638) (lf 9150566961834990714964) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 7969660049559096819724) (lf 117112149942421) (lf 117112149942421)) (lf 3391773)) (node (node (lf 8117414155484147122316) (lf 954875276826345512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 1103500665357533196) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 6125057704176870785044) (lf 122610245066955) (lf 122610245066955)) (lf 3293511)))) (node (node (node (node (lf 548869) (lf 3539285) (lf 548869) (lf 548869)) (node (lf 12819095703) (lf 16643981352) (lf 12819095703) (lf 12819095703)) (node (lf 12819325111) (lf 1103469879702585366) (lf 12819325111) (lf 12819325111)) (node (lf 1576312102153994270) (lf 7305649325995941199894) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 81000833945388945089052676) (lf 85769020735499) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12215181446) (lf 1026937269984591924) (lf 12215181446) (lf 12215181446)) (node (lf 12027736546106338197510) (lf 1103478677137915946) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908945) (lf 7969903254934091546656) (lf 1908945) (lf 1908945))) (node (node (lf 12013723795) (lf 15301640203) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 12483117114) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132676) (lf 6493929528659879837704) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 991297) (lf 8560118005998136262698) (lf 991297) (lf 991297))) (node (node (lf 85232590831888008332066826) (lf 963856089278496796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 1117010363385987158) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881943) (lf 7231844329804901122060) (lf 122610110881943) (lf 122610110881943)) (lf 3195179))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 106113677893777) (lf 9150404810258172526636) (lf 106113677893777) (lf 106113677893777)) (node (lf 869299194305118384) (lf 1103473178505953306) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731139264581) (lf 7453376400973216923670) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 139275) (lf 100059182432267) (lf 139275) (lf 139275)) (node (lf 57728185999397) (lf 1117018059967332404) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638077637) (lf 1103509463866605616) (lf 15638077637) (lf 15638077637)) (node (lf 2007219) (lf 6789194542823244169252) (lf 2007219) (lf 2007219))) (node (node (lf 14295474325) (lf 1026906483658653724) (lf 14295474325) (lf 14295474325)) (node (lf 1466419) (lf 963875880487796800) (lf 1466419) (lf 1466419)) (node (lf 184723389906960) (lf 6494001586253917896712) (lf 184723389906960) (lf 184723389906960)) (node (lf 3326217) (lf 8560262124484747264048) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 954857684640038952) (lf 1286173) (lf 1286173)) (node (lf 136902151184567) (lf 1103469878763061256) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 8560054939110678544396) (lf 1777753) (lf 1777753)) (lf 3424565))) (node (node (node (lf 11074084997) (lf 3441003) (lf 11074084997) (lf 11074084997)) (node (lf 15235113123) (lf 8412679162496524402732) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 1103483074513403936) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041038983332) (lf 7453205266386399789082) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1187857) (lf 981884780365135883) (lf 1187857) (lf 1187857)) (node (lf 102266125508770) (lf 112162400469046) (lf 102266125508770) (lf 102266125508770)) (node (lf 58829979623499) (lf 1103492972534120516) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798647) (lf 7969903257133114802212) (lf 7986798647) (lf 7986798647))) (node (node (lf 118208171532435) (lf 10469408796) (lf 118208171532435) (lf 118208171532435)) (node (lf 1387137825643986964) (lf 9150548943038434689100) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134467) (lf 5682263784414951669772) (lf 14430134467) (lf 14430134467)) (node (lf 3162391) (lf 7969903271426765963326) (lf 3162391) (lf 3162391))) (node (node (lf 121506572230797) (lf 1026920777309929512) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015911211163) (lf 1103466580496564236) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 6789095454835348815892) (lf 1794139) (lf 1794139)) (lf 3309887))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 125355399856260) (lf 1116992771199516724) (lf 125355399856260) (lf 125355399856260)) (node (lf 117111747289283) (lf 1103492970386636836) (lf 117111747289283) (lf 117111747289283)) (node (lf 16712016101) (lf 8560117997202043240474) (lf 16712016101) (lf 16712016101))) (node (node (lf 11879456905) (lf 105562176831552) (lf 11879456905) (lf 11879456905)) (node (lf 103915460059277) (lf 9150611981338590085174) (lf 103915460059277) (lf 103915460059277)) (node (lf 1495237412451287052) (lf 1103509466953613406) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1121531563521933496) (lf 7969822193439333613606) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416360585) (lf 9150422815860589019164) (lf 12416360585) (lf 12416360585)) (node (lf 101717107957927) (lf 136353669906516) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 7305586270103599759372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178785)) (node (node (lf 2214846487) (lf 963886874261880872) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244527) (lf 1103466581033435156) (lf 35738356244527) (lf 35738356244527)) (node (lf 999920078253867210) (lf 6494001592850987663380) (lf 999920078253867210) (lf 999920078253867210)) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3227993) (lf 286739) (lf 286739)) (node (lf 1318945) (lf 864785690750517292) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 1103478675795738646) (lf 1581121) (lf 1581121)) (node (lf 14967070879) (lf 6789149499130388987926) (lf 14967070879) (lf 14967070879))) (node (node (lf 112709673787525) (lf 102258474024971) (lf 112709673787525) (lf 112709673787525)) (node (lf 22542605918217) (lf 14362001460) (lf 22542605918217) (lf 22542605918217)) (node (lf 117661100425350) (lf 1103492970789290026) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638077617) (lf 6494001601647080685604) (lf 15638077617) (lf 15638077617))) (node (node (lf 7748434236364146507923) (lf 868363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 112163071557696) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707854107422429315212) (lf 6272586614173472079880) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3252619) (lf 7969903260431649685546) (lf 3252619) (lf 3252619))) (node (node (lf 120407194837147) (lf 10469818396) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953558581) (lf 15301656676) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609976631447) (lf 7969714092754625363980) (lf 122609976631447) (lf 122609976631447)) (lf 3375405))) (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 7822284272944942678060) (lf 2617548835) (lf 2617548835)) (node (lf 869298094524989600) (lf 1103486372645683226) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1603338648727339044) (lf 7674755344256643710998) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 647185) (lf 112155286732811) (lf 647185) (lf 647185)) (node (lf 57727649128457) (lf 7822257256844736544822) (lf 57727649128457) (lf 57727649128457)) (node (lf 15637979273) (lf 1103492971728814136) (lf 15637979273) (lf 15637979273)) (node (lf 1859795) (lf 7674638258362913259556) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856606773254) (lf 774704901304713244) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959873587) (lf 12885737536) (lf 3959873587) (lf 3959873587)) (node (lf 1712273) (lf 8560036922513145774088) (lf 1712273) (lf 1712273)) (node (lf 3260685) (lf 7453376419664914595896) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 1116987273641295912) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 1103478674856214536) (lf 1531963) (lf 1531963)) (node (lf 189124053770326) (lf 7453313345080875483148) (lf 189124053770326) (lf 189124053770326)) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 29140078370853) (lf 125355869110316) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235375299) (lf 1103492970118201376) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 6493992588950267789338) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5435957261) (lf 981886979388424203) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131661) (lf 954863183406465078) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410282221763) (lf 1103509465208782916) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712130743) (lf 7453250308979743342630) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659209) (lf 1116978477548339228) (lf 10134659209) (lf 10134659209)) (node (lf 34638441930775) (lf 136353133035596) (lf 34638441930775) (lf 34638441930775)) (node (lf 8043744303020015894674) (lf 6272559594774731063308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293463) (lf 7969930297422576746566) (lf 3293463) (lf 3293463))) (node (node (lf 103914654638221) (lf 1026922976333217832) (lf 103914654638221) (lf 103914654638221)) (node (lf 855787295844155546) (lf 1103475376589717516) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1558297154224275482) (lf 7969687075554907602964) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195205))) (node (node (node (lf 1188972292462395396) (lf 3219847) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 30239724216359) (lf 954868679756480564) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369609413) (lf 1103509463061299236) (lf 15369609413) (lf 15369609413)) (node (lf 199018785882154) (lf 6125057710773940551712) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 14027202705) (lf 963886877550231636) (lf 14027202705) (lf 14027202705)) (node (lf 130304007577741) (lf 9150449853951027707962) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 6051162634893771505672) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007277) (lf 7674737338654227218470) (lf 2007277) (lf 2007277))) (node (node (lf 14563942537) (lf 105563585773596) (lf 14563942537) (lf 14563942537)) (node (lf 101717107859607) (lf 116555346919508) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 6051225687487578062860) (lf 1761367) (lf 1761367)) (lf 3326241)) (node (node (lf 4228112411) (lf 116555346772008) (lf 4228112411) (lf 4228112411)) (node (lf 11732417495893935570990) (lf 1103475377126588436) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 999919527894007962) (lf 7453367392674450538516) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 10625612834976808796176) (lf 11543150636) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362592289) (lf 1103490770423824406) (lf 4362592289) (lf 4362592289)) (node (lf 6913040483) (lf 7453250300183650320406) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293049477) (lf 9060532264) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727649128487) (lf 1117010363385823284) (lf 57727649128487) (lf 57727649128487)) (node (lf 13356277897) (lf 1103483075587145776) (lf 13356277897) (lf 13356277897)) (node (lf 974899) (lf 7453232293481722200100) (lf 974899) (lf 974899))) (node (node (lf 46732801187861) (lf 136348502524006) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 9150503900445091135552) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6376005711) (lf 8560009900915381501960) (lf 6376005711) (lf 6376005711)) (node (lf 3326211) (lf 7969822198936891752496) (lf 3326211) (lf 3326211))) (node (node (lf 120407194820755) (lf 1026906484061798428) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524816023607) (lf 16643981414) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804653068439) (lf 7969732107153134878732) (lf 135804653068439) (lf 135804653068439)) (lf 3522861))) (node (node (node (lf 1409392645) (lf 3539301) (lf 1409392645) (lf 1409392645)) (node (lf 11208532131) (lf 864785693569187884) (lf 11208532131) (lf 11208532131)) (node (lf 5570601027) (lf 1103496268250480666) (lf 5570601027) (lf 5570601027)) (node (lf 128108474425541) (lf 8560226081394077073430) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 385055) (lf 119852807651339) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 7527136373262611120182) (lf 1400875) (lf 1400875)) (node (lf 15638143113) (lf 1103509464403476536) (lf 15638143113) (lf 15638143113)) (node (lf 2040053) (lf 7305739405685070168100) (lf 2040053) (lf 2040053))) (node (node (lf 84023517546408279781031942) (lf 7822194192156302082076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 1026926275271098432) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 7969786148149640167432) (lf 6107619411) (lf 6107619411)) (node (lf 3211535) (lf 7674755362948341383224) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305586188) (lf 117653515960360) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414164371814629402) (lf 1103490769484300296) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14564384981) (lf 7305766414088694906892) (lf 14564384981) (lf 14564384981)) (lf 3359035))) (node (node (node (lf 73735) (lf 3424627) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 1026915279886385196) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940565911115702338) (lf 1103509462792863776) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 13208400238163494748198) (lf 7305658335394219212826) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 3288604689) (lf 954868683179196480) (lf 3288604689) (lf 3288604689)) (node (lf 1351106279510458404) (lf 8412679167994082541622) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119860459299010) (lf 1103509465343000646) (lf 119860459299010) (lf 119860459299010)) (node (lf 2039929) (lf 7674638259462424887334) (lf 2039929) (lf 2039929))) (node (node (lf 12416458903) (lf 7822239228152575868956) (lf 12416458903) (lf 12416458903)) (node (lf 34638307581975) (lf 117661971955796) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522516036) (lf 7231790286609372577804) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244315) (lf 8560262138778398425162) (lf 3244315) (lf 3244315))) (node (node (lf 6936696433977169445004) (lf 963875879145439272) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107373) (lf 1103489670241091596) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350219) (lf 7231844334202947633172) (lf 122610379350219) (lf 122610379350219)) (lf 3162439))) (node (node (node (lf 1187977) (lf 819740897712504843) (lf 1187977) (lf 1187977)) (node (lf 88858040197222780681601030) (lf 105559961894964) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369543813) (lf 1103486373450989606) (lf 15369543813) (lf 15369543813)) (node (lf 1941709) (lf 6494001599448057430048) (lf 1941709) (lf 1941709))) (node (node (lf 1812111379) (lf 14362402902) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 8412670162993851039802) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 5682263782215928414216) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941693) (lf 8560199068592405823526) (lf 1941693) (lf 1941693))) (node (node (lf 972865490509791368) (lf 7896125283639350624284) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015642841239) (lf 9150566962934502342742) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106488855) (lf 7231817308207136849932) (lf 48934106488855) (lf 48934106488855)) (lf 3211559)) (node (node (lf 6375858207) (lf 117654589980712) (lf 6375858207) (lf 6375858207)) (node (lf 11732412989545260630046) (lf 1103489670777962516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832804045) (lf 7969930269934786052116) (lf 14832804045) (lf 14832804045)) (lf 3244369))))) (node (node (node (node (node (lf 90117) (lf 3424597) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 15301640232) (lf 10671579287) (lf 10671579287)) (node (lf 12953575607) (lf 1103503964429336596) (lf 12953575607) (lf 12953575607)) (node (lf 1576312102422495310) (lf 6272631657866327261206) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 1155085) (lf 10470088732) (lf 1155085) (lf 1155085)) (node (lf 100066766635142) (lf 1117004865827602484) (lf 100066766635142) (lf 100066766635142)) (node (lf 56630687883331) (lf 1103500667102363686) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941737) (lf 7305739403486046912544) (lf 1941737) (lf 1941737))) (node (node (lf 12013707411) (lf 1026940568519524363) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 9150566947541339553850) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323533) (lf 8559955857719852957704) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577716415) (lf 8560081977201117233194) (lf 16577716415) (lf 16577716415))) (node (node (lf 1269787) (lf 954848889755303964) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 1026938369630568534) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 6051252709085342334988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3408169))) (node (node (node (lf 1335431) (lf 3211615) (lf 1335431) (lf 1335431)) (node (lf 12953329823) (lf 7896026213243641315372) (lf 12953329823) (lf 12953329823)) (node (lf 106115691323553) (lf 1103509462121775126) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 8560117995003019984918) (lf 15369789603) (lf 15369789603))) (node (node (lf 918828891648401540) (lf 11543830572) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26940786647049) (lf 868404) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564253833) (lf 1103496269726875696) (lf 14564253833) (lf 14564253833)) (node (lf 2023669) (lf 7010528450110397169700) (lf 2023669) (lf 2023669))) (node (node (lf 10537312403) (lf 918820090991149084) (lf 10537312403) (lf 10537312403)) (node (lf 11879686289) (lf 9150539929242110165056) (lf 11879686289) (lf 11879686289)) (node (lf 1513254010252525584) (lf 7453223270889304653832) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3227913) (lf 7969903263730184568880) (lf 3227913) (lf 3227913))) (node (node (lf 981886983952629915) (lf 837764092583575592) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524816023593) (lf 1103463281693196296) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076770979996205891734) (lf 8560036924712169029644) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326257))) (node (node (node (lf 4630814725) (lf 3539303) (lf 4630814725) (lf 4630814725)) (node (lf 12013854883) (lf 954857686116761644) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 1103473178908606496) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 6789122479731647971354) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1302673) (lf 837769590141796363) (lf 1302673) (lf 1302673)) (node (lf 102266125508770) (lf 864791190858891318) (lf 102266125508770) (lf 102266125508770)) (node (lf 1044953874766020744) (lf 1103503967247908926) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 8121147479) (lf 7674737337554715590692) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429708439) (lf 774704904928591900) (lf 14429708439) (lf 14429708439)) (node (lf 1387139475112869924) (lf 116561923440716) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916739) (lf 7969903241739952013320) (lf 14295916739) (lf 14295916739)) (node (lf 3178773) (lf 8560262128882793775160) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186389) (lf 837769590141796392) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399583387) (lf 1103509461182251016) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777877) (lf 8560262104693537964044) (lf 1777877) (lf 1777877)) (lf 3162431))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 94569074278532) (lf 12214255668) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758931139) (lf 1103486373316771876) (lf 13758931139) (lf 13758931139)) (node (lf 66527500738601) (lf 8560054946807259938842) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879456909) (lf 12886007872) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292621) (lf 12214681654) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 1103509466014089296) (lf 42336231399437) (lf 42336231399437)) (node (lf 13872496543862660726840) (lf 7305739406784581795878) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10805747849) (lf 819740901202378780) (lf 10805747849) (lf 10805747849)) (node (lf 93696104703966975552176150) (lf 125358553464916) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311307415701) (lf 8191020978444014092300) (lf 119311307415701) (lf 119311307415701)) (lf 3440925)) (node (node (lf 8117414157133615890572) (lf 13690830888) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 864795044787617948) (lf 1103503963892465676) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 122610245066907) (lf 6493992585651732906004) (lf 122610245066907) (lf 122610245066907)) (lf 3342663)))) (node (node (node (node (lf 155659) (lf 3490135) (lf 155659) (lf 155659)) (node (lf 14966579351) (lf 125351171489832) (lf 14966579351) (lf 14966579351)) (node (lf 12819325087) (lf 1103472078725873686) (lf 12819325087) (lf 12819325087)) (node (lf 12913148743045081579550) (lf 7674584207470803320854) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 81000834017446539126980612) (lf 94560953106443) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100066766635142) (lf 116555078336564) (lf 100066766635142) (lf 100066766635142)) (node (lf 12027736550504384708614) (lf 1103483075184492586) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908913) (lf 7969930276531855818784) (lf 1908913) (lf 1908913))) (node (node (lf 14161207443) (lf 1106022) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 136351925076026) (lf 4228243499) (lf 4228243499)) (node (lf 8117504253868195217548) (lf 8559964864919107715080) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3162371) (lf 7305766430581369323562) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 9150548916650155622428) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651826838) (lf 125358956118106) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 7305631306099873546252) (lf 135804250415303) (lf 135804250415303)) (lf 3244331))) (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (node (lf 12953329809) (lf 102266124582956) (lf 12953329809) (lf 12953329809)) (node (lf 869299194305118368) (lf 1103475377529241626) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731139264549) (lf 7674737329858134196246) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 139271) (lf 102258474123275) (lf 139271) (lf 139271)) (node (lf 57727112224777) (lf 7114375220) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027366537) (lf 1103486374658949176) (lf 14027366537) (lf 14027366537)) (node (lf 2023651) (lf 7010555471708161441828) (lf 2023651) (lf 2023651))) (node (node (lf 14295408773) (lf 85768752398364) (lf 14295408773) (lf 14295408773)) (node (lf 3691421747) (lf 9150548936441364922432) (lf 3691421747) (lf 3691421747)) (node (lf 1712333) (lf 6789149491433807593480) (lf 1712333) (lf 1712333)) (node (lf 3178765) (lf 8560145035292481929272) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236565) (lf 963864884028997672) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622839) (lf 1103472077786349576) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882133) (lf 8560081960708442816524) (lf 66526426882133) (lf 66526426882133)) (lf 3473717))) (node (node (node (lf 13221568645) (lf 3457387) (lf 13221568645) (lf 13221568645)) (node (lf 8338730055520019054755) (lf 9150548925446248644652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 1103486373048336416) (lf 14161600707) (lf 14161600707)) (node (lf 57731273482311) (lf 7674566195271317061658) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1140957193) (lf 12214919222) (lf 1140957193) (lf 1140957193)) (node (lf 12483649698) (lf 8412634131997808754742) (lf 12483649698) (lf 12483649698)) (node (lf 58829979639883) (lf 1103496271069052996) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986667575) (lf 7969930278730879074340) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 1026906483658752028) (lf 118209782145171) (lf 118209782145171)) (node (lf 1387139475112755220) (lf 125358016593996) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430134419) (lf 5903624713299868942348) (lf 14430134419) (lf 14430134419)) (node (lf 3211543) (lf 7969930293024530235454) (lf 3211543) (lf 3211543))) (node (node (lf 88521223348365) (lf 100062403674152) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 1103469879031496716) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 7231817312605183361044) (lf 52232909840411) (lf 52232909840411)) (lf 3350935))) (node (node (node (lf 9740061023700435124228) (lf 3506553) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1026915284114751620) (lf 12482723892) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311491) (lf 1103496268921569316) (lf 125907840311491) (lf 125907840311491)) (node (lf 2040041) (lf 7453340374375221149722) (lf 2040041) (lf 2040041))) (node (node (lf 14026940553) (lf 1116998269764829248) (lf 14026940553) (lf 14026940553)) (node (lf 130303739125901) (lf 1116992771199909942) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495239061920055308) (lf 5460866824533992112136) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1121531563521802424) (lf 8191183122324250886182) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563844233) (lf 7527136358968959959068) (lf 14563844233) (lf 14563844233)) (node (lf 101717107957911) (lf 1026937270118940756) (lf 101717107957911) (lf 101717107957911)) (node (lf 9002984002601856041108) (lf 7453160222693544607756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211553)) (node (node (lf 4228128799) (lf 14227767336) (lf 4228128799) (lf 4228128799)) (node (lf 35738356211759) (lf 1103469879568367636) (lf 35738356211759) (lf 35738356211759)) (node (lf 999920078253867162) (lf 6789149498030877360148) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375437)))) (node (node (node (node (lf 548883) (lf 3277145) (lf 548883) (lf 548883)) (node (lf 35736342749213) (lf 918828887084269612) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356228145) (lf 1103483073842315286) (lf 35738356228145) (lf 35738356228145)) (node (lf 14967038111) (lf 7674593214670058078230) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293082253) (lf 1105960) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112241189) (lf 1026938369496236084) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027382981) (lf 1103496269324222506) (lf 14027382981) (lf 14027382981)) (node (lf 129757943038128) (lf 6789149506826970382372) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 1220629) (lf 16644104312) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 8412634137495366893632) (lf 35737416622121) (lf 35737416622121)) (node (lf 8707854109071898083468) (lf 6051252706886319079432) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3260675) (lf 8560262121186212380714) (lf 3260675) (lf 3260675))) (node (node (lf 102814874558611) (lf 10469851164) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772813353) (lf 15301689444) (lf 31339772813353) (lf 31339772813353)) (node (lf 118211661586583) (lf 6125057699778824273932) (lf 118211661586583) (lf 118211661586583)) (lf 3391789))) (node (node (node (lf 1409359877) (lf 3424613) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 7896071249239915102252) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 1103489671180615706) (lf 1597507) (lf 1597507)) (node (lf 13134550210374361710628) (lf 7969903249436533407766) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 253963) (lf 116553870114827) (lf 253963) (lf 253963)) (node (lf 57728185999369) (lf 8043618185729653817398) (lf 57728185999369) (lf 57728185999369)) (node (lf 15638143185) (lf 1103496270263746616) (lf 15638143185) (lf 15638143185)) (node (lf 1859763) (lf 7969786163542802956324) (lf 1859763) (lf 1859763))) (node (node (lf 10256777031044682629126) (lf 6715389547731715719196) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3691405347) (lf 12885770304) (lf 3691405347) (lf 3691405347)) (node (lf 1728595) (lf 6789194527430081380360) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 7674737348549831868472) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305635348) (lf 105557411659816) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576115755) (lf 1103483072902791176) (lf 34638576115755) (lf 34638576115755)) (node (lf 189124053770324) (lf 7674674273965792755724) (lf 189124053770324) (lf 189124053770324)) (lf 3408183))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 55528357437477) (lf 11543560236) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 1103496268653133856) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400238713586335814) (lf 7969732114849716273178) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 2214731785) (lf 12483354682) (lf 2214731785) (lf 2214731785)) (node (lf 24741897609229) (lf 954863183674900534) (lf 24741897609229) (lf 24741897609229)) (node (lf 119860459299010) (lf 1103496271203270726) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023639) (lf 6789194543922755797030) (lf 2023639) (lf 2023639))) (node (node (lf 12416376981) (lf 6863008536317934354460) (lf 12416376981) (lf 12416376981)) (node (lf 31339772698647) (lf 1026932872072429644) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 6493920523659648335884) (lf 1744981) (lf 1744981)) (node (lf 3326231) (lf 8560226107782356140102) (lf 3326231) (lf 3326231))) (node (node (lf 121506840682637) (lf 1116994970222805032) (lf 121506840682637) (lf 121506840682637)) (node (lf 846779546229620890) (lf 1103478675124649996) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1558297154224209946) (lf 6051252713483388846100) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227973))) (node (node (node (lf 1188972292932182022) (lf 3416479) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 56628003282983) (lf 963875879145439284) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758931077) (lf 1103475378334548006) (lf 13758931077) (lf 13758931077)) (node (lf 1630361895557480490) (lf 6493992592248802672672) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7674638256168252833928) (lf 14228185172) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103915460010125) (lf 112162668904506) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 6124949611188743929864) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007261) (lf 7969885243834116915238) (lf 2007261) (lf 2007261))) (node (node (lf 14564139169) (lf 8412580074508629049372) (lf 14564139169) (lf 14564139169)) (node (lf 135802102669479) (lf 1117009263874326612) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587159) (lf 6125012663782550487052) (lf 48934106587159) (lf 48934106587159)) (lf 3178789)) (node (node (lf 6375596059) (lf 1117009263874179112) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893935570974) (lf 1103478675661520916) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 14832853205) (lf 7674728321559367811092) (lf 14832853205) (lf 14832853205)) (lf 3539277)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 1297071879269629968) (lf 1026915279751774252) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 35737953509409) (lf 1103492969447112726) (lf 35737953509409) (lf 35737953509409)) (node (lf 7181475939) (lf 7969759134248457289750) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552835717) (lf 7113867275) (lf 112711552835717) (lf 112711552835717)) (node (lf 31338833174537) (lf 14630469684) (lf 31338833174537) (lf 31338833174537)) (node (lf 14564335815) (lf 1103486374122078256) (lf 14564335815) (lf 14564335815)) (node (lf 811091) (lf 7969741127546529169444) (lf 811091) (lf 811091))) (node (node (lf 46732801122309) (lf 774704900767809564) (lf 46732801122309) (lf 46732801122309)) (node (lf 11215908654132681342992) (lf 116561118134336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5302214727) (lf 6125057697579801018376) (lf 5302214727) (lf 5302214727)) (node (lf 3547567) (lf 8560118009296671146032) (lf 3547567) (lf 3547567))) (node (node (lf 120409073901723) (lf 9150611967044938924060) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279136297) (lf 16643981418) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116066455) (lf 8560027917512914272268) (lf 135804116066455) (lf 135804116066455)) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3359079) (lf 2483134469) (lf 2483134469)) (node (lf 11476967587) (lf 9150449846254446313516) (lf 11476967587) (lf 11476967587)) (node (lf 6644342851) (lf 1103500666297057306) (lf 6644342851) (lf 6644342851)) (node (lf 128108474425509) (lf 8560262110191096102934) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 647199) (lf 1105972) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 7822284278442500816950) (lf 58827831877675) (lf 58827831877675)) (node (lf 1044953874766020804) (lf 1103489673596534846) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 2007269) (lf 7453313358275015016484) (lf 2007269) (lf 2007269))) (node (node (lf 10671546515) (lf 7895981168451274506268) (lf 10671546515) (lf 10671546515)) (node (lf 12550824099) (lf 9150611986836148224064) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 8560081958509419560968) (lf 6107586627) (lf 6107586627)) (node (lf 3244303) (lf 7969903268128231079992) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397525) (lf 426024) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414162721943142426) (lf 1103492968507588616) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16711885015) (lf 7969885229540465754124) (lf 16711885015) (lf 16711885015)) (lf 3391803))) (node (node (node (lf 188423) (lf 3506547) (lf 188423) (lf 188423)) (node (lf 88253503491431971867082756) (lf 9150611975841031946284) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953868503918561476612) (lf 1103473179177041956) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1908841) (lf 6494019610548032061466) (lf 1908841) (lf 1908841))) (node (node (lf 5436088337) (lf 954868679756480523) (lf 5436088337) (lf 5436088337)) (node (lf 1351104630041640972) (lf 9150548930943806783542) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14631395522) (lf 1103496271471706186) (lf 14631395522) (lf 14631395522)) (node (lf 8121032793) (lf 7969786164642314584102) (lf 8121032793) (lf 8121032793))) (node (node (lf 14563942551) (lf 7896026204447548293148) (lf 14563942551) (lf 14563942551)) (node (lf 65425170161703) (lf 8412679184486756958292) (lf 65425170161703) (lf 65425170161703)) (node (lf 1531272257522515988) (lf 7305577262904345001996) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277083) (lf 8560262142076933308496) (lf 3277083) (lf 3277083))) (node (node (lf 8117288054694580748428) (lf 12885426216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 1103490769752735756) (lf 12685107357) (lf 12685107357)) (node (lf 122610379350171) (lf 7305631310497920057364) (lf 122610379350171) (lf 122610379350171)) (lf 3211591))) (node (node (node (lf 106507) (lf 837755296490422283) (lf 106507) (lf 106507)) (node (lf 88859811084653856798556166) (lf 105560230330420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377247941) (lf 1103489671985922086) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941677) (lf 6789149504627947126816) (lf 1941677) (lf 1941677))) (node (node (lf 1812127763) (lf 14362001419) (lf 1812127763) (lf 1812127763)) (node (lf 8707655931444491223180) (lf 9150539925943575281722) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849485) (lf 5903624711100845686792) (lf 121509793849485) (lf 121509793849485)) (node (lf 1810621) (lf 7969930279830390702118) (lf 1810621) (lf 1810621))) (node (node (lf 972878685320429716) (lf 918820093004709916) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 100617327796375) (lf 125358687682646) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 7305604284502109274124) (lf 47834326425623) (lf 47834326425623)) (lf 3227943)) (node (node (lf 10805829787) (lf 1117010363385823272) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405495) (lf 1103490770289606676) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832803997) (lf 8560262109091584475156) (lf 14832803997) (lf 14832803997)) (lf 3260753))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 155653) (lf 155653)) (node (lf 12819095707) (lf 835624) (lf 12819095707) (lf 12819095707)) (node (lf 12953575583) (lf 1103509461987557396) (lf 12953575583) (lf 12953575583)) (node (lf 12913148743045081579550) (lf 6789140491931134230550) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 42334217805837) (lf 10469212171) (lf 42334217805837) (lf 42334217805837)) (node (lf 11208507526) (lf 963886874261880884) (lf 11208507526) (lf 11208507526)) (node (lf 56630687948871) (lf 1103503965637296166) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941713) (lf 8560118000500578123808) (lf 1941713) (lf 1941713))) (node (node (lf 14161191059) (lf 119853881704459) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (node (lf 121509793800333) (lf 6051207670890045292552) (lf 121509793800333) (lf 121509793800333)) (node (lf 1827007) (lf 7305739408983605051434) (lf 1827007) (lf 1827007))) (node (node (lf 50031738724379) (lf 954848890023739420) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 9150611998930776129622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 6125039685380314759180) (lf 119311441748167) (lf 119311441748167)) (lf 3457321))) (node (node (node (lf 1597575) (lf 3244383) (lf 1597575) (lf 1597575)) (node (lf 10805813393) (lf 100067101294636) (lf 10805813393) (lf 10805813393)) (node (lf 106115557171377) (lf 1103469879971020826) (lf 106115557171377) (lf 106115557171377)) (node (lf 125359560868002) (lf 7453367393773962166294) (lf 125359560868002) (lf 125359560868002))) (node (node (lf 918828892453732493) (lf 11543085067) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 57727649128485) (lf 16643981364) (lf 57727649128485) (lf 57727649128485)) (node (lf 15637995657) (lf 1103500667773452336) (lf 15637995657) (lf 15637995657)) (node (lf 2007267) (lf 7453250307880231714852) (lf 2007267) (lf 2007267))) (node (node (lf 14295408787) (lf 981870486713860124) (lf 14295408787) (lf 14295408787)) (node (lf 12953460881) (lf 117660629778496) (lf 12953460881) (lf 12953460881)) (node (lf 1513254010252525584) (lf 7969732104954111623176) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3260681) (lf 7969930285327948841008) (lf 3260681) (lf 3260681))) (node (node (lf 981886983818403986) (lf 864785690750451752) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11511056563710617616424) (lf 1103464381204840456) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9076798002144061472918) (lf 6789167508031340363788) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3375413))) (node (node (node (lf 9463472261) (lf 3359083) (lf 9463472261) (lf 9463472261)) (node (lf 15235080355) (lf 9150539918246993887276) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 1103475377931894816) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 7231844337501482516506) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1302663) (lf 864791193073483830) (lf 1302663) (lf 1302663)) (node (lf 11544125602) (lf 864791191127326774) (lf 11544125602) (lf 11544125602)) (node (lf 1044953874766004360) (lf 1103509464806129726) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 8121147447) (lf 7969885242734605287460) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 9150359765465805717532) (lf 14429905047) (lf 14429905047)) (node (lf 1387139475112869908) (lf 954875278302806092) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916691) (lf 8560262102494514708488) (lf 14295916691) (lf 14295916691)) (node (lf 3195157) (lf 8560289150480558047288) (lf 3195157) (lf 3195157))) (node (node (lf 121506572230805) (lf 963870381587218472) (lf 121506572230805) (lf 121506572230805)) (node (lf 105015911276715) (lf 1103463281961631756) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885013) (lf 6051225691885624573972) (lf 16711885013) (lf 16711885013)) (lf 3244351))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 125355869642914) (lf 1026920777309929524) (lf 125355869642914) (lf 125355869642914)) (node (lf 14295802051) (lf 1103489671851704356) (lf 14295802051) (lf 14295802051)) (node (lf 16712016101) (lf 7453277323980437848090) (lf 16712016101) (lf 16712016101))) (node (node (lf 14026940557) (lf 12885426187) (lf 14026940557) (lf 14026940557)) (node (lf 103915460059301) (lf 136351656640566) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 1103503968992739416) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835801273) (lf 7453313359374526644262) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416458901) (lf 9150404801462079504412) (lf 12416458901) (lf 12416458901)) (node (lf 93696104730989123407757334) (lf 14227914836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330671253) (lf 8559955859918876213260) (lf 121510330671253) (lf 121510330671253)) (lf 3490077)) (node (node (lf 1302559) (lf 112157031759912) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1103509461450686476) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 6789140490831622602772) (lf 122610245001371) (lf 122610245001371)) (lf 3162443)))) (node (node (node (node (lf 286731) (lf 3178841) (lf 286731) (lf 286731)) (node (lf 14966841503) (lf 1117018059967332392) (lf 14966841503) (lf 14966841503)) (node (lf 12819292319) (lf 1103473178237517846) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 7969732112650693017622) (lf 14967070935) (lf 14967070935))) (node (node (lf 81000834017453136398098442) (lf 3489988619) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26940786663461) (lf 116555346772020) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027736550504854511622) (lf 1103489672254357546) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1712305) (lf 8560262115688654241824) (lf 1712305) (lf 1712305))) (node (node (lf 12013756563) (lf 835595) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 9150611983537613340730) (lf 4228243495) (lf 4228243495)) (node (lf 8707800064226900869260) (lf 5903651732698609958920) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3187075) (lf 7453340383171314171946) (lf 3187075) (lf 3187075))) (node (node (lf 87421711769747) (lf 9150566931048665137180) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653868811560468630) (lf 14630568026) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 7453205258689818394636) (lf 119311441649815) (lf 119311441649815)) (lf 3260715))) (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 864779649745649808) (lf 9150422824656682041388) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 869299194305052832) (lf 1103478676064174106) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 57731139018789) (lf 7969885235038023893014) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 253969) (lf 105562176487476) (lf 253969) (lf 253969)) (node (lf 31339370061833) (lf 136347495743540) (lf 31339370061833) (lf 31339370061833)) (node (lf 15638143173) (lf 1103489673193881656) (lf 15638143173) (lf 15638143173)) (node (lf 2023635) (lf 7305703376888051138596) (lf 2023635) (lf 2023635))) (node (node (lf 954848892909928580) (lf 85769020833820) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959857203) (lf 119859653066816) (lf 3959857203) (lf 3959857203)) (node (lf 14027432081) (lf 7305658325498614562824) (lf 14027432081) (lf 14027432081)) (node (lf 3195149) (lf 7453367412465659838520) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236557) (lf 11543085096) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 1103473177297993736) (lf 16711688377) (lf 16711688377)) (node (lf 189121973370964) (lf 7231952416195958210572) (lf 189121973370964) (lf 189121973370964)) (lf 3506485))) (node (node (node (lf 10000375941) (lf 3506539) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 119858310889516) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 1103489671583268896) (lf 15235342531) (lf 15235342531)) (node (lf 57731273482279) (lf 7969714100451206758426) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 2214731789) (lf 12214255627) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 9150503894947532996662) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 1103500669115629636) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040055) (lf 6789167522324991524902) (lf 2040055) (lf 2040055))) (node (node (lf 7896026205551422750854) (lf 85768752496668) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 13691043916) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 6051198665889813790732) (lf 14698569923) (lf 14698569923)) (node (lf 3227927) (lf 8560262132181328658494) (lf 3227927) (lf 3227927))) (node (node (lf 103914654638229) (lf 1116992771199516712) (lf 103914654638229) (lf 103914654638229)) (node (lf 855787295844221098) (lf 1103472078054785036) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 50033349713947) (lf 7305604288900155785236) (lf 50033349713947) (lf 50033349713947)) (lf 3547567))) (node (node (node (lf 1188959098322862084) (lf 3539321) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125355869642884) (lf 1116994970222805044) (lf 125355869642884) (lf 125355869642884)) (node (lf 125908377182403) (lf 1103500666968145956) (lf 125908377182403) (lf 125908377182403)) (node (lf 199018786078794) (lf 7969903251635556663322) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 11879587985) (lf 13691314252) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 1116992771199942710) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 5682227753418909384712) (lf 114912724082885) (lf 114912724082885)) (node (lf 9187586568371679461560) (lf 8560118003799113007142) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14564139157) (lf 7822284264148849655836) (lf 14564139157) (lf 14564139157)) (node (lf 105015777091751) (lf 1026937270387376212) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 7674521151578461880332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244321)) (node (node (lf 6375612447) (lf 1026937269984591912) (lf 6375612447) (lf 6375612447)) (node (lf 34638576148527) (lf 1103472078591655956) (lf 34638576148527) (lf 34638576148527)) (node (lf 999920078253801626) (lf 8560036929110215540756) (lf 999920078253801626) (lf 999920078253801626)) (lf 3440973)))) (node (node (node (node (lf 548899) (lf 3342681) (lf 548899) (lf 548899)) (node (lf 10625612834976808796176) (lf 954857684640104492) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356228129) (lf 1103486372377247766) (lf 35738356228129) (lf 35738356228129)) (node (lf 122610177982622) (lf 8560036930209727168534) (lf 122610177982622) (lf 122610177982622))) (node (node (lf 112710479126669) (lf 327691) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339370061863) (lf 117654589980724) (lf 31339370061863) (lf 31339370061863)) (node (lf 14564253893) (lf 1103500667370799146) (lf 14564253893) (lf 14564253893)) (node (lf 974947) (lf 7010510435711887654948) (lf 974947) (lf 974947))) (node (node (lf 29139004465171) (lf 16643981323) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605737) (lf 918839883945574464) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436465227) (lf 6125039683181291503624) (lf 5436465227) (lf 5436465227)) (node (lf 3285391) (lf 7305739412282139934768) (lf 3285391) (lf 3285391))) (node (node (lf 120409073885339) (lf 136349911810076) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279136309) (lf 136354743648356) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068487) (lf 6789140486433576091660) (lf 135804653068487) (lf 135804653068487)) (lf 3440941))) (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 105564659515436) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 1103490770692259866) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 8191264178321450680342) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385035) (lf 117656804573236) (lf 385035) (lf 385035)) (node (lf 89462576903014139050622984) (lf 102266795671606) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14564335753) (lf 1103500668310323256) (lf 14564335753) (lf 14564335753)) (node (lf 1728691) (lf 8560081973902582349860) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044238822162438) (lf 7084324429206577840156) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550856883) (lf 136352327729216) (lf 12550856883) (lf 12550856883)) (node (lf 5839167571) (lf 7305703361494888349704) (lf 5839167571) (lf 5839167571)) (node (lf 3326221) (lf 7969885253729721565240) (lf 3326221) (lf 3326221))) (node (node (lf 1279039888305635340) (lf 112155286732840) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576050203) (lf 1103486371437723656) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 7969822179145682452492) (lf 14564384981) (lf 14564384981)) (lf 3522871))) (node (node (node (lf 13221666949) (lf 3359091) (lf 13221666949) (lf 13221666949)) (node (lf 29139809902597) (lf 11543593004) (lf 29139809902597) (lf 29139809902597)) (node (lf 1613893) (lf 1103500666699710496) (lf 1613893) (lf 1613893)) (node (lf 13208400238713586335782) (lf 6272640667264605274138) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 3288473609) (lf 1026922976333217803) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 9150539923744552026166) (lf 26941055082509) (lf 26941055082509)) (node (lf 13691871426) (lf 1103500669249847366) (lf 13691871426) (lf 13691871426)) (node (lf 2023607) (lf 7010555472807673069606) (lf 2023607) (lf 2023607))) (node (node (lf 14563860629) (lf 7084369465202851627036) (lf 14563860629) (lf 14563860629)) (node (lf 34638307680295) (lf 1117004865827815500) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972369477) (lf 6789068428839538032652) (lf 48933972369477) (lf 48933972369477)) (node (lf 3162395) (lf 8560262136579375169606) (lf 3162395) (lf 3162395))) (node (node (lf 103914386137229) (lf 918839882200645672) (lf 103914386137229) (lf 103914386137229)) (node (lf 855786745484361882) (lf 1103483073171226636) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558295504352788506) (lf 6125039689778361270292) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260741))) (node (node (node (lf 9731907717) (lf 3383707) (lf 9731907717) (lf 9731907717)) (node (lf 56628540153895) (lf 12885426228) (lf 56628540153895) (lf 56628540153895)) (node (lf 15369674949) (lf 1103478676869480486) (lf 15369674949) (lf 15369674949)) (node (lf 1630361895557480490) (lf 7969732118148251156512) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1204243) (lf 1026937269984591883) (lf 1204243) (lf 1204243)) (node (lf 130303739076749) (lf 9150503897146556252218) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849541) (lf 6493884492663606050824) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007229) (lf 8560181054193896308774) (lf 2007229) (lf 2007229))) (node (node (lf 14564139145) (lf 864776897476165660) (lf 14564139145) (lf 14564139145)) (node (lf 135802102669463) (lf 1117009263874359380) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775721031) (lf 6272586616372495335436) (lf 52232775721031) (lf 52232775721031)) (lf 3195173)) (node (node (lf 4228112407) (lf 14362001448) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893935505438) (lf 1103483073708097556) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832853197) (lf 7674755343157132083220) (lf 14832853197) (lf 14832853197)) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 1297071879269613584) (lf 94564845518892) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 4362543137) (lf 1103496267982045206) (lf 4362543137) (lf 4362543137)) (node (lf 7181492323) (lf 7305703369191469744150) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552966797) (lf 136348502523944) (lf 112711552966797) (lf 112711552966797)) (node (lf 57728185999399) (lf 1117012562409111604) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638077639) (lf 1103489672657010736) (lf 15638077639) (lf 15638077639)) (node (lf 811059) (lf 8560036937906308562980) (lf 811059) (lf 811059))) (node (node (lf 10182836931262867980292) (lf 85765396955164) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11215908654132681310224) (lf 8412670166292385923136) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6375989323) (lf 6493992579054663139336) (lf 6375989323) (lf 6375989323)) (node (lf 3383707) (lf 7674737344151785357360) (lf 3383707) (lf 3383707))) (node (node (lf 120409073868947) (lf 85769021341724) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953542185) (lf 1117018059967348836) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061571270) (lf 6272640659568023879692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244337))) (node (node (node (lf 4630618117) (lf 3408231) (lf 4630618117) (lf 4630618117)) (node (lf 12013838499) (lf 112161729380396) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 1103503964831989786) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 6051252716781923729434) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647215) (lf 125351036878859) (lf 647215) (lf 647215)) (node (lf 90067113590792198824411146) (lf 7896071254737473241142) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972891882010476680) (lf 1103490773108179006) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2007253) (lf 7969822192339821985828) (lf 2007253) (lf 2007253))) (node (node (lf 12282159251) (lf 8043555121041219354652) (lf 12282159251) (lf 12282159251)) (node (lf 12550824083) (lf 105560230641728) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 8560117987306438590472) (lf 6107586579) (lf 6107586579)) (node (lf 3260687) (lf 8560199078488010473528) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397517) (lf 125351036878888) (lf 88521223397517) (lf 88521223397517)) (node (lf 105016045559979) (lf 1103496267042521096) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777879) (lf 7969903243938975268876) (lf 1777879) (lf 1777879)) (lf 3473723))) (node (node (node (lf 319495) (lf 3539315) (lf 319495) (lf 319495)) (node (lf 88255274378863047984037892) (lf 1116987273641803820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940561512599404548) (lf 1103475378200330276) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500755045) (lf 6789167515727921758234) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436219409) (lf 963875882433953856) (lf 5436219409) (lf 5436219409)) (node (lf 1351106279510409228) (lf 119858981978166) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1679437) (lf 1103500669518282826) (lf 1679437) (lf 1679437)) (node (lf 8121032761) (lf 8560081975002093977638) (lf 8121032761) (lf 8121032761))) (node (node (lf 12416376969) (lf 100066027552796) (lf 12416376969) (lf 12416376969)) (node (lf 93694038668630720082395158) (lf 9150548947436481200212) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1531270608053633044) (lf 7453151215494289850380) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326235)) (node (node (lf 8117414157133615939732) (lf 1026926274868150312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953559213) (lf 1103492968776024076) (lf 12953559213) (lf 12953559213)) (node (lf 121510733439179) (lf 7674566191972782178324) (lf 121510733439179) (lf 121510733439179)) (lf 3227975))) (node (node (node (lf 221195) (lf 864776899422322716) (lf 221195) (lf 221195)) (node (lf 88859811120682653817520134) (lf 1116998268757737524) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377182341) (lf 1103490771497566246) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676941) (lf 7674593220167616217120) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570224147) (lf 1117010364392734806) (lf 5570224147) (lf 5570224147)) (node (lf 8707709976289488486540) (lf 117660227125306) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 6051198663690790535176) (lf 130305886871693) (lf 130305886871693)) (node (lf 134156258083004) (lf 8560226090190170095654) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 972878684649324680) (lf 9150503880653881835548) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015642742935) (lf 14362132566) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641372183) (lf 7453178237092054122508) (lf 52232641372183) (lf 52232641372183)) (lf 3260711)) (node (node (lf 10805829783) (lf 14630469672) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405471) (lf 1103492969312894996) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832738461) (lf 6272586621870053474326) (lf 14832738461) (lf 14832738461)) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 286725) (lf 286725)) (node (lf 14966579355) (lf 868392) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309471) (lf 1103466581167652886) (lf 105015911309471) (lf 105015911309471)) (node (lf 1576312102422429726) (lf 7010501420816051503126) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 80999653353768227677749252) (lf 1026906483658555403) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100066766635142) (lf 14227767348) (lf 100066766635142) (lf 100066766635142)) (node (lf 12027664488512300269574) (lf 1103509463195516966) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1941681) (lf 7453367399271520305184) (lf 1941681) (lf 1941681))) (node (node (lf 10403111059) (lf 15301927012) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 12483084346) (lf 4228259887) (lf 4228259887)) (node (lf 130305886822541) (lf 6124994647185017716744) (lf 130305886822541) (lf 130305886822541)) (node (lf 16510599358) (lf 7969822195638356869162) (lf 16510599358) (lf 16510599358))) (node (node (lf 85231410240267290920763402) (lf 117658213859356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925142) (lf 1117010363385954390) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881991) (lf 6789122472035066576908) (lf 122610110881991) (lf 122610110881991)) (lf 3162411))) (node (node (node (lf 1335443) (lf 3277151) (lf 1335443) (lf 1335443)) (node (lf 12953329821) (lf 8412535047308448284716) (lf 12953329821) (lf 12953329821)) (node (lf 106115288670369) (lf 1103472078994309146) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 7674728322658879438870) (lf 1876069) (lf 1876069))) (node (node (lf 918828892453707908) (lf 94565113888779) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31338833158153) (lf 125351439925300) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564335813) (lf 1103503966308384816) (lf 14564335813) (lf 14564335813)) (node (lf 2007251) (lf 8560054952304818077732) (lf 2007251) (lf 2007251))) (node (node (lf 10537312389) (lf 10469310492) (lf 10537312389) (lf 10537312389)) (node (lf 105564995944592) (lf 963875880219361344) (lf 105564995944592) (lf 105564995944592)) (node (lf 184723389923344) (lf 8560027915313891016712) (lf 184723389923344) (lf 184723389923344)) (node (lf 3293449) (lf 8560226095687728234544) (lf 3293449) (lf 3293449))) (node (node (lf 981886983952621714) (lf 918828887084204072) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526455) (lf 1103466580228128776) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 7453250294686092181516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3391851) (lf 10000343173) (lf 10000343173)) (node (lf 12013887651) (lf 117659287601196) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 1103478676466827296) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 7305631313796454940698) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10604380294) (lf 954863182198259723) (lf 10604380294) (lf 10604380294)) (node (lf 12483657899) (lf 9150449851752004452406) (lf 12483657899) (lf 12483657899)) (node (lf 1663051) (lf 1103490773510832196) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 7674755351953225105444) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985488019) (lf 954848888547082268) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363446580124630417428) (lf 117661435084876) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698602707) (lf 5534689831825006821388) (lf 14698602707) (lf 14698602707)) (node (lf 3227925) (lf 7453376422963449479230) (lf 3227925) (lf 3227925))) (node (node (lf 103914386186381) (lf 12214255656) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911276699) (lf 1103464381473275916) (lf 105015911276699) (lf 105015911276699)) (node (lf 2040025) (lf 6125012668180596998164) (lf 2040025) (lf 2040025)) (lf 3277119))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 1026915284114751620) (lf 100062672109620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369543875) (lf 1103490771363348516) (lf 15369543875) (lf 15369543875)) (node (lf 1908965) (lf 8560081968405024210970) (lf 1908965) (lf 1908965))) (node (node (lf 10805715081) (lf 1026926277217255488) (lf 10805715081) (lf 10805715081)) (node (lf 95119232770189) (lf 1026920777444524086) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920104460) (lf 1103509466550960216) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1121531563521933528) (lf 7674674288259443916838) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14563942549) (lf 7896044218846057807900) (lf 14563942549) (lf 14563942549)) (node (lf 105015777091763) (lf 14227947604) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834406084) (lf 7231799293808627335180) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3522845)) (node (node (lf 2214846491) (lf 1117004865827602472) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244535) (lf 1103464382010146836) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410684874907) (lf 7969732111551181389844) (lf 120410684874907) (lf 120410684874907)) (lf 3195211)))) (node (node (node (node (lf 548875) (lf 3211609) (lf 548875) (lf 548875)) (node (lf 8191210140627843104918) (lf 136347495776296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864796144299327646) (lf 1103475377260806166) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 122610245099679) (lf 6494001593950499291158) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 95117487743109) (lf 100059182333963) (lf 95117487743109) (lf 95117487743109)) (node (lf 31338833174565) (lf 1117009263874179124) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430036163) (lf 1103490771766001706) (lf 14430036163) (lf 14430036163)) (node (lf 15906513073) (lf 6272640672762163413028) (lf 15906513073) (lf 15906513073))) (node (node (lf 14161240211) (lf 1106026) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 1116994970223198266) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 6051225685288554807304) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3195139) (lf 7969885246033140170794) (lf 3195139) (lf 3195139))) (node (node (lf 102815008792731) (lf 125354795368476) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 136354072559706) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 7674566187574735667212) (lf 122609976631495) (lf 122609976631495)) (lf 3309867))) (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 7527136367765052981292) (lf 1335331) (lf 1335331)) (node (lf 869299194036617376) (lf 1103483074110750746) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1603338648727339076) (lf 8191246163922941165590) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 385041) (lf 105557411659787) (lf 385041) (lf 385041)) (node (lf 57728186064937) (lf 136347495776308) (lf 57728186064937) (lf 57728186064937)) (node (lf 14564237449) (lf 1103490772705525816) (lf 14564237449) (lf 14564237449)) (node (lf 2023603) (lf 7453277329477995986980) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1116978477548240924) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 125357211287616) (lf 3557187603) (lf 3557187603)) (node (lf 14027432081) (lf 7969741112153366380552) (lf 14027432081) (lf 14027432081)) (node (lf 3244301) (lf 7674728341350577111096) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 1026915279751708712) (lf 15944730714125) (lf 15944730714125)) (node (lf 136352328261814) (lf 1103475376321282056) (lf 136352328261814) (lf 136352328261814)) (node (lf 1549304248486510676) (lf 7305739392490930634764) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3539307) (lf 11074117765) (lf 11074117765)) (node (lf 29139809902627) (lf 9150566939844758159404) (lf 29139809902627) (lf 29139809902627)) (node (lf 14161633475) (lf 1103490771094913056) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 6125057707475405668378) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288473613) (lf 954865381221548043) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131685) (lf 116560447045686) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 1103503967650562116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130775) (lf 7305676356389798494246) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805764245) (lf 85769020932124) (lf 10805764245) (lf 10805764245)) (node (lf 34638441930791) (lf 13691076684) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698569875) (lf 6124985642184786214924) (lf 14698569875) (lf 14698569875)) (node (lf 3277079) (lf 7969903275824812474438) (lf 3277079) (lf 3277079))) (node (node (lf 121506840682645) (lf 12482723880) (lf 121506840682645) (lf 121506840682645)) (node (lf 855787295844221082) (lf 1103473177566429196) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558297154224275530) (lf 7674539170375017906196) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178821))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1368103) (lf 918839882200645684) (lf 1368103) (lf 1368103)) (node (lf 14295867589) (lf 1103503965503078436) (lf 14295867589) (lf 14295867589)) (node (lf 199018786078762) (lf 7969930273233320935450) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 14027071633) (lf 1026932871938015243) (lf 14027071633) (lf 14027071633)) (node (lf 103915728511117) (lf 105565599039546) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301387) (lf 5903588682303826657288) (lf 121510062301387) (lf 121510062301387)) (node (lf 1121530463204868280) (lf 7305766428382346068006) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12416458889) (lf 7896071240443822080028) (lf 12416458889) (lf 12416458889)) (node (lf 105015777091735) (lf 9150611997831264501844) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834291348) (lf 7969669056758351577100) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277089)) (node (node (lf 2080595991) (lf 116555078336552) (lf 2080595991) (lf 2080595991)) (node (lf 96111964126363120197550110) (lf 1103473178103300116) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 990912328639266970) (lf 8560081965106489327636) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297054836638056464) (lf 963864884029063212) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 35738356162593) (lf 1103489670912180246) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 7305676347593705472022) (lf 1859683) (lf 1859683))) (node (node (lf 112711552868493) (lf 125351036780555) (lf 112711552868493) (lf 112711552868493)) (node (lf 26940786663433) (lf 117654858416180) (lf 26940786663433) (lf 26940786663433)) (node (lf 15637995717) (lf 1103509463463952426) (lf 15637995717) (lf 15637995717)) (node (lf 974931) (lf 7305658340891777351716) (lf 974931) (lf 974931))) (node (node (lf 29139004465157) (lf 125351439925259) (lf 29139004465157) (lf 29139004465157)) (node (lf 91880723694654925561987088) (lf 918839884214009920) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5436465223) (lf 6493974564656153624584) (lf 5436465223) (lf 5436465223)) (node (lf 3318163) (lf 7674674293757002055728) (lf 3318163) (lf 3318163))) (node (node (lf 102815008776339) (lf 1026906483793362972) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953558569) (lf 868454) (lf 35737953558569) (lf 35737953558569)) (node (lf 122609976533143) (lf 7453223273088327909388) (lf 122609976533143) (lf 122609976533143)) (lf 3457325))) (node (node (node (lf 4630585349) (lf 3506533) (lf 4630585349) (lf 4630585349)) (node (lf 6644097059) (lf 8412580083304722071596) (lf 6644097059) (lf 6644097059)) (node (lf 5033730115) (lf 1103492969715548186) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727093284) (lf 7969930271034297679894) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 647179) (lf 117653515960331) (lf 647179) (lf 647179)) (node (lf 89464347826477860678565896) (lf 9150422830154240180278) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15638077577) (lf 1103503966845255736) (lf 15638077577) (lf 15638077577)) (node (lf 1108019663920054450) (lf 7010591500505180471332) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256777044239291965446) (lf 7527046286976412385308) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388643) (lf 1026926275002662976) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 7453277314084833198088) (lf 6107603027) (lf 6107603027)) (node (lf 3162383) (lf 8560181064089500958776) (lf 3162383) (lf 3162383))) (node (node (lf 1279038238836817932) (lf 116553870114856) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414164371814629418) (lf 1103489669972656136) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136903762043093) (lf 8560117989505461846028) (lf 136903762043093) (lf 136903762043093)) (lf 3277113))) (node (node (node (lf 13221798021) (lf 3391859) (lf 13221798021) (lf 13221798021)) (node (lf 55528894308389) (lf 136350985551916) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042086981) (lf 1103503965234642976) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214755541699262988326) (lf 6789149501329412243482) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5435957257) (lf 102261695397899) (lf 5435957257) (lf 5435957257)) (node (lf 11068262641749675245580) (lf 117659958689846) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14631403723) (lf 1103503967784779846) (lf 14631403723) (lf 14631403723)) (node (lf 16577650871) (lf 7305703377987562766374) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805764233) (lf 7527091322972686172188) (lf 10805764233) (lf 10805764233)) (node (lf 34638307680279) (lf 1117004865827848268) (lf 34638307680279) (lf 34638307680279)) (node (lf 48933972254741) (lf 7010429357724455305228) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195163) (lf 7969930299621600002122) (lf 3195163) (lf 3195163))) (node (node (lf 121506572181645) (lf 954868679756480552) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559227) (lf 1103486371706159116) (lf 12953559227) (lf 12953559227)) (node (lf 122610379350227) (lf 6789122476433113088020) (lf 122610379350227) (lf 122610379350227)) (lf 3342661))) (node (node (node (lf 1122437) (lf 9060024331) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 1026926274868150324) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295801989) (lf 1103483074916057126) (lf 14295801989) (lf 14295801989)) (node (lf 1941733) (lf 8560027928508030550048) (lf 1941733) (lf 1941733))) (node (node (lf 1543675923) (lf 116555346771979) (lf 1543675923) (lf 1543675923)) (node (lf 6936768500368374268044) (lf 116560715481146) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 8559919828922833928200) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941725) (lf 7969903258232626429990) (lf 1941725) (lf 1941725))) (node (node (lf 828750302433935496) (lf 9150449837458353291292) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015642841255) (lf 119861129461846) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775720983) (lf 6789095450437302304780) (lf 52232775720983) (lf 52232775720983)) (lf 3162407)) (node (node (lf 6375596055) (lf 1026938369496236072) (lf 6375596055) (lf 6375596055)) (node (lf 11732417495893667069982) (lf 1103486372243030036) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853149) (lf 7969903248337021779988) (lf 14832853149) (lf 14832853149)) (lf 3211601)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 10805829789) (lf 94565113954348) (lf 10805829789) (lf 10805829789)) (node (lf 106115691389105) (lf 1103500666028621846) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024035) (lf 7674638250666331865110) (lf 6913024035) (lf 6913024035))) (node (node (lf 774704907479523460) (lf 94561490010123) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 57727112241161) (lf 15301640244) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027382921) (lf 1103490772168654896) (lf 14027382921) (lf 14027382921)) (node (lf 679987) (lf 6494019616045590200356) (lf 679987) (lf 679987))) (node (node (lf 10182981046450943836164) (lf 819740897712603164) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106114751766673) (lf 954868680964603968) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989319) (lf 6789140484234552836104) (lf 6375989319) (lf 6375989319)) (node (lf 3178761) (lf 7969885249331675054128) (lf 3178761) (lf 3178761))) (node (node (lf 837756402579759250) (lf 1116978477548748828) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524816023605) (lf 1117018059967381604) (lf 66524816023605) (lf 66524816023605)) (node (lf 8191327264458147414166) (lf 6494001588452941152268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260721))) (node (node (node (lf 2483200005) (lf 3424615) (lf 2483200005) (lf 2483200005)) (node (lf 15235063971) (lf 9150503889449974857772) (lf 15235063971) (lf 15235063971)) (node (lf 5570617411) (lf 1103509462390210586) (lf 5570617411) (lf 5570617411)) (node (lf 128108474179749) (lf 6125039693076896153626) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81605370723245044590002182) (lf 7113965579) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 105565330604086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476048404616) (lf 1103492972131467326) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 2023543) (lf 8560118002699601379364) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 94568469331996) (lf 14429642899) (lf 14429642899)) (node (lf 837769598262853778) (lf 1116998268758048832) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14430150867) (lf 7969885227341442498568) (lf 14430150867) (lf 14430150867)) (node (lf 3293455) (lf 7969930289725995352120) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682651) (lf 7113965608) (lf 121506840682651) (lf 121506840682651)) (node (lf 105016045559963) (lf 1103500665089097736) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711885015) (lf 8560199054298754662412) (lf 16711885015) (lf 16711885015)) (lf 3506491))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 125905692565667) (lf 837769590141796404) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940565910645915652) (lf 1103478676735262756) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57731273498665) (lf 7453250302382673575962) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9731940489) (lf 981890277923356683) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292645) (lf 125356540198966) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 1103500669920936016) (lf 44535388921925) (lf 44535388921925)) (node (lf 8120901689) (lf 7010591501604692099110) (lf 8120901689) (lf 8120901689))) (node (node (lf 14563860617) (lf 8412535038512355262492) (lf 14563860617) (lf 14563860617)) (node (lf 93696104730989123407855654) (lf 119860995244116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531272257522401300) (lf 7674512144379207122956) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3375389)) (node (node (lf 8117414157133615939724) (lf 1116998268757737512) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559197) (lf 1103496267310956556) (lf 12953559197) (lf 12953559197)) (node (lf 121510733373595) (lf 7969714097152671875092) (lf 121510733373595) (lf 121510733373595)) (lf 3260743))) (node (node (node (lf 352267) (lf 864776894657298443) (lf 352267) (lf 352267)) (node (lf 88859811120685952419553286) (lf 13690830900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670172895966150788) (lf 1103492970520854566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676909) (lf 8560036935707285307424) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 14630838362) (lf 10134659219) (lf 10134659219)) (node (lf 8707709974640019669132) (lf 9150548933142830039098) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 6124985639985762959368) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023647) (lf 8560262118987189125158) (lf 2023647) (lf 2023647))) (node (node (lf 972878685320429704) (lf 116558702215196) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 135802505322663) (lf 14362165334) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907479) (lf 7674539165976971395084) (lf 65427317907479) (lf 65427317907479)) (lf 3309863)) (node (node (lf 12819112095) (lf 119853613269032) (lf 12819112095) (lf 12819112095)) (node (lf 12953575611) (lf 1103496267847827476) (lf 12953575611) (lf 12953575611)) (node (lf 995415378645057692) (lf 8560009908611962896406) (lf 995415378645057692) (lf 995415378645057692)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p37871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191a2b7c6bd0add15ae35e856a8acf1af42b3456d8d7a15b2374c6b90dd11bb635c86ec8dd71ae4375428b80ca0a2a84ec5030df90bce17986fca08b4114035509b80fa03e40d58186a1330b6c84bc7ab0f2f214c3cb500981aa40220edc3dd05f107660ed86fb03b1425634082f8a12716ec36786e6a1230c1c06c8417062d423e0f888292072085281ec6810a1120a60f8805d06b240f2248c06709211e3614b908e8eb71e343ad47c990521f22847c0d50efd42361a9877e8fd31f2c3f4508b8a5614223aac86f0ea9422603d80cf05aa00ec043413181ee04c2843c62d16f54216014847ea10707f4063473d805611fa05fc73d017d1c5e38b808aa103105c10a507f818e038c07681e2a0fb1f6438f507b90ae20f283cc05920f101ce02c8072a0f31c7c039507780b20a6c035800704f11dde3bb80be9fcf0c247f3507581e2031a839c7db0fcf21c43f350198646031a3eec05920e51cee05f901902651cde05f87370e7621bc42f871f0fba41ce0368009090d41c603280c6a0db07c403e906ca0df0d643bf506d81f60d64813506b8062022a834c38d02b20e12388c0d50a361c42833c0590911419606a851f0c9e1c42831c7f50a49418629780c68e831d0405f505f80b204ca82ec141070d416e39187f88e230ac402c8710a0b31cdc05f426d84da09ea42bc87310ae1a8282bc059052200d4035479d8e461e7282acfe100e5414e0698297060a1dfa828c059006e01b27fbc41706391dfe02c901d10521dfc13c8011000e3fda80ec0590e4e1d4480e47778eee09fa3e3c8510f8d3ff605f8ffd0435413e3a687588e73005c05f87390e1d1e3e414878e8fa7217c3e9504d84760bf23f1c7cb0fc53f267e4902a8e2f1c5c05f504b809e0b9c11d8262a0070ed405f9003030d169605f85270b4a1cda824c03300b2034c0d5806d0e8a0472823c0e3064d41168148214a0870db4216428384720a0a820c0590196021c036903f8e461cba81ec0fb02610af61da82bca07701fc15e47a790e61e9a3ddc8730f7540e63a6876c8f1b21443c650378ffa1f2c39a47338f1e20a4399503581c60bb4193503392ea1c244d0501f81c60bb480f478590a61e1240cc873103140c63a6878a90cb219c432473f8e7e02fa400c873100140be1968344a05b0cb41dc502b865a0d0a3a2c74510e21c82386c0df0e19409619690248f1302fc39c87888f0f21bc3c3477b90be1dea814c76d0e47217c391500980ba0a5c804502780b602fc80c8138a04b0d0c7de83b88f7321d43dc47a78f4e0d0a396c8710e593f8e7f183189fd71a847f5882ea047039480fc04f013d1de603f805d046a407c15f8779202f21c43c44777a02e1dea38bc73710de1caa386c045013d01be3bb877f0e1a1c5c38f87e100dd405639d80be8e2302fc39b873b0e1a1c4438f87dd00df4054037502190be1f7280fc23504f51c5602d8714a03b01ac0028130a037016c09847158e2a02fa3a6c85f0e9940663a6901790be1cea38ac7150e791e8638b87a0a02b0024244474990de1d22809c05b006a034c808c06b1fc302fc7f0871e850701941b68282a01f21443ad500d84ae2dea3a7c7d90ed11c5638a874f02613fce7f98776a01707bc0985009806601aa803c86f0eed1d5e4388756a00b08ec16547d990de1f62801c7570e7321c439c50018ed2085a7ffc215017e3ff67f087689ff7030c1934ff98e9e21443be4ff7826201ac7fac7491fe721bc38f4ff1842a04747f7c76b1fdb21c43a24feb90ea21523b9c77304660d0401f825a9fd31c5c3bf484790e6211a136c77f017e1c5c39f426584ca00741364fe7846a09e27f2c107034d3f8e05f879b1fc321bc39b4fdf809a027a7eec06504720a0a7edc06504720a127ecc01f0056098a7ebc2950ca93f5636b83a7028a0cdc1c347b58d7a11bc2fc85668e371c6c3da4fbd9f7a1ee27e9c6bd0b6e1baa7e8c243048a1ada7cec3df0bfa3e727e7c14507113f3604a85129f9706140d94fc990c63f1e43987a69f8b08fc0164fc3809e099a3d8c8750f613f06112812903b93efe35e853f0b7217ec09485689f7b21d43d2485990b21a827ddc7631007219c4014817902e21d43af471d8e3a205c2e7481f903e20b43df4fb98ffe3ede43a88169f6b03b41934fb38d7219ac3734fb18ba23ebe350881b10ce21627d6c3cf07a20cec1624fab9f421ada3d4c8670f513ea62168fa7864a031a7d2c5390ba13e8e34186fc9f43009c01486249f3f09241624f9d845202540ef4f6b8d4a3daa7cdc3df0df914f629b853d08b6005c3e7886f0e153e6629a85589f2f08f411d83d29f2b0f4c7c9c23b05893e461ff83ce9f1f11242694f8d8892136a7c5c3d907a53e2636985a29f0f082c2cb861486370c1c18d83f50f361f0e43787c29f0b0f7437e4f7d9ef23df42d14f838012001400085170af2121c0998f818fbe3dfe428874e8b33082c2cc86d502993df63698f78847f08f411f86b69ef71aac35885a09ef3080430a4f778da62e02410c86f10411bbe35c86ee9eeb1ae436686ea8b4b21bc3fa459f8b4a1ab42cf4f73888613b42694f718d021a9c7b7c5fd07c21bf27b6c6a71ed70f7c7b4c5fd0df93d9e2648670906321cc4184f658d6a1ab41018205070d3d8e26485d49ec3043c0d04f5f8a861514016428b84820a2a7aec5390b9d) (ReplayFast.packedGroup 6 0x140e281867b014546e60e9822ca36f04340d351b58e1e1c828d9c1ff018d46c6019806c8e77016c39d504f83de061c8278132a35f015c01651ad863e0f7434091ab812e0bf28d4c203020e05328d3c2050792103a8d2c3c90585468e07180a2a3430fec19a83cca33f17f404e81e2a33b1864318519b8da2199437451998a8e17aa8cbc101033d46562a087b4a32715042b35191875a1baa8c7c25105b54636317918b905a21228c4c6770d25461e07280a2a30b0cac8c1c7af068546063328640a2ff17cc2a08568a2fb2004418862f0d3615628bdc5410ad945e63338640a2ef11d48bac53f0ad545ce10080c6a2e314fc2b4479190761e428b7c47b0c8d45b67de902ea2d71b5c0a28386a2d306542f551678c46188401651658a8217a28b1c6ad0bd145861ec86fca2bf04a42b4515d823206da8adc79905b545661df86fca2af0c84216475f8f721d7a8aac16d03b9454e19683ba8b8317047d95151810201fc8a7c61b0ce5453633d8f84a29714dc2ea514980ba1f848108fe9202a003413d514781c2031a8a2c01b04c5450e37c86fb0a1145062fa85eea0f741ec32a513f842a4334043513d80a202821fcc3b507f144ee0298268a273122483e806aa26f080489ac0ef018d44ce01c805b019a44c409887490e5544c60d88086a25f1aec134512d806e0354158806aa2570c1c20b873f0f920fba894c0cf09c600f40455127806e1224743d07d00d936366c684e51d0d449602280a0a247151c2f451218406041c0cf511f8d02144288ec5e31ec1446e04390cd042d446635b823f005a18841355117882e07ac822511583ea0d6480d42bf861208d415f511381a200f4272808aa223067c0d1810f0bd1443e0f480f70af204cc2d788150ea5443638f806aa21715dc09c510980521242883c6250d6d44161488fe6a00717ec37e444d889a112c35b4ff980fe0c2c801482986b220a47fc82788d431a841db45018a02074c05050cfa19e3f9a881c35901ee3f9c7fc901a85f7209c30442ef85de075438642f185e20bea880c83f1036173a87fc0ed08460c9a87ec80b0eb143ee0b08f1090bf00c442f4ff38462415c7f98278a1f306b410a50f78a321f9287ac03109ca43ce03690f1a07e0222877c00500d943b62728524a0031d2480050eb897205ea841c06321051a3e34786fca1d3186431a50e781964396018806c8f170c2c15e880b0f15438e01a806ca153407c17a90a8a1c30ed40f8818687fb0ff406350df841a41d286ec20d018d436e2da853f0f69436621a8486a1af19e437e50d581fe0532869c20921a3018c06350cf9fe601c2866c72d0ed5432e19683b6a193139404450c7805609a2862c1331ff20a02389c1331efe1c4a861c1d50df9430607281d70a02028285ec7e50e821c7c3f190bca17f08fc13350bd80d6002424350bb8d721bf281cc577042e40e409950b98afa04e2350c7c10d4142de2ab811ea0930b34824509d813e028c0ea81d7213942d62208490a1670ec40c350b18bf21bf2857c7190f490bee28180a285ef0bec37c82f6a15b14ac34950ab8fca418a7b5c4710cfa3dac32050a983aa075c37e50a7842a42963b6880b8e4601b22c1c58310162152851c72300e5424e0f381ab00664112399c0e509fe028a15fc0870e660afa83bcf7f20db1c94036506b83a2074c37e4445888e111435b42f5809e0bd428380a285e70bd4179506783e61f92832c06b20bf3fd480550598f621e92829c72300d541260d4809e8eef3f9c3be8f7f20150e2e0ab838387061abc1c5471780f61c5a136c05d04d914f602e87768a7714ec29e504181a641da388c0810e21404e182906480df017c0374ff783d2404a15ec07f057921d606b852290e714642934871860e3fda437c30d20d9219e07c904890bf01ec820413183d204c242ec06720e9216e0f4905e90b307a482948538a2e419a428c07b20d51de618487788b33018c2cc406b80b201aa038c05900e101b602c806c830f01f40c3427980ba09e2045c07b01150afe03f82be831301f40c4418b80fa062a245c05f0915122602f8488810f01ec04344cf8102133a243c05f090d123602f848c84fb017413e428180ba0a0213dc05d04f509fe02e827e8273016c09c413380b604ca09ac05b026904de02d8136899b0204266408980f60222046c07b0119212e35c9092907f219c42c483390ce20fa416c86710651e4e43987928ec321cc3b0481190be20423a3c85f0e8d1f9643790588e1721bc38547cd90de1f923e0c7cd0f811ebe3e687ae8f331f343cc47678f9a1d9a405c82d1015201e41688068fe320b43f84765905a1d92422c8531095210642988408fdf214c3f7483590a620d238cc8750e3120ee43a8844905721d441d47cb8f9620aa40ac7cb10291ff63e587fc8faf1f2c3eb482790a2209a409c85110251ede42887b68edf21443b7470f90e21c3a3e8c8710fa11dd643887748d432174350485590b61a8238cc8550d41005e38c80168e271c4c00b470f8e1e005a385c70b002d41160698059208942861da81f106160fba84fc3ff05953f9e02e8fe6a01703ec02d900a9f8317ec7e0509b83ce426a7e9c6cf1fa5190e35d8642850f0194143428580ca0a12144c06505111b9e35c86e68ad31af42b4414d80c60532320c6bb0c81192635d86488c8b1aec32246478d76)) (q (ReplayFast.packedGroup 6 0x21343f8808100f619e445884e90cf6227c03f884f0f324cd431682daa66b19ec44f8677117a22fc8a88849105a186c318933384a62232907c65f241d4cc641887828243155c090532f804e006c13447378e6e000c0078e86a65b0f3c1ea83d91f3d4cae213822ca653035403751178066445a993c4350915435686a8180a27303940525091859e4242037d13900dd49ce11a9272a64b1b4c2a3860d0b394c8e30691989c9b014c0964d9188ae47526c0cd811b223932990c06101be031a98fc231061a09e2892c0df22494c7616f863f04cf08ec133531b8a8217aa8cbc207232d4c6621b84df099946f612082c49d5b08141e4836f020e05342078161034e151c8de86d30b393a5e74b82971d594c5e0f79315a002402a989c0d300d52506021862d08b924a649493131262095c4a0531384a2094c4a54929923624a412c891ca6230354035530f963616ac59a530d8d561a94358930b9fa20a12984c30701ba1692983c051013d23e647985ab11f14c162fe81e2a5d706c49755303852e0c1480853018d4e1a8c2d352ff837a028297ec5370ab14bee384821aa5f3172430a52f78bca068297ac1e901b21cea3c7c2630c8d1cfe81d878f0e7d4bce1a691a6a5e306c489fc0cd227d36060d881ab1b014b462be92d125df07dc976c57d02654bae16a8086a5d307d496052e78bea143a972d2c911c53ab61488eaca5c7019c00c8023225e319a970c1b1019a022296fc6d707194b762718088a5b70d6442c52d985aa022a96bc6050f961d4a17dc2fb0fbd4b561ed81a0a5a720243d7834aa5a31d4c3e58608a59f48ac31b4ff385223fca966c6cd0dcd4b2e0f4821aa52b1b5494a52c98e12244a963c6e30e322182962c7df20423dfc80a800b02654b0e35886ab0b4534ee69d8d30a5830c3483752bf8bf245c28f6c6811f09391e01890109b173c141688f149af735ec72381af1b1535ee0d881ab1af53436340809d0a2533ee21e84cc99f307bc8f64cef84ae40aa676cced19f633ac0d68cf899db33b467781af1a1933b60d881ab19d944e600a800722714af6382838ca5771ea41a152b989ba11fa95bc6770c814ad601b806d25671174958c7d10e414abe30c862ea55b0f74190843087531b441d486e8a55719fc37e5127886a449a74bce9705463b5a954d0af068534e614682911a714a9e8c1919ca54b1e7418c52a38fa2116a91ac3ad24694a86465890b04ea224a94fc6d10dd134ee1468d3aa33f0f848cf529d9a2a0a6468b529b853e0ac473c529987fe4a5e1eb842c9bdf17dc37e4d019bde340414f8de8a52b01940318409066a0e32949c29705223aa2948c02304d14a3e3328268a51b019403184030705485637a92148fbb1c943ef87dc80df01bc13d528b8d621ad4125528985960b1419a928787b20f3a942c52320a7414c3fc52839d020a5c73f528189f249fe22184d29fff07ac20a8ffea37b0ffc8de527d9fa20a1a7b4c3db1ed149ee2e5818a827307bc07d8138a4f3114435b52778182110c02a802ca4eb17947c7527386120a02938c05508fe158c261526f8216164c0a6526d8382465a935d2670d6d49a608081a6a4cf114426a5265908a19b2931c8451039498641d87a4a3430f5c8d046298f4a1ebc38c886d0c521b8a5a9c61b0c3a2d4a0dac8170369497e1eb86fca4bb14fc36b86b6a4b7124426052598c3618ba910c1450dae375a34bc6970d32488292bc6d508061c1a92ac7f1106d494e30d918da31a19b2928c61b249f20bc926c83b0cd9492e30e866ca4930f84340809d05f9491e233847900593eee0dc8fbb0ab9421600d9084a48b094c921c31505b9490602880a6a47f09d4776523d8c3648ee3189183a30620e291cc82f0d9209d44158654a46f171c3774e958b8a1baa713c3511d2935b613a907a9acf389c6b684df1acd389e27084e31c4d48d636685c70dd548ce42a9231900e1562917c6770df9375e2de85a09b93375c6e481ad1aa948b6318922b906a1eaa914c32b0689489e6e981ad1a9948961298f0d8c3618c2747c4c90cd9380e7518e0306b23a3a768c4c90b9d386615d84c91c323c32752c4c91d49386670c83591da1488e2648672a443156c90fc345243b1ebc404521b8a723d8a90cc5d1242f18043835215a25e0bfa909c2bb077619bc3dec8450f79484641a862ea41f094c8ce520d89c61572905c5470bdd4826018806d207e2142903c3df240b089c2154d7f836206ac6bf4d91835e3642901c6cf0b7e1baa900c5470c1a17c28ffc6d30e0d47f61208284a3f741448fccff5203547de02880a2a3eb091c12486b6a3e71adc12483d28e7f01fc181873ea3e3461c1f080a0a3df03b42138326a3db03ec39d51eb89aa136c2fa9198a3d3020428e87e4a3cf0ac48ec8eeca3cb0c340fc9014a3c7164c22584909d63035406b8eb0a3c308141e4819ea3bf03b48d951dd81da45ca8edc23b058547668ec8d3b05363b728ecc2af052a0ab469851d78a8e45a28eac61b0c69474e27084df1ab1474640188489d0f3a1c24351cf8fd2005a1b2c0ef01c2357a1aec35d0d320d928e6c03109c202228e5c5cb099947260f780fb030d471e82d85249017202c39751c581ae145439d50b7808242da8e1c0d500d947062ab85ac8e8b155c3a2806ca37f04341e391bd8c1a069a8ddc0f701f635223a2c745023d) (q (ReplayFast.packedGroup 6 0x1bf29d8c30f0a421a4a947c25906560d228c0c3d7066a0fec1e7478f88a2110c3c748c18cce190a456c04f014117761ec88ad118217749d890bb0bbe0f4c359833b23021354012801f2032031c17c82fd01ca4a3c34951818186135400f844301420bfc8c08268a7630f649d983d90bba4ec41ec88c1098e4cec47491ab07ca4e8c9e193c7932a4f163848970a78704649de93c1158e2cfc19586c913be09d41c9835f20b248a29e0c11917322b9430e93bf87224ed491453bd82321c249ddcabf16624ee69ba93b78c3a4ed693287aaa67b20dc41c87af100e0d2434f855c8bbb22b41ec933d0bba0f649d9d1ab26d14cf645683d90bba0f6499e93b1a3564eaa99ec8c107b2131c8d582b9274623a49d8899502324ecc5cc8ae50c3a0cac1c8933d0ce54ece59f8ac70c3a19cc42487a924520e4c4ef53b18e122cc44b88abf0c3a04649ba92610ce54eae9b18b9aa6f32cd45728b9506560e448a7933da4c20d12964c667248e1904324845104c200b24eac3a113a926d61d189b4a523153c0ce85eaa4d7095c8ce51ab87fe4d4c38385df11d71abc7c845dd8d721b349af90bb078a177493548e98812239e36a870691bb115c7cc48c588921352460c5f7032a4de2456c3d90bea0b8499f887d85c221f49cd88ad07b2102c8d548ad87b24cea43ec2e10bea458435d83d90d520f3494886a3267a066c2f38183217610248d5806300ce4eac2d38083115a4b2447388eb10fa23a446288d911ba186c8ae832b0d8a14d43b28854915b22b438488c0a6774cec38353af8b56261a9d6c5ab16fd4eae00c802304d20bfa948c5f507b23e1419091ad0d4e0be417e85eb0136066c94880c6a35740648d580c6a2af0f748ab475fa2ba1d7c7574817902e452a9d3c0c3274d4ea636986b6a74f06849d2c02909b51ed622187b4a703212441692588f6b17142b342e58b861ed2170c2e105ca4e341f085fd0dfa1a8c9d342e5a71a4e94172938126d14e9617293a50572131c9c093a70d7e1b4c36a93a90e122afc5928b3316620cac29a861d0ce14ea65cd8b8f17322b9429b861d065619c29d3d39b0e0e136c1e2840b089e114422186b7018e1bcc04b852f0a254e969c093a3954a4e863848a7494f72abc3848a7aa73f009c165539d803e09a29cdc02509b54e6634f8342a72f087c063539588a2136a9c9c55d2723201c41b538f89b611442218640a71b0b2c01584daa717115432053898406041c0d0538790c63f1c4008345270b1a7c2ad51d1a3a2156a9c0c6b909b6113c2289380a70700b419e854b0d6d3ee629b8fb922954b4e969855c9f733ee42ac53818d9a1adc1e28706a6ff102c9a9537b8c322e5a40bc81722b9427e35186fc85cb0b041ec832109b600a4172909f250e1abc38342e5879206840fd842c85c30b9417050d5a1aa05fa7b8c02305950ba618f830085cb0ba42fa82e485d30ba404e83e103223dc41655153a2a64dae7de902a9ee3008c11d901906010ba62fa819505cb3dc42f542e185d20b841724671907e212433942e1a6f64dac26385f50bd61a9c3568f8505721bf438382e107ca19c442787c121962bbc38486a116154dae2fa85eb0d4e3e1437e82e114ea1c2455286a18cd642b2172c2e926f617d42f5919915461ac435686a70a6617d415c86fd0e0e0b941f2936b0d414df63848b9a8d432dfc5848b9717260cb436386190d414dee2fa93798bd61a9c8b05377872248a29bac39524514dce1308646a6e314ac3338471097d4dbe41f8848a6db07ec063536b88e2191a9b4cb6926cf1c2458d53638e122cca9b0d00506014d660bd84af02ed0ba69ac936126c614ac174536584820b2a9b1c01d05954d8606182cb004e067a9afc6cd0e0d4d76080812ca6af0ebc0bd42e985d217d4289935926ae0f74170912126b60b2c01390ad025a12b42588178a6b707ec11653598bea0f641e4935285d317d4174809726af4d4c8f082050042031a9aac6bb0df94d4e37e93518d461c1a942c0d72509479e03491e6a237033488d503983da40e27fcc1f11ff104860208120a62f035c29352eb81a64c5a94dc0d925d5485637892148fbb035c3ee508d85364232941d29b2505479602e91e4a69f034c10b51bf841a46fa1fcc30b07f1440e0fa910290530c34414478d860a1e32996c6b326594cae076932aa5b300ec96c529385364a4a93dc1f324f5497635e925ca21707dc885450381ca140a864c0d1219146e610091b8a09f03ec8275131807244c2856c679215943d606890f4857b0c2c15e534d81b621ca438c0d910e14cd62f99334a63b015c98e53198a2a4c629a5c20725ed4b8601c92e09a1b17f468651f181ca47c28ebc5f723ad0bc607282f08a030384280413180b604c2428c0cb10a13e461eb8f90a693081c88e50c1809a43028b4c67b0cf234dc26b84d52682007c05348d589ae13542a084430ad922fe75788d48593135c26a802b089e45a4164484d909a244433d807b00fe19dc45288bf12114d1e39293458ede085a9a1c01f09a94d0637c86f7267f065499ec5eb0d6a0f4a757c07d00fe454a69bc2c500561352691cd371a460a5c7574d37851a0a4469b515b8b8e456a99dc6af07994ce612c82daa66f170c2b35335832a4c6a8adc669259922fe8a8825922b6213a458c3350709227e2da8566909b22fc33b88bd22a2) (ReplayFast.packedGroup 6 0x19ec33c82c90dee252c1ff86f1128623a433b88d912ea26644aa899b12fa25944bb82591b2225ce9158a2292ab1c244aa897285931bdc1649340933323a433b91690cf61be437b84c7133225149a0819503c20ae40899378933319ec4cbc709146925d637b894b07fe1bc433c89432745236627386f712960ffc3788679128623a433b867b098e236408c8975132e266430d82590fe64edc5174999a7822cea4cbc1190e12493430d87f3162925d608c93bd14b628a451d861b277d236633c86770cf61be446c8a7915062aa404284570c361faa4a5c6790cf61be469b933a91b3236451049438d9a4d7c26a9267089e17ac1e386b691b3286c5098457143a197453c925907fe20bc99d883b0572453a350d21f0abd177608c933d23a9139e2ee84e70bea4a4451984e70bea258c4a18a970d421774263894b163a2c8451888d91299252e27389430d4223a42ee894b14862db45b88ad304b2288c3d58835241e27c24a5c5f51296257e36693d4929b41844a6494b898e252c295895e92c7066c20585eb0d5a1c1a4afc94d0e122dba4a6c61b04b219b48c5898092971c2452249438d42139c2fa92910bba131c50a8a8d151618743368849105a250c5198a8892872a2c90789b68d43139c2fa92910bba28cc35049358656046430e86c90cda21243d4883f26ea14d4595491d958e2b0c55e861d0a6a16ac53d46a189ce17d44c28a9711d217744df891d129e250c4cc8975133a258c12c861914461eac41a87970c6218d432e84550d42268248ec5f5130a2a5c47484c7123a253430d866d10921ea4416894b126a096429589809297252c49f494d930a23a44cb895f12e61874364832b0e1219b44cd884926be42ec513883e92970964498ca2312b92476263894b1262253430d866d109220b4907891c937f139c54b88e90bba131c4df8119143e2e4c5538a39167a2b1412c86190d920cac1a487ab0f4a20d438c919d0a6a196c32e8b2910962d02553c11911d217d49d586cd26be42ec1df85eb0a662b8c9bb87ad100e2aaa50fc1190bea23a450f86cd26be42ec1df85eb0a662a9c5a98b3715821874364832b22334dbc3364aa78d9a04644748aa716a7186c336884910062aae2ad85a91f652a9e08c8adf26ee1eac422866d0c3a2e4253dd1d10cd9299e19586c90e31287e08c8a1f14ce186c33688490f524ef451d928f158d299e59d8b3727722b0250fc709278126fe54b88e9168a29ec3358aab14ce287c5538265137e0a24129865f04ea3a725a2c4c714322a7c550861b0cda2ce6424882d241e26ea58bc32b068528ce2fa84710cce28cc320864907b60654565c6b31f292ae61d5919a946711c429586670a26190438686b326e2019c35d84710cce144c32086490d621aac02791188d4314ac3508513061e020c16e497b95ca25ec52b498587b606549e149818c36475431884550cb6144c3498083061e19b43c882dc92db1ea44019385069125662a389478dae05142d0493787561ba2273c5dd098e23a454b8a3312ae24dc2738939130a260c4ac896d1302251c4b5c2590c3a2d4a273c5dd152e255c49b88e9098e25ac55c8a43168a2dc45698b6d16420964042861914461eac41a87970fde18c416e84e70cb64ec255cca9711d2131c55c8b1d14622aec12c832b24ca1eac1a1839313ad2ae647484c716c6290412c92650f562b3c511c32b07220d0a4bdc32b072209641a1496b8bba255c49b8a8692af1e3c26a49378bba28cc54b88e914462ae449b897b128626744b1899912ea115c12c861906560e448c18634926f28cc54b84c7126e25cc49a896b0c362b2a49bc4c711d228cc4ab861b126e24fc565c259249e36424abca33131d24de30d893712ae09645a9495592d64f4c4aa4ab9929228ce2fb82c9267d288e54b85dd098e46ac5118a33162e28e459c8b3d08ae09640428619147b13a492a86349467131c474811917262d3c22b8a55010a13a43f68ae30f524dda513c53315951fce22b80850fe5288e2ee91ab02322a5c47488c5098e4ef45138a23145e115c93287ab100a157c2ae85a90d3e14d4992834904b228ca517c61b157228bc1958259276a0d22511c8e9118a131c51e845724ca1eac402855f0aba16a434f8535264a0d141a4839104b2288a932c61b24c928f630d88e9098e28f412c93b70d721b3426a844f08a21adc336832910924f363d48348a76f2b345a9c32b07224ed41a14acb877e17aa513c4c711d22a5c2ee91ab02322b2c5138085035213540158029003e09ac053812d1a9a29661288a02944f29649db8a2695972d4c9da8aca962719ac1c79236944f289c9bb8a3695972b2c9bb8b12962b2c5455c8a2f0cba4dd412c922ca49b04645608a3716262cdc19586c526ea021430e87a50f5a1c643b293cca357131c9268a80952f0f5c8d54a819502287c5538aab08ae021430c84e90fda20b4401862f0cb6197455792cd109616a47cc8a96a49b131c54f861b14fe115c50c80850fd713a492687ea94f31c245378a77142229e404284570cba13a492a9258a7af013c05353d58b8e3eca9e9c25906560e548c18d90a7a30cac1ca8342a67f17dc1ed933ea4f3113c93c53cf84ae26b23f9c11909d21fb43f988030ece15749e6d15d0a66060c2f553cb8b562dea3c7c02b003e1e3a9e4c0f1064d4f0e2f593b38d4e)))) (q (q (ReplayFast.packedGroup 6 0x48be51886410306185c7d78f62951b0514546521f8cee19228ebc6d315012cde2e78b370ba947160c791c49f73089c0c78fa89eef0d0c1c7920695572e3c5a88b9b09922b9419583db07fe2aac9038601071e173c435ca091036094495d47ef87b64bf47dc88051012201c0c187ef0f5e21ac7bb84e9068a0d0c37180830226093432d81e10dee190a8e8c6d315022a9c30991c5837e3ea259fc4c9107e206c59f8f628b230f6c35d87b5151a0efc0c78590a3572d446c88b8f1ec62e6a8cdc1dd03c203840515183828a4b7a8bed1a1237a1b5451c45918daa0cd44748f9f0c2a164435b51699eee3e5432151598c1a475a1ccca750732298a568c6c50d822b4288cc62304c540ce19586c506bd3f361ca89c69eef1acc31189569ecf0f6c7d64d91971e14dc5b44b9d873e0e844eb4b71873e0e745044b6d94462b0a5a9c065237a2d1659483cc85930b248454b3f8b9e2cde0c18b36967b2ca41e74b378c0223aa594c33b067a00b2590c08123892c5611281e301be05e2569c30d1fe52b2e20b8e8891d723ac5404ac587fe10aa561cae507222cd2560c53915ad2aae1ff8a8126be4cec35f8f77171e2e6c5728b5105722aac5cc4abd87b617ec53d4aab86563d9c29c861d26dd2a9e1ff8fac952f1b0c3628ad6951b0cd420486d513020e32544c3cd1f3e1ada540c3ff0e0d29ee35d922e94f3110c26a4a5d8d760cec31186b6875b0eb43774a438bf604a42e1856e947b08a421649998252266251cc3fb074e22c2519c251068528c63208acb0c9128be29f85b70acd288e1ca839f157d287e35d867d1ed1250e11f82628f6b0cd420483ce88f70ae41dfc33508120f320d9c3bf09ae0efc0d982c912961ed49d543bf85921af42f9847b128611ec16485f30a8217ac33c90bb077e4d7a23dc2c90be61af423d81b32755272633d916092e748ac8ce41b383660b244b984d70f6b17e426d844f0f6925ce0d982c90d7a15042f985eb0d9a250c33c89728ecf09649e741b383661d9c26b497b92f62cd24a7c61d17391d9e164894b274606cc16487670a86136a3b3c1b30ece0b244a586790d7a17e48b08935098e23a45ca89c90cf22cd452b8ae504b2253a4e4c1b30ece0b244a586790d7a17e48b08935098e23a45ca861b1ee615b4089866d10921ea459a937715c91d9e0d984d70ece0b244a593a2930346f41e64957858a0f4a3b3c1b305921d9c4a584d6929b0e541d089c892971af433c85f924bd236619a925c8ecf06cc26b82c90bf219e43b3861b0d7a23a48b08709166228d455f865d04b20cac1ca923a8ecf06cc26b82c90d7a19e42fc9161126a26fa0d9c2c90d7a17cc0d9847ba4be0ffc4a541b3859217cc46c81b30cee1af48b0841d8cee255a0d9c94d154a0b242f9894d11b219dc35e9161266a131c20e81b3132910762f9867708f615042b681130bd61af459f861d12e623a43558ac70cda45bc1958849049a4f320d9c5f308f615042b681130bd6060c2638a571302287c424884f0f521d9c1a5841d0365287e9258b9893030944504494d91b20b242f98541098e253423d856d02261c249d188e9277525ce8ac8706929b0b2446c867712ae19dc4b948d98592260446c93a3143e288c2f985410bd6066c4898a570cf2131c4a64a2385924cd446c8995059215042f98a1f0c36260446c93a3098e295c5a88259010a28f422a9336943f23645ca42e58a820b9246cc98127461c244df88e9146a2cc446c8abe942b48b41a549818cf60b244b9c5f30d7a45823c7c5c30ad11366089917e85c3015c029856c859313645b382c9142a19e4170878f05c213642638b650c3a19b4424882d12e50b861708a1492e72d8c520920f13d5253e4b9898092630cd41ea44d98592287c26c894f11d20b2451186b90d9a136c26b844f08a219e41708f690d6e0ca45518b93166624c43d58b9714aa281c41a920e944f0cac9544a2389b2253c9d54a1f943e24d24a7c2c9129e287e17084d694374964918883692eb115c2ee491d8a6a2de226cc2c9123a24d417084d8926b19dc3c744d9923a19dc164939b09b2255c01580292591247647482c91f1a131c50a867905c2253c48e86b90d9a3da426d844f08a21adc1948935168a25d430d866d10921ea44168931134a0d0c318838f0cb648da4d2c25904ae2692498ca1b125224c250dc11926ee0d141ce89c692eb2b7c5c88b8b16f61b2c30e8537223124d62278974923b0b247c6891d0da6136c22785bd0b39247650d82c9142a0b844a788e92736131c26d8443143e288c4ca81192782247449a8b3e94474ef49e24a1f8cf20f6c2fe937f018e2876297887c9437285416482e12746253e1eb83ff2676253c26d487d8bfa3f32170c67905924e6c1ec887d05c24dfc80c4a158592135a509c7090b562c924f8cb95137f1c245974999844e078a4bac5bf0b3925ae1c9834290fb17f443e495588ae45f2170c87d05c249224a7c02b05891e3e3c784da8fe7009c16244e7873e2772164c4c709ce1bc437b867b0cee19e416488e91286252c1ff87f3151a253c5ba47f38fe6253c5b98ad5148a2dbc4b58b22929f1c245188b1d163e2aec46cc2590cba0cac1ca92a68fe72a3c3848a708593139c33c86770cf61bdc37884c71286252c1ff82c911b2253c819936316ae2e7c3f98a5c929f2a044a748d989ce) (ReplayFast.packedGroup 6 0x4e5a561cac31da60a7c699511f8bfa447a9c2c6d1126d4e062fb85e8a6ff0cb41958ab4a6f7224c330890aa6f304242d14b7196e22cd41d089daa6eb2a944dd83a314e94d4e504827517314cfe04981de95870a641588d2a872f0e645618a6914fa0e5c4e04a2381260bf21ccca2307314cde1f08093063e0bf299ac47f09794cc600c802500c2019c23f84c089e313c437e52cfa59e0d0a954c2b925514c3e0ca85eea553131c339528f84b2095c4d8526388a62ca2927c61b0cd9492e2648b48a48b218c37151d5a3aa1bf28f9c32b247547561ff8687085926a612b89a8a29f492c16e508b8fce1fda7e1d20f249649127dcc3db0816063c1e74a278a7242ba2c8c5370a722d722b6c5fb0ad10b261648591120e257c5ca856d137d23569318f628e0708ec7e146298d3e28ca164c95f0592243c7dc456d87b618a2164c2c90e061abc2b688d5144d3ec68ea8342944f3ec4384908b0ada0b2430d895f144d422e4af83db117618a49d14fb185921c0c357856d1f6223567df88d49f63257c2b68aa51f620b222b6c56d05913ee61ed862927552ce63368abda4c6174a46ac3db154e2af4540456d8e061ad42fd83db032a17bc09485fb0ada078427c88d48e071c0c1ed83ff1f220f340c78fb905891c0e4af93ab05921c0c59c895f0c36422c3848a27946a09647df8709165a4cc45928539144d422e16487031672257c7d8cfbf171e186c5c093310a724a3a7bbc67908de422a5b6d30f16492ce655182c90d7a257c1ed8a1927460ffc7c88f69079a065453f82b915422a6c2648b39229d2d7e4af8aa4967f20b43d4834b0686044c34e924f0ad92a364af93a28e0706541ed83cf0d7a150499a870323e526062da917091e714ac23dc6790a250b262c883db059211ec5c98b63153e23cc5538183032a2e2c546898115bd2a3629b83ff07b61b141958b910c3a20fc59f881b169617442fe86790c024d4a479c2c90b2226fc23dc2c912be16445ca42c987b60b24369915908f623cc5468aa707fe2a040c1818f0c022d7c7bb8a5514322934512861b0a6e1b145b64f779eee243c96f4f778c364b7c45d88ff1196242c12c85370d8a0cac32e8feb23392db61958fb0951b11ec4cb88f308f60b248ac895f07b64eac38493a30c362cb412c8537151a289e55f8b6d0d8a289a4bdd0370a4523ce1ed88f30c5220764af936888f70b248ac86d312be0f6c52b8b8f1b224aa423d8aa71502060c3008aa516be174412c8ae510360cac3d48f7688f7257c5cd861b07b62a9438386011f5a060c2e8881b103a1ea4422897b08f619ba954c95f1736186c16491591b220ffc2048ae5154a25ec19587a50e321b245cc4fb980464b7a5afc3db1519286e9c0924c8e7f0c0c39f4629954e0ffc7dc42c987b64cdc553819513022d7c99f8a9705922dfc5238a9115ae2ddc30d825906560e5429b92a885934cdc4c0933f152e2d7c1ed8aa7032a063c2d5853526ea0b24571937b0c510b2699b83db154e06540c78b5f267e4dd429a85ab13022a5c0c1861b0c52289456e825915c219748ce8a1b22aa20bc22a8ac91f6e17f433c85d10c020b22314c32b072a1c64919862910c20d0c31686e2a6eb14d42d58aa31542197450d915508aa29fc2fe86790c2a0b229a0c65d0cc6281299fc3db266e2a9c0ca898107fe257c5cd8a5717023644572861b0d962a9412c832b0e321e947bb4b5f87b64cdc55381951302257c5b38b6914822d645af8acf0c362a5c29c8a8704b24cf61958395255126061ff83db0daa0e9c4c0533792be4eac9b493a30c364cdc5b6933d0e122a5c51a8b25157e096429a8a26a67b2e0429a928ea66f0f6c3da819526614a3e572928f12f54cc61ed87b5157a23a27b4c6791ed125ae4b587a490ab1b2c1958854a5bf3e9c964ca3d018d4aee2e292cca3ab48ac8ea471d8e3a20ba4c0c335130222c2948c61526bd4a3e365832b215d499619586cb107d16ee36785bb1f6549562dd86eca49f115431a524d8c3619ba8f9d1f312ad492e3cc8838a477096491e5231a6620ada917c61d23a31b2413a8654a38b11bc52151aba4f2136a8cdd2630cd945f603380c6a2f300ac2a85169889a12428aac457143516468ad85909ecf1c245884f3d809e098a5a9c64100ae098a55ec18f0c2919a6334884a955715249d44a31898e11542844a1f9fda1f6a4b5cfb70ba10eb62e383ac926b0cac128896a90d7466c02881e09007491c32047ef86da0f3236fc17322a916462c885f707b629ea2c8c59107b64e8c45d92308db719dc8bc45918b222e3c1ed870911fe48c45964591943e1b6c2c88abd14ae36445558ae50656295c4898abd07b62b0c36f818310d646aa36fc6670cee45a4518833b067a491a36dca1f0b2248ec3f786db0dbe474426483ff07b629ec33384d7245e11e42338b531ece3be495091c48dbf1fbc36f86db2476164450f87091622199c49a84c9075e3cf23f7d23b0b22287c8be85370fde47442648b371036200c97e8455245f0ffc1ed867714f6199c51886410c92188c8e2801904c547461ff83db11da47423f7c5370e120f6c55f8a23162219dc333832b0d8a132491784550fdd48ee1ed93ab121e48c61ff91d194f62a9c8e2c3db238945f63848abd07b623cc5b38b43163629ec1ff917d159e2d94568832b0c3a2cfc29c91d116b1)) (q (ReplayFast.packedGroup 6 0x35ca754c30d04fd391635693ba9bbf193c1364ddb806e10dc27192b31bb3032c03542af855e376c6ec8f1b051a3bb26edcddb054a0a4c7694ddb9d520a6474942af9bb60abc154829d1d21376e6ec828f05423b726ecceb51d3a0a5475f4dd5a8161c1a6e8c5f90add36266c48c2503622f226c4c1af03562f2a6bccd79035e06ac6c44d799af206c47224dc79b8e356a6c3cd871a9d37366b08dd1035a377a6e5cdcb035a37626e3cddb035a37326c3cdc7035a37526bbcd87035635daa38ca0d138209644d8546f84a2094c554546d8092250a866c0cd03624b84866821ca8d70a5c6d15455806a5152a34c2b100e50dce144828506e63f42a33c031010d519607d8132a8c703ec0c4546187be077aa2fc5e524fd51760f488eca8b747d416154598f3a0c5aa2bc3071ff95156151806aa8a70a7c327806ea8a315e42d64489887a146c244544fa14a086aa26c10b02990ee619883b8a8971e84438544980fe01f46ba4e019c0a0d3c70054478fae1cd2a22c67f0c81510e06d8216a8834cbc0a6543f92ba249ca1ec27513214526224849084db4524244800f002a09b2986d30d1fb6191aa1dd42f0bde29e432241db8cf6076aa1cc6f90d2550de08c9228a86b05140bf52a581aa4a94035543380ae1cf413554318a2a14922dbc5b70dcd49563679254a85f1ac493385ee904718140c48757104550b62fc8512a857088c200842ea8530e9c113842e9147186c41a8845114618c2a13c05727d94e063069380a84b19ec92f54238b96395a994c305265150860fd9134a093438482482bc802f1f8c00b541f83820682a0ec05920211e8e06e83190a4a1ff43d1541b806603e40d580d321fb43f40c4541989be25029ffc1f70aee4f9a9cdc51f21b14dee28b857921b14c6e075806121b94b9628d843d090d4a8607c81e7031143ce27190f2a53f07b49a75295820e4d2a3a2c0330e894a360f78132a17307dc85c5217886a243e2ab845a8cb319644878362a36b17cc98d515f83d623b2853c3e5242d3dc612b8fb09227034c098803320ed243e2bd871891f316a448388f8921706541ed83ce920f17ec8af48ff93920b223c7c5fb02521e3a476c0d3214d238e2e18ee891a717ec7cd48cb88ea1b6a449d1b500d500664498019122619ac9cd80190d9a244a441c66b253d006646586d900324b92280c57d1d0d006600c888307ba0c8433d890b0cce241c30c86c126f6243c45d883d0a0122ee4188847233a228e926824d05720be2441c90b0032199c48386190d824dec36c88a3241e20bc41592e50a03238c95086548033242c360937b0db2019c0308883107a218c37185a925ca130c28088a312161b049bd80190046243c162861d0caa4a8494a88d31176098c15d82511d4d140648586c126f6019403180190cf60c841ee890f0c3a19549508403252a1b542168f71071a0be417e86a90a020bca441c90b018200640118847251a220c33d832107ba42b4476890f0c3a19bc33682b909920be417e88ff225e0bcc2fb80a091074a34418937b12160304033806500c2009400c88a3241e241c35d867726e223b405188e32542368c042888307be1bf42fb88ff09a63be4264890ea51b1b6497245c78b8e4b32471c3a72519232e1c783a30736238c94688caa53700e494d47dd8a2e1f721fcc1f107f11e361a9878ca23f027488f530f8bee4c3a7bbc5f91eed45be33e916ea643083499052d9819e4b628dcc0e1237144c60669130a58b19fc9ff51938be6464a895c1eb2255143602d92c48a17143437b850aa82f07a49f34e878fba3dfc42d8013000a3a1aa0ac0491f89504e18f80c6a8230464817540f8e0e503621591dd0851502e20280c6958b0f5c5625409a3420fec16f842c85d3024c17453f9827a0e220c9cb29005a048c0c9854b27f1501e06f80a2a80b18842368640a8071d5c39054018a8215140d353ff8c46097c32153558cee17f49aa53fd83fe07629fdc6231181114e2a48452a7f304fc08853f785960bfa537ca83073a279a4eac9d514dd4fd615d82d89b6f3afc6db82d31e114fce15d93d924c34984337486d8f5e21b43714f07840e076212ac255205536d67838f1905a236d29f8c20d079d230633b88c0a7df0aec1db50c9807a43225a9c6b3047a2d4a925c205034d451615d91529def009c8a24b7996f2492c5c44d439dee350c14b8f22a7db110c01653eb93d609d45b253e98266002c3f253e781ee04ca9f2c32106014f8e069821495832b0456e53e186420b2c17c4aaf955e28829efc44f09a5498e35a86b324c54f761c2816107193f3e1428fcea7b70e341d74b618afa33e248ec4d50bdd16462c8891d16c14a4e0c885ea9a6734cc68f92931d252cae4fd839d165527661d089d8973b2e7453883a3136d4f66128902a9d7b3c6475e82cf1e0d2abe53682bb155d4dd619b93748e67014439953d3841605fa9e7c13d02f14e062a393809a674f3c6995375867200b25b8cb7126e94f3e151828d1a554f3669e8f1b052e3bb29e1c18d0246087c0ec53c18dae152c19c86b683c3078c0f0821f034d4efe0a08178a76f4edc5914fcf8dae3f3a9dec14507054eee35a83849a673b4c9498d32a7730c147f9473780be1cda9dbc9f3073a2a3a9dac70504160e0a8ecd1d905660abc14e8d28a763040c08286b6a737171c3735397844a) (q (ReplayFast.packedGroup 6 0x1b46338c6b0e52145ca5c47338d7205141d38a990e1229ca10ec5a90226005c0bc86b903020ebc08d836100c61a8c353821d0e6606a445a859d0c1a2a6c9c48d8922ae1aec35e83ff281629ac0728097011e061425e847f218e309a399c55712921ae41d781130de61aec37a86bd03c64acc8cf8093013246a43998033176e2eac863847e843b1ae408985a9002e06041d7841106c2155c0bc889d0de61bd4a4c803306ba06a410e81e286bb046c2d48113002e05e41b0889d0d72298c55286c50d762a7c2408181075e018c097838f0dea22d458a814328262a8421682750c320f9432b871b06b9087635d86bd2566467c04c8a852351046e1b085570b52044c00b81790302227437986bb0dea1ae435e8119023652bc1d784110f66078c95991a914b208748cf809301321ccc542c597150a110423f4a858d7631946678c4d176e0bb413481ed193a08e4822829718f51cce03185a90d461bd4353859d0e66319417690dd08591cce20886bb0dea1af4378847f005609a4542841f1d5a0be210ec6bb04ca2eac6208c7118ca034c3998c6b092e319c10e876f0fb929662d481792566060412682030d720ebc0318a590d761d9a52cc6f50de20ba406347678ece296452847b3a95e1ecc00b8361287a04645b58257162952de12b892ea87b0464a5b943d124d52de35c8994a87b16a408981790656060408c812f071e1b143d3943d06c552be08985a9002e06041d38179028a457c1b0500da01a27d28afc6b91f53284c5c047b386c2005c35c81130b5206041d784110236046437986bb0dea1ecc216895d138e2b7c0f18257150a2d761768264950b2eac620915f18c51ece2d481130d7206041d78119071e1eca421c69d06851ece1f286bb07fe25749598183138e2b7c55a825720490d862d48113002e05e40c08063025e0e3c37a86b90d7a2da45ac8a87295a050c0a283af159e0cac36287a706c20f947d447a78f4e1eca38dc71b108527a6069806c802f16a408986f50d72005c1c7817b295e01e44f48145072e434c21549e98d721af44f48b5d07422a12a57c557113a52bc25584b719a152be44e94af00ee005c35d86b90d7a52dca5d8cd119c6126406d8cd916e2145c208821d0eda1dc481087fd29364ae429154bb8d7212942588cc71996145c06d8b71082208743b894b98ffa149aa5bc1a90b5201e403b8113002e0e3c0bd80610dea1ae40d881ab297212c45ec94b7186552e62d4807900ee044c00b838f02f6018444e86f50d722f9461f94b7813e080c5b894130861005e44e85a90d461a9c00b8557295e52dc65c8cd102ba12ac6118ce3282e07a43a6876d288606a445a84990b4552de44e80170aae52bc2d486a30d4e129425884b7195a332c0ae8c170b46505c0f48a910e9a04643b69442925306c449454af98b212c46264017a95a005a5adc6bb0d7a27a45ad82571509005e44e8017113a52bc65c815d1846505ca5ac753102a16b2a57c4b7094a12c4a57815d195a32cc65794b38a2e16b486c94b18fb22032a57c5a90d461af435385a316b1005e35d8c4918b231040ae84b700923024629826900b603dc117823b188a01fc2528c4f09623134020937b086a005aa56c6bb0d7a2d8c4f58257150d52ae0ca9180a593504c964507da0fa4b927f5cfeb0c5d52a604b8300a94f41f403854a58fb21f3aa51c6f30d4e165c7c391a9229217baa50c4f908fd527e27f913ca93b124c24e8cd0a9374b942198443090e145c66d54999786125c5db549783ea4f9aa4accb9092e32b2a49c0d720a1524626e9084a663485c4f680c696e74e5c5b952178d461a9c10081fd0b412dae35d898e93db1a8c353806300ce168a44ec89d123327d435d86b912322e1432f8b8692331aec3318b7a913b24644f6889c925719744954b159376046449349ed8d764d04501489d923216a44f6865b02261ae44e0889d023224bc58a86b9113a1bc483f80c7155b14c434949198b522dac32d89ed0cbe198c08986b90de2485c3498aad123204644cf8b1520ff1bcc37a907ea42f196c4f6865f0cc6044c35d86b90d7a14c42959331155a04644cf80c7162b1a8c3538143043e2c542d04b6b96d61ae435d8b94962b1bcc37a8b1516e74acc10380c696d719844f7c6bb172127b635d86b90d7a27b44f78b6f0cc22daa4f7c6b90d7a197c3318b7293db1aec35c86bd13da27cc32e89ee91e3010490b48b58d7a261c548811916b1220635e88f11102046445a548f8af215dc66b4b3989922ce2a46c32d05760eeaa45c20103f623aaa44c3cb26922a22a43c32b0d9209d41c98a330caa20ac3d2548581260c02801c6bd07c2400aa41c25707265206195923c889f113c2f084daa8ff0ffc214518d8c3613248c6547d85823e2aa3dc67f0c8551e636986130e0d4fc610393f09dbb151c9ef435f84ea0cc41af45078d7641ac283867f23ed34ee76e8d3b1a4d3b7676e829705223ad276ece9d05463b72a3bc05901aa0c0c05f513b847244eaa2cd45505465162a3ad42b080610bc11580c6a8e714fc36b81450b45501e35e85f30df945c637b86fb05f93c6e02294069da3054c8b8471d8a6e186c22b862f09921c72721c5391da135de78d8d77035e390a9ddc67d0c91041608081050bd5227e29f889e9d530d3c75452b38dea1bcc0ee4f1b836235da6b9c1b10356) (ReplayFast.packedGroup 6 0x375c10694b5230605a41cb8c61195a18b44f749f9804e0a1445a83210d764cbc35186a90d722e0c4fc817502be31841c4839693f31aec9978b8318ce009c1428321116a1a3435186b90d7a1a9c25d8c6d210a2e448cf85a3181615e44fc4b83804e0a141908323116a50fc35d86a30d521ae4257817502be16f40b58389296a0e5c6568cb7182632bc316857d170550fe013828506420c8c45a868d0d761af425d9085233e5314a618c7ca33f1ae40a8813d02ba055c083919f072e30bc6248c7717ea06aca1f54c593de1a8c35c86a70b4627e4a608c0d29870a4c50254c1804215f42bc8ce51906031c86e820704620a4c6608829187527e65c3866313f122d645a94bd8d1a2ef245ac8b5064252fc09e8021004e1a8c354828523be0e3245acba9064252fc1a6832301ea22d407f8101174a2e9c0f7901b0ea61ff4a5e54bf8d720ebca5f54bd824652f406d8528a97f0e5c5d954bd8052006c35d86bd09ba11fc0508bb709ca2e8245ac321064652d45d18ba901b62f049a687f90ff61d343b786b916e207b407a8217035622d46178bb3020e304c0bd92ef094632ba45ac6bb265e1ae41d7834d027a04c46058ba5295a05d408c88b5183e52ee2d58aa4a96b008435486a7018e082c1038110a95f13840d88c50a93705041c65499a3fa3f6c17f546b82be0e22a1ec4f311894f3635c83af072e32e290ac02b003e48529cbc0d721c6414463253738e761434998c013090d347e68f8ebf1dda0a4469e4d1fa6620a7c1498d1ea6633a4c1558d2aa53b4a7474e82b31a354a7615382a91a61367e7c58205079933d694e8d9f19ea0a646794d9f853e0ac46cf529d9b5651ac67b51d9a3b22b0c9e65283a5064a7468c4d0396a60992680cd011ce20a7c6894d0185560a4c68a4cff9a0233fc68182971bd937a6086819e99ff37a414c8cfe9a7734ec9cb933126e634ec9cb93311a3927764d989a513b94e5e69d82a505560a4c69453738532346a27ac4f50bb249fa747c61d1d1d4cf6362933c954f0f5c55352278a564b9a6e6c5350b56156a6c0cd811b99466e23a889e9edf13248cd85ce9c7b0c2c38a4de9853e0ac46f44dd38d023dba6e2d2271b89360e6c18e3d035e374a998c29f05620aac74852c9a7b2371e84b93f49b0b06bc6c24d8b9b1636ba6bdcd7b1b8d49966a6862d1ab1485e9668175246d457e0d68216a17714ac37d86f908e2199c2898649203e42b2804c02b00520cfa33ec67d0c813ab633d90ba96e714e42649265109219b25aec5fb16b70f7c53d4b2b87c24b2223ec67f08fa4dca4f6c2ff068b038c050432f865e04541a249e18d762d724ecc0e900c2031a47ec45724b123e6171870c916b005c60f941718a922065d4841b1761108600c939682372cac1cf89d8802f005c440811b084222d244ec39b14c5108608985a9084222741159217018d227690b838f0d720e5c116814501ce05f2210c6b90d4e089c112839716e6251a08dc881113a16a408986a30d4e0d84210817d1972046c25285570b462782440c5a90d721a9c4f6888111f223f2210c361002e16a42108ead242e2d6a756c6bd16b2005c210842722bd22d600b8ead044e22d2756d15f13c110862108017272e22d2542c5e51ef1278635e8b588843005c0b78361113a16a435186a70b4616842109499174a155c3828bb5296a525a210c5a906c21a9c35185a31d5a127424b85a1002e485c01993db00da1c7c3c38749287a10841a6900906da451c54286f10de6144c35e8c1d181a305c5e382970aae13944f05009802e1a8c35486f5071a47f41428fdb228e41c41e68027045e08940cf9009292e303c6058bc7180e0b4c15e5009982a30c407b928c8843005c35c83af051210442109331201150f660894970e0a326a9edc0d701aa328a998c71f0e4e1d243d09497183a303460880d7052e0c1418e5009993631e406a829720120c14863c79d06393ab600b816f06c2227435c8bc3184632a401980f701aa3ab25adc0ed16b53ab6036871f0e92525c09a8cc5069a10841d74b5b8d461aa435c91df084e41c49ed4a8581ee04d213ec231052209f21b0c01706c208ac11385a9266222d21b0c01702b2055c5d9889d19721aec1b081451d5a12a4656855716b62a1463080cb01aa09945ea82ed19313ab635e8361028a005c0ac8157176600cc44e8cb301ae01b438f87290fb21ff4756855716b13ab66598cad292a32bca4d851725ca14946588b1589ba13521b0c01702b2055c5d98033113a32e40fe86bb0d7a0d840a6932f18c22d6c2ab8cad292a12a48428caf1966137428b80d7238e01b21b0c361002e08942d49330950b005c0ac8157176600cc0368a598e4a1ece40985ac86c3005c0ac8157176600cc44e81fd045a03240778cb300da1c9439488130ffa16b42ab9495195e0d7628b8526843b2dbc12b89f2823705f465684b11971005e08d85a90226005c0bc821d028a2a4210ec5a90226005c0bc86b903020ebc1b0811b043a1ecc35e855700c6227437986bb0dea2964a4c835d03c64acc8cf809913762a4410182a3091e504c23f8c9c94b316a408980170d7206041d7811b043a1ecc35186a71522167438291568f671aec399c9bb153e094c50c421d82360d842ab81130b52005c0c08179113a1aec399821d04ca2eac6208c7118ca00cc06984970952))))) (q (q (q (ReplayFast.packedGroup 6 0x13545ee52b9a9ae43f482f82df242a202c09d86bd06460c8416692b929c2139442f81a91c9a2fe40d7935b1865538606b9208a573035c35d86bd00ae4ae2a6bd0fd20be0b7c90a86bb0d7a0b34a6b805708fe13742958bdf29bb032c90454d7a1fa536c16680cb241243f4a6b94db8d1a2f7aa6bc4dd21fa417c16f921519b7135466d84e30d1a332a66dc68d19b5417e82f90fd179a032c19082cd10be06a490484dd10161aec35e832309c213946348c65088611fc02a8bed035e4d6c61350fda1fa536ca6b82ed05c6317403f880b064653740d481bd0396309c5f6803301f2019c02c91dd00da451c84191df18de1c7c0f28c0b18c614643a487550fca061c1f6901aa9bb43f403394db29ae0bb41718c5d00fe202c02c813b0d7a537c5f6803329ba00748ee8285228e31bc62d806d03ca14641848fe0a9bb0c8c05090fd00ce536ca6b82ed101604eca6e851923ba31ba87ed4db0a42535c176880b00d204ec1918c670d1643f425f54df809a04b287ec51705da1aec35e8051294231a4a6e847f227a00940d481bd039647746138bed18de03e401985cb03e643f2a6ec6bd09ba0274292812d0ff22fb439191b0a943014435d86bd2941536e176905ea9af0bb406b905f8d1a31aa405c3211016034c0658c41206a2f2a405c80b0d1a1aec35e8321059a417c6358ccb206a0b7c02b8bdf242a4ae695c9208a0bf202c346813b0d7a0b3482f94d729b631345ec885f035206c47268bf8a9b70b7c90a86f30d761af433d82cd00ae11fc26e850f29b648245e554db8d76015c134823900461af416f921508fe137409d82cd29ba39349048bc5006601b439487fd0a4a536c05d8bc909b61724a0d54dd8de61bd416681a903be217c5e794db0ff21c8c039829f0d162f92a6dd34d17c653661039018a9af1af46208c65179a217c0d481b117da533602a812ca0bf202c35d86bd05da3194028905f2943110ca50505f90160bb4632805105c63174620805902761af4634851520be01b4002803317da04b40e081a9184e3fe40f38c6329ae1d740c485cb2999535e3fe934d299b1c14637505f8a2a1ca43fe931690171a3419082cd08aa00dc82f880b05da31ac03687230e521fe4a6694d5a92231a2a66c2ed00da1c7c3aa8c6b05c6317409d86bd0ffa4d3463794cd09ae343404d812d26962fb4613909b0e0a0ed463154cd8b921794a668c26a9a3193c62d54cd83ce1af4036941b0e4a2fb43b7804d025a06a4a21480b859a0c84346905f006e115409d86f30dea1af433d851310162f7c5e682df242a01b439487fd269a2f8ca488bdd09a617242f28bc903be079ca0d8e4d1789524626f9430901704ec16680372922202c6355491806e1af4036885f0e4206a40d8872d1c9a444c5ff505f806e310462990351796202e4059112916b2f9c8988bc68e7b1aec35e801d0e7904ee35d86b906460c8400d80f5265e22d409d80ff020253341d7816502460d3482f8c0b184e31040f7900b01a61d4c7bf87fd0e4a524463590e523f62f3463284ff0141524606986bb0d7a4e5ca488528a0bf04eca668165116a1aec35e905f210a14aca6880d701a6314aa68c6bd0d76417c842852b02761ae419094cd09ba0ebc1a680ff116a03d4a6890e3295a1c7c39487490ffa04d42948c1ca0bf22d419086b9299a0ebc1a6813b0246059408080ff00360c8ca6b94d51866417c60b54d781ae034c0658c53179614ac05054d586421ae4a6683af069a04ec07f88b501ea1aeca6890e30e3e1d24a5681350d16308ca69c2ab0c5a280aa68c3210d7253341d7834d027605b408080ff116a30ec60f905fa0be438aa66c0270d461aa409d80ff06421ae4a668397050a0e22a67c72500e153360109019027603fc0808c2f0d764cbc63088b5004e53241068cb7116a0084013813b01fe1aec9978c61020230bca6491df1892034c60981ef01ea00a4871871f0e924bbc0998caf0ae21242a65c1ef2689532660986a30d520e1c655828718ee0a4411888289927034c83b413b804e324c35486a70276044410286a306421ae445a806903f605dc1d782850719324e01090188ee71ae416680ad01ae034c0658bff18a62f7c0b9815b05c632cc60e8c93072e0d3480d874918d60a9c3b954c7869a02e405681f51fe633041b68c82a98b1ae41d783971969530e06b852720b601b2a60cc6117ea52eea568016916b1a2c45a500da01a52b4605857918cd52b6a6086b9297652b2a60c6bb0d7252b42d58b95296b095c504500d8d76005c548900d17d9467e48c89ef8af215d461048b586420c8c45a8021004e1a8c354828513de4f3409e838d0712308c86e816902ea33a46028ce713f315dc00b49ef804e0a1419186bb265e00a401086a30d4e27bc4fc8c5b0c9e319c24880c70286184c6eb49f993de009c1428321064622d435186a913f22e0c8cf813d02ea0e228cfc321004e0a144f78323116a1a344fc8b8300421aec35186a90d7a12ec842919f071a0e2486e8169287e193c6068c8317de530400b543f983233545fd948f002d2e0e35c83af072e32bc3278c7693f3009c142802900421a8c35486b90d4e124406381431bae0834a5a8207230605a41cb8c1318ee32ac6178231052620a24f7c027050a0c8419188b50d764cbc01480210d461aa435c86a713f2126424880c70286) (ReplayFast.packedGroup 6 0x126401692b308921424892421f80ce2eac60584a302d231b45f680170aee437463740fd8d161aa435282ed05c6092c011813b0d461ae43538321059a1a3407e83af071a087c12d82931756319c0ba93210b46467c636425b8d1a096c5d28baf177a2ee40f4830901b6145c6ef425b8d1a1bcc35186a700c201140b48175264200b425d85a3287e118c221900d0c9e279466e85e9192a1de426489fe843f2f0c64b8c2319c633640b4807f061207a406d85170132301207ec6a30d521ae41c48397279a2e0c63082931395026607b871480471a2c04c80d3043e0c8435c83af01fa0dbc1b6834d074a0b8c011803502760b34871871f0e421d24803877504b63fcc13e80b9052208c47f3825d181e325c32781370c5a323c2b890b51919096e35e8c0d0262402c5f78c290382537a04cc21f06421ae41d780fd06da02641a683a505c6008c01a8c4518860a4486740fd81320c8435c821f075e0d3401180350f1605840b680fd18962fac60481f501ee406c7bf87250d163164155807081fb1a2c5eb821f0d720c843c5816101fa305418581eb01a6008c119807f0d521a8c1d7838d00ca0e9401a82cd1846438c155871f0e4250743c38775057a097480c8c070c5a081c60b8c212942147460d40fd81a6008c5eb82330d521a8c19086b9043e0ebc3c58161071a01940b6834d071e00d416681e917fa2fdc3b9830b17d21a2c60290e305561c7c39087870e921dd481d901b026e096c12e9019076603f4817862b040e1e94601857f0e312ff6069802306421ae410f83af069a00d483b813097af0c8435c821f075e1e2c0b0816d01320d341d282e3004600d46078bf1188a324c098478b81320c8435c821f075e0d341d282e3004601a409d86bd17ae2ff40bc94df035207043c58c2b181e4bac622478b874a01a435c8321043e026401182e3075e2f5c5fe81790d7a04eca6f81c1069a0b341198c2501a61e2a612cc4b18121d6c612478b874a01a435c8321043e026401182e3075e2f5c5fe81790d7a04eca6f81c103520d343c58c1525d630c23c5c02304660e9403486b90642087c04c81790d7a04eca6f81c1075e0d34166878b183e30ec3adc75b20151e2e0118233074a01a404c81790d7a04eca6f81c1006a0b34629878b180d314e0f5802306421ae410f83af069a00d4a569077026d2ff61a6815306e22fac5f88bf717de034c1858ff297af026419086b9043e0ebc034811302f24efc03190188f1301fc71e477384660d34805874b0ea2405c7f482bd0f11026610f86b9064205640b98165075e0d341d282e300460c8c166809918022fc45f394ad04661dcc0d481bd17d2402c8278751076a3fa43c4cbf706da44145f74773a6564d6c0f281ff17d204dc5fb875b8e96405c15e4099843e1ae4190815902e60ebc1a683a505c6008c01a805906460b34a5d8c95183e01fc11980f7298e406c3a590170e1e0264995935b03fe30ec15e8cc0813310cc35d86bd0132027423f8ccd086a10dc66a88c519b9087e5eb83230642087c84186b9072e1a8c3548387071207fc838421f8d7a04ec1d28bd717ca0b8c01186a906460c841668c8b04662fd43b981a9037a087c7c58c2f297603e465a815b0f1232ac15e875b21c11e2635186a9081e41c41c4477397ae0c8c84186bd02760e945eb8be505c6322c011832306421dcc116935b03fe30bc29594c9003a02823b9cbf5182603dc034817d046601fc1268059059a32cc3b9822d26b6079410081ff185e32dc655851906161e2415e4be58396537a5ebcbcb00462f941558bd697cb2f2c62480d300460e941718c8b046600d419182cd00d61c8439287290eea1dbc3fe825d17ca2ff40d48c53038230bc0f3821698a701a40bb80632566080c0634be589ba2f9465694a109fe32c4a188cb297fb44f46568be58c5a2f5e3458cb897970c8440547b78282406208dc6b9295a046c54843a5804600d435c832117ae035c036871f0e920e943db8b7117a9202e35c8b708f6f1ae41d787b7069a2f14405817302c22f2c0988bc690171edc5e294bb17c11ede35c83af069a05b40a9816517c22f1c6298bca874b2f5c06b8023006a01b439287b70e421cb435c8321059a482442f911309ba13840d4880b17ca0e5c153834d19b62ff41a083a50e12270266dc13b0d7a04b400f805509aa3322405c32106460b3442f81a917ae035c011803500da1c84396911324121c7c3a4867b0dea093417f813b0d721af41d7834d10162ff4096816d02a6059402a8c4d199a305c629d4ad03d204da5fec2cd17ae035c90484e109ba008c01a806d0e421cb48898bf914f22ff2405c1a909ba06c40d7880b295e29e4626480b82e6202ca5d8c3a901747840fd880a97cb32b453c8cb097af008c09d86bd059a2f5c629812d003e01545f280cb2412137466d4be58d762f7c5ec869129a62f92629c1a910be536a5ebcbd70d1a2ffa5ebc32306420b343468bd6987315e400b4bd797be217c0d481b1035e314c9ad8c3890171a8c35486b9075e0564838838c8047535c06b90fd20be0b7c90a880b257253840118bd920a21ca43fe85250a32145c5f192e323b9008e95c90fd20be1aec02b826904722f3ca6b802301ae202c191868b17ca420c80c91df053e2f1c0f292c117ad538635d86bd09ba5384a71c05708fd538626e8bd909be)) (q (ReplayFast.packedGroup 6 0x138c6af425d89ca137c6ae413b82763a7c1838ea282770c0c1858eaa8237035c829949081fb51e4125403f80560914460847e8047008c01f80fd1752046c0b2817302b22e8c5df8ba5002e15e42bb8bb91782019c1a0411b8d461aa4190802301fa52fc08d838900c600fc5d481fd2031046e08d803f004603f45d4813b064619ec37a86bd29322f94841817c823703f40118321007e2ea4a5f86a30d52056c1c4838700ca097207ec03f0d720c8407e83af072e312408d81712989046e19086b901fa0e5c1d7803f1892055c609811b17ea018400b8577196e0d06100901881fb046c030803f0d461aa41a0816f02ea05745f58c55181218ac00b8577071a03f462b4341979600fc624806102ae00fc62486a30d5209741c342bf98da302c6338c3917d909760ff90188237018401f86a30d521ae4353832102d2058c0a8816b189231541cb8389070e0afc620811b0b4203f61069018807f008c09d86b90d7a0c8407e834d075e0e5ca5f803f008e05440968c13035207a43468cb301b6510c3b887fd06ba149c2948caf0a2a13744628cb0807f1a3419086b901fa0d341cb83af17ea0b3401f8bd522621cc43b781b1004652fc35d8cb304ba304c0af94c506c25304a21857103ca510212ed1310e621dbc0d881e92885096e28b90ec807f0c8435c80fd069a0e5c1d78bf5004652fc030832305c60bb46458c6100fe08cca5d803f298a057c25a84a3095e304c1a08cb3195e32b402d81e901ee32ac06d8517086a0c2c39c40fd8422008c19082cd01fa0194346825d04b652fc5de8ba501b607a41d2817717460db489980f702622ed45d0874b05c60bb480b8baf175608cc3c482bd0a322e9c80c820717810e9612e802304b62e943468bbd01fa04ec37a867b293207a406d86bd29be07040d49315174d096e12d816b01fa0afc190825b02ea097435c83a5072e0a2c1438c1318c22fd4645822f00b603dc098803f00fe1d2c25184af0e1e32bc21a8cac874b03f415f832104b605d412e80650d461aa41918387068305d425184af097216f41a090dd074a1aec35c8b71182632bc6568cb70afa421a1d2c6b916e232e21a0c6b916e2318215fc049057d097612d80fd00460c84166815f297e05840aa837d17662e8c5da841503d609745d59035057e2e8401792f084bb0d044d982a90d162f0a12dc68d04b6097407e806506420e940a883b300ee0afc40594c087670c843db94c4874b084412d825d01fa04ec35186a90d721af4191832102f6011c09683a505c602740e08f8b07660e1c1cb8c8b185e32ac1da8ab487671a9c14282890e7a019434590dd0976251c12543a58dea19eca4c425d842209740bf425b81fa0844011813b0d761bd435c83210cf60ebc1b8836d04b62e940bc8bb522762eaca4c86bd059a0b8ca6f8baf038208cc3ad8ba684b71a340b480fd06421ae41d78371074a2f9c0f4836d17ee3004032821102761a8c35383230cf62ffc1d985710b42168c09b874b0e9a406480b87570eda081ca218be9035a03ec5e282e3008a096c5f8822f20910e960b486b9064203f41d7836d06e20194166862b183e0e94660813105c60bb43a58753192a31b480b87fd04660af461d868d19be4d34a6c8ce48c5705a419086b9075e0dc400b8571076701dc15f824b20190afe35d827d847209a2125c285043f00ac24840fd80461a8c35486b906420b3407e8bad043e320c12583af02d205741c68bef181a005c8998577179e4c84642424b86421ae45b88c76843f1a8c35486b902ea31dca35839681fb008c19080fd00c6087c125425d80c60c84011824b8f6e52fa10fc0fd00c61ae4190815102ba087c5fa87b7072d087e07e8321064605440af815d00c6008c35c821f072e0504063421f996a084437986f5061e0b34a5d8c61206a0b7c0f18bd5191603340d8913100720afc5b5872f0ef63f9c939865f24623c3207ec321059a03f4125821f04ba05d41d9913302d609f21d9c6a30d521ae41c48397182509f635186a90d7205d41c4839717e9097635186a90d7205d41c4839717a9087e125821f01fa04ec19082cd04ba1a341d9827d0c562f6c60c913317f518ae06d835d0ff21fdc3a6872d116a15fe0f484638af204da1d9c6a30d521ae435e8169008e0e24096839703522f546098caf196607a47c1911a84bb1a8c35494c5074a05a41c4424b843e03f401186a30d520c8416694bf174a2ee45d0838903d203348998ba302da2efc2bc81370ea61ff41ae94bc843f03f401186a30d521ae41918321059a019c10f83af071a09745d28ba122662e8c0b6868b177e1a9c5e190dd128e092c5e0425d8d521a8c19086b901fa087c1d7838d02d205d424f82cd074a084437986f503c61ae435e827d04ba2f1c5f381b1002e25fc2d5899484bb036c25280670d4e0c8c166901921ba08144a3825c874b2f8460f9133180109f65ef8bff2266307212ec21104ba03dc8998d8920722f8a12ecc051806092e2bb8918843f008c37986a30d521ae4190867b07120e5ca5f8bd5093e12646598513195a139456440fd84221a8c35486b906420bb434580fd043e0e241cb93cd18c20a4c4e3421f8d521a9417682e304961a8c35c8321075e0e3433d832300460bb410f806705c604ec3469019040a096c5d28baf17862e9c149877684b7019c379804502d2) (q (ReplayFast.packedGroup 6 0x105686e80c71ac608142be8d4900fa33e41f7c305192908c625a82311abd0d4625c8d648463017c1a78d4b03d2145c06d82311a9e0d4420a83ef08461d34231cbe10ee9108e1a78d4b03d2017c09b901b0afa002c8dd8d63017e081c1838d5301d241c21f7c34f1a96036c0f4876f043508c61a88231051e0c3413c877d0ef63dfc80a800b20350d3e0b787e11aca0d3c6ad83ef02e235844f28d571aaa1b8421181571a8e15e41a889cd24aa2712211c7e11aca05c46b0834f1ab6120c6af84ab1ab227946ab8061069a1edc0fa857908c61d4c3f1939b226e358a1f7c1390fc235940b78d5505520e2e7ed8d4c869f04e411ac9af050904e66a781391aa626ac6a880e700c205bc6aa83ef018d04e60b88d4f069e04e42138423071504e61a7834d1ac201848ee8d6301ce3ed416689ab23be27648418d511aae07ec6a382351a9215dc09c434f9ac201843f091dd1ac6055c6a38577069e3ed416689ab23be27646a88d5703f608d41ac81391a910d3e6b08d65084e1bbc2118d551aae0d3c14e86e113991f862528d5b17061a2c6a987e10f6d32563458d5293cb018407391b287df0c0c0f2820103fe07ec0fe8d631aae35246a38413076a0d448dd83ef0f8a1d344f249ab81ce01848d98d57018e420c18681e5040207ec6a38d6306b246ec4f287510f923fa464a8d4d02de355464b89ab1aa5325e16f82231f6932561188279051a0a4c649cd53191f1a2c6b249e5a2162792646c4170435322e1da818a98a707d402d835918a64054813877b00220a02629c00b001a4312622c1e903d630e66a3837d1aad1dce2be8bc6857b03a467580ed1a9603c46af80c90ee6353c15e8c3198520a1215ec0c901d233ac0788d5f01da352c3b98d4f1862356c15e8284986303b46a580e919d607a402c80f11abe0324743857d21c6358c3918be10eb50af606480e919d603c46af80ed1a961dcc6a7802b03d22f142488571057a438c6b1871f10421822614cbc50a2a145c28c8d5d1ab6358c15e91488ee701fc0f4830905223fdc96085190ee530963a4828b069a0df409b8d4697fb01e407945a58a3216922efc0c91abe03ac24e8ceb28d235921f9c7f90fea1d349f442b3869a0ec42048d57082a0fca13ecd63056615d46b0815b1a9607b40b08d55200e26cc1a68059019209f46ab837d1a9e0a6c03987290ffa177c3f2800d04f1177e06180c117d24d346af427d83da1f0c4d9813d069a016406480c3082a2ff45ed87e51aa60c346a785df1aba086c5f1876d04fa428a5fec07d016a000c6a483ef11da2fc61d889878352067a159cd63028a26cc3ec82b31a96208421fc1ed0c110ace1088365044a056c6b08575130e1f7486c8487102610fc7dd85ac84fb0acc1538d651a9a015c31f827c97c703c46af80c91ab2474c8e3905097b707ac18387e48bbf0df46ab83711aaa0dec1c089b3027a0504031834d178a031c0648bdb1ac2056c6a58be30bbe35425f1c41503d601fc18580bf1ffe1f1c0d490a107de35241d8819e8bbf09048d585df25112f8603f830b20292f6e06480691aaa16a40c080ed1aa60c1c1568413218e2f2a4d9c14100c626cc5f180c6936705144d98be11abd26ce5ed8ceb028a05040318bc50936356c28f851b1ac635744d986151a9e1b542f0837b0d6e031c297926697b7057c5ed49b380d202ec05e852102820d345f28d5717e2352c4d981611aaa10541fb87c50e461dec8204bf180c60d940634be9860a41d46a94be58a3e2f1a5edc15717ca357c5ed8d57093e22d46ad4be5828a2f825f1c14517c601e44d94be386ca2f8628b85151ab62f7e8a48d5c936705145e2818106ea0dac1b78d5717b6357c28b89b297b7352c5ed80f101d6354c6758181082e0dc41d38d4f052e276a5edc14121a12f5e24f8d5a979f11148d74bcb80ca2f14a2a806b1a9a00bc11c8037005a11146ac4bc78e0a358a5d7c03516d526be11c8d4d135e2c8e07e9070935f09141208d51049a03a46a982f7059e129424c8d650c8a499415289ae916b147c45a8d629357104c1fb47e19356353c0b884b11ac235645918305052a0d4c25b8d5f26f61f7c3f08f7f1fd204d40088278974f1f8c86c49ab861e039c030848123fa0a141448fdb02e2354419b8d4d05ee35840b78157059e35546a382a10af226ac2cf90dd22d52e0e3db857913c92dae06b806a964705bc6aa448381ce018428b805f174e003c5b58b830906031c0f281ff1aae4c246a9816f164635543a986e1102a16c25c1c517170612325d3c51716d6121c5c1c5790f6d2dae28b87df20423dfc3fc8b2313fe354a591c0e700c205bc8ee91df1aaa031c8418d631aae07ec6a391bb06a242e24ffc0dd0a4d27960b88d608bbf177c16589c905890c66167828d0631272e7ee8d4c936745a46ad4977a01635224a3c34d0a7b35448d38d4884ff09fc29e90070006443248cc4ed14f122d628b931b1abd1ede0ab8d468f1717947c6478780e633aa3bcd06f1a8d1dde1458d508eeb47f46a8473d8e7a07b40f587739ac61d6e3828d568e7b05646a54739a2da40b2352c3e10126078a07ec0fd081a0a222cacd771b91163e2c585850d6d0af62c785951fa104e615e9031027118ae1ec8d9e87672ec420b8bb4874b2c8c4bb811914f90e1e2fb929286c314e47b74341a3a637ca12ec25d1bea) (ReplayFast.packedGroup 6 0x9b46a580b51aae0824102820d1a8e46ec6b181391ac215dc09984150ea504e61f78ceb018a128c6ad40b5848a357c17d813907de33ac05a80fd1a9e01740f2830d0502351c10585a51ac50a0607e8d4f00ba09146af82fb016a079418690150ef60d6414080110e2902d61228d5f05f603146ad80fd1a9e01f405a8d49040608141038d471aae358c6298577094635821f7c2451abe0bec07e8d4f07de01f4001800b1a92080c1028d471aae41dc88a43ef84da352c1228d5f05f603f46a783ef1aca0a7c6ef8d6300e6191639484158ffa4d321f7c0fd1a9e0fbc0628d5b092e35641228d5f05f603f46a7805d03ca4054391905086a3414424b8d5884db09146af82fb01fa353c0f281fd03f607fc1368d4685f7035c06d8976827303146ad82fb19d6129424c8d651ab204e40628d5b048a357c07e8d4f00ba07941a891490ae2105405f87e5104e1fd429184dd1f1e172430786051ac510560628d5b089203f46a7830d1aae081410691ea86a309146af80fd1a9e01740f28d5d04ba10dc29187f90fea1f4c3f2941906120c146a68d511aa60b7e11d82df05890bee17d80fd1a9e0c3413b82731aae08c432242fb818a356c07e8d4f05f635841a88d59092e359414f8e3d000637221a8c0fd1a9e01740f2803720a2372438f82750e921f9403e800b1a92406c1018d4685f703146ad80fd1a9e079425084951aca356414f8037283a04e6040807d1aba35248a4820528f103161228d5f01fa353c02e81e5018a351c1048203041607f46ab8d491ac6352c186807d01b61692062c2451abe145c07e8d4f03ca04e46a580db018a15f46b1820d040e09b66ab8d4923760c341ac8d9e818b03141228d5f04da355c1068d630a2e079417d848c818b09b46ab82451abe04e46a5851701b603f46a780c3018a193c20a8d6484db09146af81391a96145c06d8e8719d609b46b080fd1a9e0c34629864f06a104e61228d5f0a2e03f46a7813903f608040ff8ceb1a92358c6ab80d70afa21ba136c2451abe145c07e8d4f0af209b46a5813903f607fc6758d491aae035c437426d848a357c06d86e10ee9091607e8d4f048a33ac1a78d4b105235943c0829d1aaa05d40ae8d61093e09b46a38d5b0fbe3dfc3ba4781848a33ac1a78d4b1d3e35846fa87530f02351c5eb877581fa353c2bf87751b111e061228ceb02ba1e044148d65048a33ac07e8d4f1aaa3a8c6a382091aae27dc7544ea39d3e0914675834f025e05ea74fc245096a33aa3c0c7811beb1f8c136c8291aca091467580fd1a9e12d424f84ab1ac2356c6ac864f264e15d42bc826d1ac5324e1ac931e93ef193c5eb4829848a12dc675426d8416351a122c2451aca09b46ab81ff041208141068d4b1a8e46ec6b180d3095212746ac8d5b006e41dc977426d848a359413688291a8e07f46a580d301fa353c0f28297082e086c4148d4703fa352c06982031a9201f41058d6301fa353c186805d03ca1da43f2851f13ee356a414c0fd1a9e09146b28829052e09b2414c0fd1a9e09146b281e525820354136c6911aa5091607e8d4f053e09b40698d4b03fa07ec0ff8d471a92355c1ac824510523dfc00394ce84db324c07e8d4f053e07946fa8d5b0c9e09b41868d5704621dd271ec0fd1a9e0a7c6ef8d6300e61c7c391874923ca355c10482051a8e35242bb91bb251937d607e8d4f053e324c2498d59006e37241828c949b9303f46a7805d03ca404403e8d49040608146e44df3a3ea0b2a649c0fd1a9e0a7c0588ddf1ac6147c6ad8c9320f1377e07e8d4f03ca082c1068d472582355a6e4c7791aad36261ac8d5699271d2405880fd1a9e07946498d5713ee358c10592c11a8d324e0ff8209040a08346a58d472376358c42d851d0ae22f7a4fbc0b1017a03f46a781e50c0214746ae844922921de410191ea935f036406a89779a960d3c675477583ca0824102820d1a8e46ec9768d62848b07f40fd82448c8b0824102824592ee351a07ecdc901f908d601a838a84633dfc392807281fb0a146a380fd048a08e43ba8289069a08d40ba8df30b7a12bc1188d650c8a49944fb47758eea26bc6a34775850a352c0ff8d5703f6352407e824304821dd24d7cceb01fa034c1428239048235346a8803500d61c7c39387490f4226bc6ab8d892122324a4d7c1e5040a26bc8dd8132846335542518d5b0afa358c1068d5704620e2a11ac235069e05ec6b08d4701fa356c2bc8ddf0b3e27d26efc28906d20db407e91fd040e35246ab87759aa20f541da89ce81fb03f46e48d4681fb03f46ef42a9840e1c1a07ec34f1a963f6c1448d4d069a37cc6b282a9054a35546a981751ac203f46ad87750d1a357a6f9c34f1a9612e425884a5096e35846ac8d5b1abe15fc7c0937a9bbf33ac7ed8d4d05560a8c6494dc982820a226cfc07d0e2936266758d8905560e2a6c4cd89069a0a226c4cceb01a607947ed8d4d006a41940358d490e3e1c8410387490fa2358c09b901b0ae215f42bb80131ab6358424a9149093635646ae94191abd35de3a4897699f33f746a69459059e1dda66dd4551a99325e145807f1aa132563468d529707035ca0e49af8ae200ac24887731ab526ae18182bd1aa51f86104814c8f6f0c1c6a980f120e11df60b084c28eeb036c2bf86e186ba1ff43a944cf86e23f72241c0ed2105108e28a8437099d)))) (q (q (ReplayFast.packedGroup 6 0x1cec6a783050b9a33ac14b89af016a145c06380631a8e1de443b87508ef307d46ab877583ee2f1a3adc5db03411d4602c905480cb01946a9406780ce0fe208dc03702351cee05a90708c172f843bd927286b70a2c7ee82fe80cb323c2e68ceb00ca0d6c6a7406580ca02d4327917d1ab501962e68ceb07f201946a7829f1131177e3c385cd80f201841fcc0b5018d0fbe28b81e90af20fbc007937287e7067c6a443ef83d215e407e435b816a0af48384351854e0e2a15ec2891fb6353401a80ed1a9603c46af8059019231141a88d55054e01ac391828523fa30a46a88be1057a30e21a8c34d06e20db46a382351aad0d3e0648b150a490bee14b89af21450ace3ad8d4703ea1de213fc1eb191909163448d64827307b48f44135816a019c28e8d5d20c2231205fc05d1ac6147c6ad849b025e05e202ecd4b19d602fc02e8c94817f02d483a80be80bb019402e8d4e817f352c6758d53016a031c02e8d4f0e0a0acc6ab841719d602c405e8cf880bb4b6c3ad4021805202fc6ad80211a92017428f851b1ac63574062c5e509b50176437805d1a8e04d46b18139018a355c09a8bc6818b01746a387b71a9e1dd407a8359018a1c5209ac05d1a8e07dc05f8d5b0afa1dd407a886f0e7603160108d490052009c03f80811aa23574165819d09b5008609a87b71a9e01746a381ef00fa02fc6ad877501ea008405a886f018e03c46af851716c21c540628d62826b02fc6ad805d1a8e354c09a87b71a9e0d646ab87051ac615f44d781ef0eea01f402d82450e821f2c014860b0b92172c26d8d5c848b01746a387b71a9e04d41ac8d57017e2f946ad41359aa61edc6a780bf1ab601746a38021016a04d46ab82450a2e22d4063836519d621646a542459aa604d46ab89af00ba351c0f7807d017e356c3ba80f50ee6409a09ac9af0f6e353c09a80bf1ab601746a38021016a145c0638d5f01d60d9467592db1a9504d602e8d4700fa07bc07a87750e29042e1438d4e818b0d643ad40bf80ba351c07a8029092215c409a8d5f093e33ac05f80bb016204cc7fa80c4817f04d46af849f19d601746a38021016a042c6b181f7105202fa085c1351abe042c02e8d47004202d41228d5321be03c46ab907106b2353a122c1351abe127c675805d1a8e00844d780bf03d207d46a58d5706ca437209ac05d1a8e0d446b18135027307d43ad41358052124402e813919d60bec2b88d470eea03d409980bf16423dfc6ae8725026a41440398d4f1ab20a7c13f4139805212442b8805d1a8e03d41a784991a9635640f481330ea61ff409c824486a30bec01484910ae201746a3805b0eea07dc28c80bf19d60d3c6a583f3269902fe01484910ae201746a3877501ea04cc05f873a8217042c3db8d4e84ff125c6b240c58926031209ac05d004e14646b1828706721e2c227811082170d4467581351efe1c943a88fe90eea0d6c13f8d530162042a1a8c1350ea61ff424f84991abe35641f7824484ff1dd413f829f06a2359213fc27f00d50d6e14b850d04ff001c13c41358052124402e8d4701ea15c409a41b9853e09fa085c05d1a8e1dd407a8021016a031c4ec80c901da33ac6a581e920361c5405fcf7f000641b202ec029020e042c01080b5018e1f146a789f7019206e46ab805d1a9201f43ba87051ac607cc05f882706b62f5c6ae435b83e6172c3034355816a0a6414f8d5313b233aa0dcc5df201e041c6a481f107ca042407a8029004e06e46ae87c909b635442e48c8a837300a45f4886f020e35243ba81f10f8a353c02e81090216008405a80c713ee177c3e3900f07ca03d40138bc50f92354437f83b51ff20fe435b818b07ea0d6c1aa86170b9a20fc3b1841903712fa60838d490052042408585df201e0f9407a80271ac62f5c6ae927b076a1f246a84bd789b613542fa85ea93ef27dc6b1851f0a3a356c6ae91eb092127de3cf8d5b0a2e357c4fb851b1ab927de29784d48f3f165c24845df90de041c6a481f10f8a353c02e807d0eea008405a8725017e031c2ef8d630f3e145c28a8d5b1aba261e2cb91488f3f1dd43e28d4f10de008405a80c70f3e357c1b2907501d6352c6a98ceb082e0a5c18e49778dfe1ada2efc5190a3e357c6ad80f10bbe354a437c021016a20a606480c68f930b2c94382c48f8b04f401382868eeb1dd43dbc02705091e0694391bd07a91dd60108027016a353c18283091aa6354480c82c488c702d45f4441b99d6106c6b2849708c6356220dc2fb0836438c0398d4d053e3f6c6a7441b8a320bec38f872910421ff420d85228b4b416c4ff446385f6414439487fd048a112424885710a320bec828871f0e5220843fe8875083713747c785c90c050fde0f685a48567352c0f4834d0192354c05a806901e60acc6aa836d1aae1edc20b83f70f8a1c8c7ed8cda856707a41a680b5055a106c80e87c90566118c118901a88c707a407a80052376261c822423583ea016c17d82350dc21c7c3918749026e15c41258d5b0a2e118a370c2fb00d9143614b931087df0bec09c835d1ab50a0620b945684db148c26e8f8f0b9245242b8860482730bec09c424585f614846ae825d286103f62868486818b41446ac40b581fa353c1228d5f016a14646b1820d1aae082c6a38207237603146ad85151aba0bec88a87530ffa04e629484dd118902d61228d5f03ca) (q (ReplayFast.packedGroup 6 0x33ac0068d4b004a032402e8d4d20ae1ca43fe800b061a355c06084631abe4d345e3405d80160c146a9830905be3542006c00b004a173467580ed1aa60c146a78235001600940768d53060e355c1818d51060a353c05c80151a8e00346ad80650e3e1dcc612400d80160c1c6ab83031aa20c146a780b9004a03242e68ceb00422f14145837706fe45a42b88bcb184a1c7a005c015004a03242e68ceb0016003403383650a3230c46b182b31a9d00360068d530b9a33ac14b805d1a9d019e00585cd001a00940798015017e351a02ec00d1aa6173411a8cea801b002c0068d5b017600546a380250192173467580f101da357c28c8c311ac6353c3828d5725820d546b284a102f1003600a8d47004a173428b851f1abe0d9402e8d6280171734675800b001a353c033828906da0d446aa4067826a002c0068d4f00ce00546a380250192173467580592022001401a87151a9a0d347ee406780fe01f46a88d4907924d92006c00d004a03240378d5300ce1044863800d00c9019e006800b002a351c085877500cd04d600a8d4703ee358c382800a80cf00340338024821700546a3802501921734675807f00fa02cc6a88d4925e61dfa037c00d001600546a380250192173467580ed1a9607a4846877f1aaa0d3420f806f00fe01f429e406f802a351c01280ed1a9607a4033c0c90b9a1d44675400d801600546a38025019217346758059052e0d54148829b1aa635946a68d5501e203b420f8d5f1a9607a403387e5202a1c7c8109051001a356400480050e2a09d442984971ab5019e00a8d47004a03b46a581e900fe01f44a38066801b009406485cd00da33aa005c0151a8e009406485cd19d601646ab81f5001a354c0058d4f06b24b0414f8ff31aca01bc6a6400b801a354c0058d570b9a33ac7ee8d4d006a009400a8d4701e2357c0fa80c900b20a2c6a88be10e461b82006c00b0b9a33ac00682a3052e042c6a682391a9d003601280c90b9a33ac00a8d471aae07d400692c11a9d003600585cd19d6003401a89ca801b00546a38d5703ea17346758059004a0324808800b1aae00546a3807f000600346a881351a9a08ec08581390e3e401c0dc8fdd1a9d06e61ac8278821717346758297021504e601280c90b9a01ac6754135801600546a38d570b9a33ac15181351a9e0d644474135992e002e6ab81351a9e04e40058003069a00546a381f5004a03242e68ceb23f201b209cc34d002a351c0fa80250192173467580590fca40543b4874d027206e211ac2a3071506e600a8d4703ea009406485cd19d6016401080b51abe0d940788d4b1aa6402c20b912b1a922fc49f141398b9a33ac00a8d47069a08d209ac34d002a351c6ab81f5004a03242e68ceb00b24b047f9829f052e35346b28d5300df019c3f287150e3e43ba033c025002a351c06485cd19d601fc0058d5120364c747bf8d590e4a414200ac067028a005401285cd19d604d4012801501da352c03381b91ab6165c6b181ed01e2357c28c85cd19d601bc064805902722814570890d04e21f9209cc025002a03b46a580f11abe019c0dc8d5b0b2e358c03785710192173467580590836357409c827304ee271a0dcc06f0fb2009400a80f11abe019c2b8851706ea1232037c0250b9a33ac00a806f026b0af46a7406f8e3e009400a80f11abe019c2b880c90b9a33ac032829f05220a6c6b28d4d1aaa41446ac931d1aa2125c1848d5b0a2e1cf439b40158b9a33ac6a9806f1a9e0a5c00a871f00cb009406485de802b019c00a8d5b0b2e358c2e68ceb1aa601bc6a782fb0ff201946af851913fd01964108067002a356c2cb8d630ae200940778d4b03da04d430440159aa601bc6a783050b9a33ac14b80670ae2019438f87d9200e06e4388827b002a122a0dcc0670ae2019438f87d925ca357401287290ffa357c28b848708660d3a032c5cd19d6354c032806f80ce05141444067804a03242e68ceb004202d40a681b91aa6019c6a7837d06e20e041bd8d571aaa0c1c20982ad17961c7c39387c30f420c5c1c582cd08260c1c1a682cf1aa2090416183b107e1019e0dc8d5300ce356c01080b5029a26cc1a6802501921734675805904de0a5c182806f0e2203cc112815900e60bec38f900704fa09e400687050daa40546ab88b103e20fca037c1b91aa60c142e68ceb052e019c6ad8021016a05344d98025019201ba0dcc0671ab6008405a814d004a03242e68ceb0372355c1be836f1a9e355414d80730e3e1c1413e41b980ce356c01080b5029a26cc1a6836b1a9e06e41bac64f191d06e601280c90b9a33ac1868ff31a9a03b46a581eb00b2449c0dc8d591aca4c743058d5086d700942e682bd19d5019e01080b5029a26cc01285cd19d6019c0ad849506d603cc5f18bde86d7126c033c021016a053401285cd178a019c1b2836a80cf008405a814d004a17345e280671aa603b41b5c18106ea0dac8b440678b9a33ac2908021016a05344d9802501920c3c07981591aaa0ab42d2807280cb353c14b89af00e5018e01b8b6a804b00940338d5a804b018c05d802480c71cec6a787791abe1c4403283050b9a33ac14b89af00dd0096012806307f11c463278244804b351c3bc8d5f00ca1cec6a783050b9a33ac14b830f016a091432d864f121a4ca438890131aba358c02e9135004a42b426a477980ca) (ReplayFast.packedGroup 6 0x14e40c2883e8b770e7467745b78b8609ba228c3e1132910661f0865d0b76265432e84510b7616dc6e483d907ba2c2c5b8841882f716a40bd44198df616fc20c81131bb110665c78185205e1e943d687b90eca40b420c8fca8b7f2e3c0c28553023250441dc87a515ca3edc3dc86d71b2116de6e4865d07c20f641ee86fb15de25c459a8b310b6e2c6c08c85bf0cd22cba2dfc61913b6095c32f89aa8b6f16dc2df853f145e125c4d74dc98b7637221a7c6fb0df20d3a1dcd3771f7a0ee26c8d02d07ca2e3c6c892189bb326045b44d9f90da40ba32ec65d0e120f742288b2d0df6466c58d85371bbe0f844b881851bb2367c85d8b111c4a40bc3d287ad1f6e1d94403914b241a06da712c3dd1bfb1b645b8465d87ba26fc1ee8d9f1bb2377c32e8709166218644d58df584ae276a32ec65d0e122cc26efc3d907ba1c245774dd98db237261ee93a29b5307fca3c4d7781a235da6cfc3dd07c2367c9e286d902324e8a6cfc3dd0df6044c36c898126d13676689894694bf297c3204d898052007c0964ab18882353252fd16704c21922401d2c51005254e52f895302322ac26bbc4e10a2a1c5a228c3dd07b20f8422843b987ce0ee2228c6fb0c1a4c8c369870708a235da6b1cde91f56067a1aac32d06a93446196923c936b1acc19c880290b3396c7208e551bfa2164688439f873e26d2228c6d70a8e1bec37a860d26461c1c6b1840d0bd21144933819f004e42ec3124d77840a1b824d7c6cf135e3f4a6b2c30d06163b321a4d21d0691358e2a3860d26461b4c38393a9040a37a26b0c6af0d521ad46f94d5f82121f8239bc7370bdd3576092812b005930960f38c249ab703bc8d9437d86720df26acc1e72835355e01b863283730c340dc43ef81b60fba1aec0db06b928f61ef8a3c9aab01fca3b4d5381aa51a2174c3df05d1325e14b8c9699f7146c67d442389be108a4e5c5c31395354628b90d88e070b9c38141db8642076a6a7c0311bb135362dc94729a9715d49cd4d4983564a826a3c3a72855349e2da9176992b19ec64a4d1f8be64592231c1cb08c512360dd848c9a2f01eca244d1584063f92689c0e5293d0186030941499f319ec9f04ceb8cf64fda66dc3dd2811325e18791e6992b0f749f24c8f872a40ca4b1c61112c526162fb898499174b5c9f34c5384ca09a411d9170988b038489e4c3981c24bfa618c5e5056530a60298fc4984b03348af4bf183de519205fc2ed017d2fa6111842e97cb0b44a334be3840a031a3adc207020207143ad4bdf8c0e20843b448058c3219742d5880497af18342f99325118a459247fc5f711fd16de36785b6979719ec8014bc7850a3f6c3118642978b0c945b5c6770cce2ab25b0d005266d2c862fd889e900b20147cc4b1580f2024c0794a15898a42d426149f78a821e3a388c3df0e21272e09584770ad526ce30c91d091bb115c40288dc935f3b442d14805a422201213dc3dd04f5157e08c855e935718c4915885292b301ec02c80cb1c8d183e3078386867f042419f494786020bdc1ec82ca91ab11c436d48b5a3ba1a4a44cc5f90acd21de77b8e4c90df210432a4853865a0d22421c6770c8520fe26488d50cd920a61ff940d15011f2630689588f8f0f5ca3f47c58662215a3dec4810b45149628b85248f6f00f422d944701111e2e12c88311f8e210c31847878756480a3bfc26504d219ec82643f190960eba14ec29d07e11dee7498eb706b238123bcc5171d0d1dde0f482168eeb1a1c37e47738d660ce419b9247256d1d4619692ce8e8f502ca3c80c68e7b11c49dd473b8cba4a9a39bc19f034a081c2f4471b9ace389238ac5130bea136c2854711874e4812372c51f0aea121ca5885ac8dc3103c38346a58fb61c8424380b100d9117e155862d00e24ac422f4633a53e40a44f4462fa8863fbc85b460b81f21d12304c51d2395177e0ef804d03b9173602c930286bf0d7c38d91d0876f19bc3de83b68a7b0f7433d94068a0304040d0448d8202122e0fd81a088c7038420dc04d0141104e13a8d9c87f3095c3318a1487e70ae417e429d9a3e0a7494e43f19a3e4a7414d828f1a4d0dae12b836b06950e2e1c583f11a2e0a4473c43f185460a3468a438b9ce6344c14b8e708703453c31842fb85f61b8a1bfc4571ee10df68c091a107f6041c8fe838c86f719ec190869286ef115c317437587c207721b5d22b0c650d967958f09076a39a21aac25724790d4634082f706021bec1ec938d0a1d0d3e289850f0886136a18bd2d507990bee3608b8c85af13cc26b406780ce36ac6cd82cf1b510af637c84288567081c30a427d8d764aaa13dc321085109e61ef83d7033d09de1968259291a0aec99c81af069109c616b9097068509be2378dd0848b11d42b586b10db508d633f864682731d1c08f41358b562372085c6b30d560e12060c51903f21f9205fc0e3009e028c80f85fd1f3640d205ac101283d01be1ef842c80cf019c78182d31d69019e16a82d11d4d017610293fc804b13cc9a191868043036c87b401580a24fb2006c0d30a01002e006834d00ba353c00a8d47001600947ee8d4d13561dda006c05d1a9e00546a385cd19d6003400580250192008405a806f1aa603cc18183071aa2355c122824128d2019c6bb871e80df01741b58d4e80cf0f248f091a5034e17dc3524065875e1b940bc405d8b9a))) (q (ReplayFast.packedGroup 6 0x48762fa8962932326445508b651b9a2df290cd0170db54856462891909814846384913a8b3f0834104859ea41b014c0164abf8e122afa89cc5c32325441689c91048ce30cc43385209a0621a4a902c32120b144ce89982f88d43046435051f981c20bf28f5d0e122fd47a63408e46a3cf35744c04349865a0d226e6d411023237343d651e58442455a8efc429085647761118fa6952b1b0c3608a94964f431c8c4467d8d861b043848b2688d711ac33e505d881a41728eac0e308350e1636a83a70709474e87691af0cb61dcc88891baa3970f7479651bb8daa2f142019257018e082c1c651b388ea487a8d7c70913b61984598519f8b7a13128bdc67711aa11c438ac6210e29448e3069122a2f3185c9c548038cfe200a8bbd3dd24b53a9e75389ea9b3b4b146ce8648968f16ac5a3517388ea290a8b3c661169945960309017097d44ae23a85c32255457e8a785ab16fa19844fa410b850a042a8a7cb650cc227aa200c3a7080205060a08382a28f048c9e7513b964a16ac58d5137a75e25fa89ad371009e45242855133915a0bf2895c65b280a190435886231d692d4e3598b52a22319dc5e34b5396a6190a886c37b1ab609ea885d0190d2544169208f1b098942462e1917f2122464a87ecd670be143de32d867b201a1a4a273c4e7137943be8fe8fdb05f143b69a08b910cc2280a4ccc3df1331177e11083df0bee06442ef80a328c1183e2a3860ea1c315042f98737020217ba86fc6fb0e6d437611481dca1a3103486350cf8d7a150435b50cb88ee1314023856aa18f14c40634b158842031c8068b14a18b05cc0ad8388a173101c06350b1870a434c1c450a38de21a4a850c5f525ce17a40488d66a0ef0be483b82fca12f008c7fd496b92d640ba848c4651ab9423619c93f89e5b100c796455b8802031a1a4c53502320d242ad5087a6d6432a83fc3e1013a17f40ef507987fe2a0482b8f79040e455c5535077809e09a283ac3350416081c3c0838ca0e71854370507187fe0f5c36a925729124682837cff9116919c615d8670a0db0cac39d48d38d7a234a833d257074e18447d39036a0cb2f2c16441b5836a1752797c6d30c1a1c1a4b5c18512d53cb636a83a720a536c6417883b249936b67978db109c2137c6d64db19e5a13946d85061847e09a2797cdb31e72138c797505f9ef21c1a7f4c3e11fd141661ff8a3d80de28f411080c6a0af18545405055810a26aa00cc01926d935ae00c8d6a9acf00646b34829803220a275ac0191d6930a600c8c289bbf00646ef4d5d803235724d7c019135d200e00c8802936b00644da4d5b8032356a5f1c01917c5414e00c940e916b006445a477380321dca824c01922e51d1e00c8746802b006400a4bcf80322f3a822c019284d2cae00c8b2aa08300648b3503b80324e0a81cc01920fd40de00c94749bab00646ea4b4580322d1281ac019282540ce00c940aa063006489a5029803250820c9c0190325409e00c926287fb00641fe501d80324dd280dc01925bd406600c9060965300645944b3d80322cf280bc019248d404e00c91b2a02300648ee500f8032477a806c01920313ffe00c91469ff3006489b4ff7803243727fac01920e93e9e00c8fa6818f0064063402d803200b27afc0191ebd3fce41e91d09b9b201c6e6471188061c427f7d1110bd925564aa92449f77374c0118fbb200a49227f4c681013a0bfa7f3c4c908ae494a7f2c02722f13f4e1ed8dee9f9718342d04e0786da0a2a234c469113138061e481a28ef7166c24843538ef60d4c7008e069f9310d422d4fc5865a1cea73bc6791c8d378e1eb91d49bc30a345d64cfd9bc233f414b8de285bb021416e4d198be645ea680cd011cee34641488e7e9f7b145c2434fbb87c2027434083009f3702b40364f8b9fea2fc268ec1ed042d0a5614a8d1c9e8b0a8c6974f3784524cfa13bc82f10721ee43cc87af04ed3a1635b83cb28b520a61eb88289c470cc41968a628adf17ec2b742458b8609126eed05906c5371620694789b1f291c2d58a409a7b1384428400d9e8a3cdc28f8f371d0a3d04711800d1a790ef69b291bd077a0c023b3cb9305762c12399c7670e6535c66b88dc49b07360c0d781ad1bb9360e00581ab1b1d35c66c181b1035635c27c1c6f508613dc60ec82c9034d03f62af81190691003e9b9800f01f935f603d80811af93a062f093de9ccf0c5c0d34dab9d0236ac0d68e668f1303dc3c44f2b87b20f3271ac51509c2148c81b808a9c5f01fc03d80811b4d38a671a8e290a3a38ba71ac51f0a3638d2781c5570dc93ad66ae856a9d570ed45784ea983524d2a6b5c6b71acf153c2a6802c8e37359c38d8d6b09ca38c2537ca6f16313a9e2d589f48f1307d43c44ea387ba10c274fc61d1edd3a5672694cd0c8d3a1e1d586d11d2939e6282913c9ce73524a018dc8846308c40994317862e0f52738c07d20cd39a62bb8bf09cb708141e38de89cab3f243714e478d7a42c2713c3ff133f0f5c1e6492b8366347a331c663125624ba331c65f0cc6267a1a9c3531c4d37fe0f681f71bfd38f6025847e9c4b08240fe842b1ff5377e8ee87069bb315e49724dc980664c4a6c8c51f14bd33be03f83032029297e86c8037294d28be67d907325c926be33f866714be4b1492349ab862a094c1c0465d8a1e4c1c28445bb84ae16ec32f89728b7f) (q (ReplayFast.packedGroup 6 0x2bae5c38adb0d8e2baa5c3c6c90d962e1a956c22b018d4aae0a686110be14aa6525808516914a9e9d68b66a4333a9c504521389aa00ac014801f10d7410490c46e18cce1b820f0c1e1242621aa950c5472751417636a905ca4cb007404f4b0d961a2e7a6e5c54b24c935e66bc8dcb00152afe5a8845726d10aa60d182050551201636c870926d227c45928abf100a2cc294ec49f0b454a36295865ca4b3186432a525590ae1422928caf70b562bf2909c0512425491e33c852b08de50b291fc2c5247d0dde22b939306ed48fe1e6820507a543569e990d4961b2c3415d8a5aa427078405180c3034d27b64f682f8929f493c4a7866ca3e7168425085a6a33737cc17b517b889a168a8bcc61d06bd37c6192874685370a6c2ca43418682169a14dcced053626421a0c1550b39097612e83411be145662188d5b0851443681992129e8b44349564e9b8b962dda6d9cb83283a032c6d94d399d3634e469282971d653a6e76d8f451d3544ee182913a9ffb03347fe513b81aa0a5c748c31d0f3a01aa712d255085e05fc71290d4855b0ab4153829b1d2144169288f0c9f9700cc018800a9623034c10d4a0193ce13245004a319062211c92c8a31249d24762a0891d088617ba55fcb1108ae2c6a307d1590c1d2ace8158ab287330e6455f4f3d8a8e1b4c7e548fd8d3615721ccd3630e120e62437c4190cf248c480687f1a952031a274c5b90a7e22621ccc4e907323cf43f8460f8da6183a3f8c399032e44ea3e2c537215d13a638481970f8a21bc8bc917b0b521b148cd8971146a2c6c588808509d22cbc33389db05122cc488282751b4513a630d88fd08ae20bc41b882b0fe213a42648b2d264a12043298b30a3371f144379179032e16a42b8919b227545ee38491790592065c3e28fbf15de2c4458d8a350d8a44ec20e938116622cb430e86718a6e19c28bcc7090733065c36c8399251a2cc44d78667075e276c0138285247d21be384886e962b431c58a486f8d8a065c4ed839b0dc62cc4434861d04ea21ba555c67f0d7637ba210d381118a4c920c9c4190cfe48c48b9826104be1aec8068421018e064c0498621155607641e582fca2e74034a4280c6a2771b644df93a3146a0e5c8f947c58e121f1279ec8d50a564a4c3118f3d22f53fae9238a8690c30f644304857a29212f23e2c6d90f8a0e549d147c58f8a065c94686671fd21b1489d86e310c619dc36c93a31f8e44ec36286d906564da442b943712dd3fa612288cb025604948204955849a48f2430c33b05820f4c315850090af200429a8f9922f2215a3e2d2a10f8a3fac89d8b1b164a14d40cb86c50dc6218c40088611f32115436d8b310c2e299c53a47c59fd6065c362913b0dc6218c423883116362c9459789550a6a186c92c8f0d16221f1422a824d15de3fa41644feb832e04a494e85a9120e15bc8b9853308aa1b144df90650c362bbc1988feaa5430e6c4ed491d8a82247294ec1970d8a1b6494e8863072e1b8a94eca4308aa20c492c9173165d466e0cb8a35164a466c86d85fb0be62c444b88b2d010a132433388cb220a4e546df52938cce1cf22aac55524b14a3694689daa337466c592528d832e29d4a418b2ea513014c133527b84ae2c5a939c6c10dc5457e1a186990dc5284614b915e934b26944ee8253142149967d093a8a1e7184c06344858c3a12143295037874e40da83ac0cb21e5101e2039074a1bb0f7c86e4f3787ba3cda5f2c0cb17c910fe28c843e807f08e401f526381b6149210cc0db04311de60698778a367199c8d94e01840a3802235c62108d535f603e8d7c9abf0f146b0437986f2357a85ec05f2179447e1e4948886bf1b241af489380b2224a80dc3df2035117e01a845e8b9b03542e643f987420fe2879c03d21e5208e0f9882299f30f7467c4bdb81b22f6a010c1ed004100fe00e803e86330c0c18c450781c2141a10cc1ed04311dce33387729fd33fa4954911ea1c31354870525b8816031a2efc0c30bbd468e17691a2a4ab05fc5c687e0a4934de435b514fa29e2b3a923c5ab1521484e346842c95b31b0c3628ad8971b060407f817e832f2e340cb4f6b8a7e3daa8d7c5b522e90c6e20b831aa2bf0c1495246dd8446455a0cbc6dd0cb6065c1bd91ae99d733ac0eb91e4832f065c36e853122be46ba8f2c6b10d661aac088820b04121c1a8afc0c720664792573c6c50d822b9a8a7c5ab15ad065e36e8197018614c487b50fb833643b42f686b527e143b60cd85ee832f1b7487691af018e0f7432d89af14f61b8401484d5033217fa0a4c33d0a9605240cb81109e0f3c1c30a4f6b8b6a1c5471fc6d3018e434c30985a09b0f18749094d85880a0884343806e8dbb1b745c6cb8d21d935ce298822b064a2ff25c6c677225506662a78611033217c236ec6dd235d27f66bd864f1323361c6b98d851c7d1c56a3c80c68dbb43b436e82c916b617dc32d8f6b09ae474c5e28747152e40cc903915f05120b1c38a8661229e26b44fa8a07138e278c4e789fd0a6a1874338c4c90ce11c568e98b07172e2b845298b4d171a0aec26490fb1c311b7632d90ed0cee2f1435d86e10dba2a9c92f85ff0336031a36ed0ed178a1d1c36e87150cc2453c49389f5137637344e7471593222c1a370c6770a561cf423888d5215a407c38a460f8c1e18343705245a7962d8a918c40b28f1) (ReplayFast.packedGroup 6 0xc8417490331479076e0858197026a076c0cb84470579076e0858197026a0b24163855f07be065c2ef85f7018e406c7d382290e0a0f94380843103b6448c2a38421118a169a223c2c911760b2412b844726fe20dc91e8ae3161221b43a885a908aa284a223c25726fe20dc519923d0f562d3c5b38835088d157e26b873314a22d2c5c58b930ece3a920edc2c907be2b6454f81db030643747e08113248a157c6cf8af89177270c4d6923b140d0af60cb82bd1375076e3999025160904d609a8c9503b6100c92b893d22ad076e09a81db192a275415c88bb19d626ec4e189cf0596281c00e861b01420edc070931499d7042c50188bb826a076c15c88bb19d6095c6d88d2099d704d40ed8c9502162754165801d014208ac8ab83e5160a2b7c5c89179172522ee09a8321021619ec1ee8a9f14c62a8c45d8aa093ab0ffc8ab948b1ffd04d64ea8135144e33ac4dd89ad04b2273c1968db699d7495c3008ceb04ae35c46db869d0d3e0cb45798b0920ce3dbc5804db7a4761cec5cb4d7194563f145294ceb954628641298db1057629aa51cc3d7066a20a43f78a3895830e9c75f413593aa04d45608ceb138626b412c873b140933ae12b937f247a3482560c9bb13aa0af650c8a631542483c417882b136504d609a82bd135a09646909481138d0af6553818319f22a5c12b88370f16218c3718ceb057a34847869483105e2b0456e8fb71ec62b22690cae320da2e5a675d2a72906453a41bca252906295209ac9bb15462a9c0c18cf9026a0af450c9225105e3edc53f8a9124362a6a09aca19244a20dc4038a7f152204d454349c386560cb44e149d5821627545138a03153e29443998b4b131e2c1467593d8944f0f5c79649d58216289c0858a510e662d2c4c789d519d71d9c6754a2795ce33e451382bd1a41289e5738a9f17262b7c5c88b8b16f62754195861d144d0af635e83ff07ae17cca038775057a10b40b2817322fd348692286e310c63f1c4ea4cf987fe0f5c3a392311f4e08ac2164ceb810a4262568c61d06c12aae2d58535258d2a2e5df8ca5054631b2539c3a707f609ea4eac733153e2c5c56f444788ae1ccc31b418da01249e2085ca8b088e042c9fd88c10d6626bc1f08a7b22e63ee40c68cea8217487c03384470216065c9fd89d50b52230423c82850d6641040a380c716d603b4074914693ab0b244ea4a13825215ba4eac6d90e124e8c4cb89db16622bbc12886c11ca919f633e86e2936f034471a439f873e27524b7c04d2611111e8d98446900314fc2dc8eb4888f042c6fe844702164d9a223c10b136e284c08589b7032e25bc36186e310c62004223496f8e1229cc34b896e936f019c0a285bd0daa1aec46093fb0d621acc7bd89b706e64af2545c10b1bf926de3598fce851b3a5c1468d208217019c201810a92c346848c091fd12c1042e03383a711824fec0854999a3d645fc8c9844321c1260e2fd899892c34e241c1493d84023ffa49cc60d24ad10a61d384288d430f7c6f743bb88061b54829433186620eea336c69b0cd915661f08aaa80cf019c9fd855907320c840ed9059059515669fd80670ab20e62314cbc50e8d15665e2921f202e47dc9e180c6888f18a47cc4067913a46cc2ac8acf0732019c3508c9480cf15648d9893d27f60a1c0cb89eb00ce260c49c827504a2199c74e4067888e24f42d483992366065c33388c1178a487c35086ab20661c1c38a8f9f018e363c0338db7040e0804128868d25e235c249ed1b30ab22a1a223c93d032e46cc2ac8ad10dc6218c7e393fb073248a408988c1178a487c3558447206611e4383802d018e081c8f2493d832e46cc2ac8ad10dc621a442089b7151648bc55149338cce368a350cbc5227a487a2acc559236624f41cc8bc50e8e453a2acd31d127a4fec1438399032e15641908c95224a1a5c67c891e8d2f04642af4559a63a24f40cb85590c53115490f455f8d2e4e1c37145598ab2218c37186990d821a844b045599f8e20042af8559123e18a4499531d927a298a67ccd331a7205cc67c89f587fe455a49ec93d07324fec1438197129229fc4dd8aa10cce2f1490f8275227a32546d18085143124f63628399032e27d437188631f8e2004a1b88c1178a487c3558455227a4bf464a893d263740cc3838a478c22031a4fac399032e16ac4608bc5243e185c89e8c9520661c544fa8a47290e2df298ac3e522ad49261f2835e9f9b18348eb4b8d896212b40c08b8d299924f649e8935124921b6362886d1269227644e83a11f99227644e89ba8a97152c92453138df60c02924c6d324914c4610380c69b5f0b546d75309859627b23f7d1fd0fdd322e0fb8c8aa43f199c90f5307853e3b6a0a3c6d5028d2e1e5c38a08a6070a1497fcfe51fa14bce06a93b89ad741046b552f18c7205a450a52c195ea132458151438d164b0242bc85722854bb620680c6828f10340a3838ca5d714ac25e52e3818618522d3c1610b4d4b7e37085fe9b2f139426f8d96a5af24bc4f3808513610a3674b8d2d051a34d296ad125187205e2967c5f521ad4b0634480f3018d36c66d88f0ca57318ac0d052b39f3a40ca883c23f220d473e21e91cf19f5468e02791a2a2e719ec8b952b18d0240d48d6809726c13fce11590f29adb0cc46b64a0b8c36187450548bb8c3622ec7f945738ae60d8a5c3c70913b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2694cfcb00d9348689b89949a372ca41ea433f847a0cfa675cceb1a36350414c8d2c9a370ac414b8ef499d73c8469a829f1dad2d1e28f8b4699c71adc11f810d208930fe0698072973b03844564a7781b6149a51bc05f0102146c80a49dd8e6a1ff429249a5934a277453b8251146d15be1478d328adb015c02893f683c317ec8bf856d0ade15140f04b9785920b1a5abc491097d1e4615d93f50f2249325aac25921d12d3e5a1908b26312d36061840e8ddb1b3c3764b4781aa0c14a294b438a2a137c43a492d878e46da492c7490fb215f428f933125dd248e01b806d2926034c73e49219fca08fa278c4ef09e1247e93c84d2923724b449089251236248c70c891e967f0ce47d54ae39dc6147c77543a395c64d64320439d87460e7259dcb9d276d2cde6c18e4b1b0635fc6e74af99ffe0c02571d0eb02ed191e33f862304be191a23ec6b108fa3d7a570d1f922652b766a6848f1ab92b2635c8dd295533e9c81b403f8cee4c3401f828491ab007405344e795062bd45aa8a3f16ae0cb46c3446b8cce1aec2958471252623542358ef70d621aac820806122690e765068aa9073a2cea1d1c4e707460e8453b4a2da032143a1a4ca45149625141a48a2c87771b0c3608b7c852b0eec14a8b7091071bd49a48fd087770e3c20042e58e1a4952156cf6528010a9e172899885430f741dd4295871e220a147c28f055a0a5468d428f85420a3c1538d28955706148164a918df210c213bc25904ed29be7ff82fc91631b544584a65a3ea27b252ac61524ad26ce5a38b428803100c83389b30801289620189b28803495c5128615066e0a142004a25a4ae417430a4a1380a609aa503c4c70cb9269631389a493c309941c049d5a94a3f224e1c223085526f63548dd292bb131c22a9252828310340a048b1881222c249ec3990683065c44e834090fb4e940d34341906e25742fe834123da1aa420fcfbb07fe3ee45954341906e089c41b895d137a10141a080c7012a24f21a0c9bd07fe101441b895d0bfa0f7c20f89c30dfa3db484f8cb9206602547ce80e901e22f54659887d0a1e12b45d983df035240e408090f5292a069c2f283411c49270e41b895d0bfa0f7c37890d6937b20dc4ae85fd07be10440d4842d137a025433c86fd213e1c1c34580c7051231646438cc50d1a082c1038ce3184630fc06d908e937b20dc1ef895d085a17f4982946102460b2433c909f0e0e081c7fa81a70bca143a4d6cc2912df00ac9ce495d906e189c09a8857064228f482c84050cf62d84063485784ca04d241bc89d0aa91c6638688568aab0e640cb83770aaa1af42fc91ed0aaa0ddc4a589ac8c6f115450d4555906e1c644b786370aaa2b3c4da832b12a915564ae855513c118de4b78719106e298c4da824d1e1a20bc4158636936b275464a496f906e25bc4da8acf065648ec52049b592ba15544de495d8c3626d44ae496f8e3220dc53186c512de33e47f5496f8c4e1b8c43188310e663c3238cc83712de270c4f0948313d6155619586c50c3650dc34b87ab0f4a20d42aa871893c3520c49349c392de20dc4ae8acf0c3626d608c83f9138d25be4d68377106e186c53186c507ba2a1c5358e23155625bc54849ad906e26d44e18a25290626b24e1d37f247526f64ae832b247624fa4dac8370c4e2864535899385761ccc6d8483786ee20dc34089930d7a17e47c24993906e0ddc55189b516ce264c6908697049a21bc95349b5906e2a8c1ee837716ce264c5848dcd16fe25be3a380c3256120de5518a5504b2348239dc7cd20c518de4dd883715410dde313837689b300a40d0437789b20ddc1c0824d0c6e0cac1ca873b169918de1bb8ac884ef09dc78644d994fe0dde0cb8399113a13641c0896f04ca09341bb853d0c6e2b84195923d172d18de39d919d0d3e0cac9bf882f15ba3edc59b84c91a410dde1bb8ae1162e1eac41a863708ae2d921bbc6190e761a7c1958acf02320dda4b7c381049a298c4dd8aa10c32236691c919c89b3065c4a484d912920e04126895d065648f44c944d9872a25721c0c4d90702042c4df480592de4fda26cc4d9070237f22aec4570ab9136626c83811ecd13664da91d30702042c36c89bd066a1b5420488050d7a1c24474840727464f1426c861511b2372c0d0932c89b31af42f98541219e18344e4942f146a060c042878b04b2218c59f867d0ec616a426c81b6900b26f44da91d30702042c36c870911d218049b493ab100a1c743068b2c937b1c244da89bd23a60e049b18aef065a37d491e49bd87024e824dac38107312536543913915350e061c0810b026a25341d08a9e929b042c5018381826a0e3c1c083dd0776253248ec22325590e0609a810b032e25341c083a1071e1b54414891d124e26b44e78277140d0e060cb8733123a26ec5508a1914fe252441786c10c3202144158fd7070126ce9de8fd50509253644e8134927b08ac03c853101e52476399919d140a0e8455048bba24a44f425e486d929a26f41cd8a64906f197c4d947678be624723a8c39324f5150e1c8927a890b1b1c2424447852e111a0a3c339028d11a62a184688bbf0f0c88f45a78cfe36721fbc0db07ed0e1620183848abf41c48c044478a2e4ca21cfc39f14dd108619b89b4817f278405f42bd845610ba0edc169097d04d60cb81350e22065c09a81db0cf6) (ReplayFast.packedGroup 6 0x3b927cfc0c901864b840448cfb1f5527fe304806301be038c6958ed310a23b847cf8d5313fd3e7e031860901be038473d88511dc2038c76987270f4212b48ec8c9790e23f024ffc4ad1dd9214606f8d2b1dc6032401b806d0e3e1ca43fe80871dce1f646a8857101c239ec0718ed30a2e017c06494911dca30c472b807d17b63f02304cc7700c6161c37f9168862345247724105859a023616a901a80c7021c7738eeb0a32041477180631b42023473d80e701da34ac769803107ee3b942708fd7136e0c4494243f781ce34ac01880ed1da6021c773851901920fdc29192850fee15bc3968851059a0b447e843f7810e38047734107829e3842046c07b00be021c77383f7010e3b9c28c8c971a5603a4769830706063b7c76681070ff21fdc81087e70e5a0234772843d09c24b9430484cd0afa395c2e48e1107923452046c0871dce032470092d91d2608ec7c982cb059a0f244ff808c9c03137427284d508863b82083c087020e3b9a64bc1ed010e3b9c28c80c91b6e1fe4412852309ba13842728ee51dc2325c93f4baf8e3e439a136c72301ce3e7a031c1051dc63bac0318eeb1dca02040708e7b01c63b4c02f80871dce09b47128ecc84db038c06f80871dce09b482584239a5615bc5d78e9280c7018c136c7290ffa09b2031c0871dce146406480630a4d09b60438ee70a32041e064852680c7038473d80df1a56021c77380c91f96038c7698c77060e3b7c03184d50e0249e2031c0e31da60c0c76680df1a56021c0318ee6820b021c7738eeb0a32041c2118ee5089204146d080df01c634ac76983031f0a3b343fc84d50e46018e04b84f91f263b842b78062820b3bac08384231dca021c7738519020a1cd43fe8f84820b3bac08384231dca11241368d2b01d2039c7698e7b06063b3426a84dd1f1a4b6497085f51d2637ac082823b241909b62118ee50172021c77385190192439c38f872910421ff41364c978b92181a4ffc1ad1cad108e0438ee70a3227fc3fc87f70e461f4c3f3872d08463b4c07180e91f3e3682211c0871dce0c1c1818edf1d9a108c6d08e011dc2125c64b9025893234aa700d319219217242e581a91c02395a64bcc971a9d108e06f8d2b0846354c7764423810e3b9c32d84971dc200dc26f8063086e108c22e82a31b6127fe0438ee70192148c2708da101c627fc7694107810e3b9c7758519020e368406f80e301c23b4c4ff8d2b1cf6021c77380c91f953e160438ee70192148c26e8f849f9701643fc87f50e460084001806c9f0b3e3c63b926725424522083c0871dce3bac28c80c900f6041c708805b03ee1f943a087f50f96148c26e84e509c23b847728f8f0b9218142bb85a5892a3ba2083c07b010e3b9c775851901923f2c73d80e7090634ac7698059006240e473880c11cae3b7c08385a500d5041e0838d2b00623b4c0438ee70192325c87387210e5a40947c250398062021c77380c90e3e1fd40358523192e40962729001892e3b827ebcd2b00620164769807b010e3b9c28c80c909c226dc2919285059a0b443fa856f1d9a39c406091db1cae0f2476f4fcb80f6021c7738eeb0a323f5c7e580209faf021c77380c90e3e1fd429184e51dc212648728d2a9f97016403c8d2a9f5737ac6edd02d1dc92f960d89001282d057e0af8e1081d74b840b58dea810f032407280eb1b4234ac018806d01de39ec7e787250ede1c84396871f0eaa03ac69580ef1cf603946d080f11da603240438deb03624a6c898821517ca3a4c16684171d9a476c11d8edf0762469484d8e56810f3eac77487210e5a1c7c3ec80eb1a5603946d0803101de39ec0788ed30192030c6ed8fcb1dc6409426e921509523b846a58eeb205a021c8448be5059a3f5a816c1a9035a395c08092f6a04b537496c82cd20370b447ebce931fa33e4c7664fcb9f5603ac24e852d2429376e390872d01d634ac0728da101e23b4c7728fcb1dc6127424991d91dc2138c8948ddb25b20b3416886271d264a247664fcb9f563ba438f87d901d634ac02c80e51b4201ec0778e7b01e23b4c28d92e517b615d47e54fab81de39ec0728da101923f3c7e88deb09363eaa7e8c7250ede06c410b4fcf83da07ac7e5ceeb1f831c1476f4fab9dc61c943b7871f0e9203ac695805901de39ec0728da101e23b4c0648fab0a362b8c7728fc10ae216247088bf10266395c07a934b0e0a06a47e2d0811dbd3f063828c311dbe395c20b90f89f571c7c03d8bdb1dbe1c14775892502aa38427cfd0e71a553e16045808905a206a48f08ecc9edf1fd498b4c05980a1bf27b6c6b91ed13d9680c92e69ebf096476b86309b8f371c8154ed7a45640aa436c295068221b275ac081239d359e8a0928b1acd3a9629985ef0b213a5e1cc8b4115da0f9c5874e7d923a455a725c667218e0dea71ac63511fb201c47e4e2586060fda6c2c8d31b0a406a200c3a7080137769b28d6124ae0b2c163838d041608ec8ab8fff1929373e16491571b9706fca124db78e46439a6cfc96502322b52530c3a114c136761c9839b1531360e4fd8395137135fe2f284d282231ac43598110843f087c1434d7184ca31c452dd47114b651bc9478a2092c30fec1d3896094b72834a378a5a9a830f7c9aa4d2d865609d46ee893484f70d349248d2d04f534d618a8d3384a24b22696c3af0456455a12fc26104be)) (q (ReplayFast.packedGroup 6 0x39ec03080871dce0324003c0e901be3b4c6d090c90e621dbc3828fc48003005469580df1b4203a4769800900060fac73d8061010e3b9c06480c3007606a40d680eb1cae3b940318de90a2a26dc1d883cb0002001c39f8ecc8077005469580df1b42002400183eb1cf601840438ee728861dc43fe846d007611042218ee31dca1384931446d810e3b9c1f58e7b0012000c03094430ed61cb400a8d2b01be36840748ed30192446c044873509c2110c772406183d607a476f83791c2100ee06f8da100121abc35a8c77007600e47498deb0206018200ac3eb00d211b400a817e81d706c407544239ab2395a00ac3eb1cf611b470881e900d2016400480871dce032424a8ee30a2e40e407180511da6108c3918cef1d9a091c39d808100fa3b9472b810d00291cee39d8fc0884701a400480871dce108c13f823d0c7e09a239dc06907d639ec24a8ee32072038c76980871dce145c02c8bdb0e3e12b413f446d80d201641f58e7b000600240438ee70192030c1bc8109029a3b7c19b846d1bd60604019849500da3b8c38f85172072038c00a8ed31dca02045ed446d8012000c0618109029a0cdc1bc8edf07d639ec0438ee700aa49dc80e8ee50102145423681a908ca5332236c1eb010e3b9ca2189770eda3b4c6db80e31b410fae1f58ee120223b4c0618fff1b42039c69580871dce11b426e84e114f23b9239ac009059a0b541688e931d9a08f402b8b29058511b687387210e5a00c400486af0d6a032463b94dd25b2022416682d100c63a4c0d48ecd1cae08f402b90bf058606bc594846d1b1237aa1f5d0111da6030c7ff8da101ce34ac00486af0d6a021c77380c918ee13941f58e5721ea53740d782cd05aa37ac749810300a630a485f84330c4e4ad21f5c0c31ffe36840438ee709ca404476980e71a56018ca6e40f58b921cea031c0090d661abc35a8c77059a0b441f540038012021c773857100063b8407a8d2b29261c7c39287290fb21d243e6876f0ffa354477185971c22018c5f88edf1cae525c0fa810d1bd61cd473d885b891a17242f2873ba6323b9239ad34f168606a49a58ee481eb000c7708571019203a406f80e701ea3b4c6d08e7b1dc6161c2cb8ee91c2207a45f28deb008e1cd439787310e9a20443b78bf10b5a1ddc72b855303524d7239ac0090d5e021c7738c772192444c0d481ad059a0b4472b8ecd0bbe465a07ac0031dc2037c6d0803d010e3b9c27285711aa21f6c3f3872d1f3d000e2b880871dce000c05e80bb0a2e14547718ee5092e165c708849900121acc35786b50192030c63b8d2b01ea39ec7ff90111b423b4c8ec803104624a9407d82cd05a2395c1f5ce851d9903d6695827f0e3e1c943a4876f10b62fc49a780f51d52395a13fcd2b21ce30fc6d080e323b1000e382800280c715c40048bf1237e395a001c57100121acc35786b5010e3b9c63b8edf000636840318e7b01ce40446958ed3060e04dc0f881f51cae38442cb8ee321ce1c7c3ec8fbd25ca10cc7728d7f19c6137482c41379a56016403d80c90fca2eba031cedf0422018c69580e9085e018c69580e91da6105c18381eb0006368403d88e11ff9018e0f580031b4201ec2b8800901920164018944f13d21c7c39287490fca1dbc6b283eb184a4d3c09b8e57035238441e591208007021c77380c901be038c0708d2b1da639ec20b81eb289e000c4bb4009810e3b9c39d8ee30a2e1cd46d080091a56038473d80e31da6018c13f89e900063f044bbc05917b63dba13fc7351b42038473d80e31da6018c06487250ede1c1413f8ede8e771cec77080091a561cd46d080e11cf6038c7698063092e3bb48ec8d530e4e1e8464b473b801234ac39a8da101c239ec0438ee701c63b4c031885112461c94394876f0ffa2d0c7728f8501762c4420b8fc08e6b1cec03187351cf6404476980091a560414a6e475d8a2a3b9239dc4dd12ed1cd60048d2b0062018c0438ee713d21c8439287290e5a1dbc3fe8c251cae1cd4770873b09ba13847e8473b810e3b9c06480c325c202242918deb0a2a376a39ac0091a5600c44f487290ffa1c8439680871dce018c06184e521922d0c9708faa81d740b46f5400980c6021c77380c90186037c0738da11cf6002477084e501d606a40d881ad1bd6395c81685010c133b942e485150e764c62075c0df1b42021c77380091dc213940738e7b0192432439887350ede1ff429180bb2885002600484991dc5002606f8da101ce39ec0758ee900c6021c77386091dc2002426e84e11dca110c93f8d7f0b92395c0d681e70eba35240c48deb01f6414a3aec75d0ffa0d72004c0871dce145c0738e7b01be36840758ee900c6498c3fc87f720421f9c39692e11bd63e7c004848720bb15e4829c1511c213e7e06f8da101ce39ec9708deb0192030c0448f9f035206b42e4872b8a02395a304c0e71cf6037c6d080871dce139493187f920421f4c9bd88f11c2205446f540eb80c6182477189ff1b42414c82e8ee100be021c773851709ca3f040738e7b01d23b4c03d8bdb0e5603aa82ec4af20a727fc6d086091dc634ac82980871dce145c06491c721cd41667698e93084640fc96c505389ba27fc6d08977810e3b9c03184e11dca3a0463b926712ed40e66d08d2b010e3b9c28b80c91b6e1db43fc825b1dc2148c61284dd09c2406e72b8fd1a8be) (q (ReplayFast.packedGroup 6 0x34ac7709193164200dca498f8f08361c847728dad0fa203aa131c5c31dd2021c2a980011dda04a413190db0dda106c6d0826d0502204c39290e71a5612648c9889f0dee44ac13f42818ae216b2136cee7000204a486d841b1b42034477485531dc6130c28b815104da3842131c1290b863ba40438ee70aa600041318ee30976130c28b846f227a05446d08e1101a209b6a2888110ff2149a131c5c30dde3bb40438ee704c609b4770427fa24a3e3c6d68b511696474c1bb426da2923b947bb84df13c6459c5a8426388ca124207ad49309be10dc9518720810f03d477082631dca10dc04385530002170c77481290836368401e84e308b61f3c3eb87d90e52439c695849f02a23b8c6ec8e1084c7238c04380f50b52464c26b40f5923203d210cc68f1da503d604384a90956158c2b2856100aa03d209bd4b10b5d03d677681971dca31dc377868d0d0a476437e8a0f23e2280409281291b421cdc8b092d68183065c5cc40878b860304771846f1dc222648c9849f010e34aa073d0d30e0d021e356853f0d6a039c0438e7a81d710dc22d40e780023de480987068183170c77484dd0aa611bc7708899232610d429f86e51dd618540f2820d040e082c1c18e571c2203ec2bc81330e961d4c3e8881508b224f42d740b997e2395a045d07d21cd021e26e855318ee00dc4f487210fa23f248b48ee280c7058c73d406181a2018a00ac15b1c21002627287b68007138429140018006368406f8d2b01c63b4c0008eeb002a39ec0438ee700c23b3400482e70ade191461f406180b201fc71240098006368406f8d2b00b2038c76980011dd6005473d81ed010e3b9c28c80090d661abc35a80c918ee091c1618e85078a395c76f807d0501000e0008eeb002a39ec0f680871dce146406480610a461fec3b78217011637ac00a8e7b0006030c0d481ad0e5501860438ee709ca0184770408b810e3b9c0008eeb002a39ec28c80c9007206c40608ee100c2018e4bd808880c3000c0438ee709ba138493f8ee4802b0004775800901863ffc0768da11da600546f580610eb2022c16682d100c63b3472b81f3048e0b0c0d780f92165022e030872f01863ffc6d080e71a5600c400180871dce03248898d3d01163b8477284dd24fd01860618fff04da368200ac0c31ffe36840738d2b006203b400180011dd6002435786b5010e3b9c63b8103091a395c0f9801500c208f461484330172476413482630c4e18fc1668ee109ca444ca23845c817300240618fff1b4201ec0738d2b006203b476980871dce000477585191b660c1c1818edf1abe3b32030c0c31ffe36840738d2b006203b476980871dce03242b78e931a9e0b54390872d1a7a022c7008ee4802b03b476980c31ffe36840738d2b010e3b9c02980550ade3a4c7708d4f05aa40fc88940038002002435a80871dce172400180151cae17ac37b86fb0bea01846d081ad035e39ec6f580e701da3b4c05c805300aa15bc74983011dc20b5427289a6817300242e48003002a395c0308da1035e37ac0818001236a06a40964061800200242e48015236a395c00181a901c239ec0d58deb0206537a00ac0030352021c77380011dd6146400480c3021a396c0cf8edf079607e476680151b42037c07180e11a563b4c73d8d55082e1dbc58840158012000c0d48e5b1dbe0434061819f07963b340008eeb03f2021c77385190192005476980e91a5601646db8be0802b002400181a9021a030c0cf83cb1d9a01fc72d8edf1aca000477581f901920c3c16880611a56039c73d8015191901860438ee700023bac28c80090d661abc35a80c918ee01a402c8031170635dc38b856f1dca13946718ee08007018473d80ed01ce000c6d080011dd603ac05c8fd707ee3b92075c0c9010e3b9c0008eeb0a32000c6d080611cf6039c0768ed301ea030477080090c0a15c40758e1106f23b7c183813681eb209c3fd852681d70004775857d0aee169477140c189ca25ec864406180023bac0f680c9042e00560008eeb03da021c773851917bd000e0438ee700023bac28c80090192037c07180e11a563b4c73d80590006005476f842f082e0c1c10c876911ca030200ac1ed06f215c430280078f961dc410b4003810e000477580e11cf6037c69580c91c221ddc3b687690e462494491827f20023b8a000c009010e3b9c00183eb1cf601840008ee1002a34ac49180370e3e1c843aa872d01ea395c00390c911da11b46d0400780064b8c0758da107d639ec07a8e57035637ac00481030002001c89c94de81eb0004770808707d6005469589230e3e1f3400380091dce030c08681a1269603d2075c0011dc2021c1f580151a56248c38f87cd000e39ec0048ee7018606b40758e571dca04340d0803b8b924c6200ac00700020fac73d80090186037c6d08015035a06c472b8deb021a0684023812d02d6464a003c0011dc2002400183eb1cf601840438ee7019206a4003803a8e6b128c771403b8076395c0d480011dc2002400183eb1cf601840438ee71a56248c01b90f50e3e23b46d0875508db038c769841725c63b7c2e48379031203ec708403b83520004770800900060fac73d80610d661abc35a80871dce032463b803b1a56016449190f50e4636840718851012602547698e8524ea3b34772851519dd00ee0d4801580023b84004800307d6) (ReplayFast.packedGroup 6 0x58c73d81e90afe04cc1a680050502137427191251b410a0697287df10261f6c3e880551dc210dc22e85550b61098e2d48e111dca015477080011a5600dc03181070e3e1d245f88e57003205fa083cd2b00e2439c8ec829d203e3682031c0551dc200dc0d490751b42072c0e08e7b1cae3e2c4f440558006021c02a84a70956124c7748d2b1dc6018c7088579020e3b9404592e51b421f7c6898f7f03ab070405c41079a563b8c7748e110af2098c083406380060154043806309da041e221921308fd018e00080630203080c06340639dca021c00184a9029e39ec2498ee3095634ac2538ee91cae018c6898da1011606b42b885751a423bac9c290d480c70004001814f1cf6124c7718ee5095634ac2538ee90352018c075ceeb0416031a031c57501d64a7a001c00300c63bac010c20106f1000e0808ee100423ba47738e7b000612640a88ee31c2215e428b81e9020e1fd41ae41078fb21d2424380130265000e7738e7b01b6018c77581011dc20084695810703aa3684873812702fe1ca410587fd205a3b9428a800283ab036c000841b09ba13e477280810a2a148c3fc872321c63a4c80f8ed31fee25dc76f41079a563b9c73d80db00c63bac0808ee1004206a40938da10382395c0f394430ede1c948718e93020e05fa093c0db0062439c39087250e5a1dbc04491cd184a137480d410781fe06a469580631dd6040477080211dce021c0008c770382075417a8e5703ce510c3b6876b0ee21dbc39187570ffa27a400281890b9216647c38ee309861f74931863f0ae2137438182651242468c83b40639dce049c0d480631c2205446958107050239ea083c063020d0a0694f84150ee1018e09381a91dce14640108ee903ee15dc0318d2b05861d2417781331cf600143194063824e06a477381011dc21264771837700c5049e773851900423ba41408e7b029e384417782c3024d0bbe2bb81f70e92208473486051cae172424642c381ae14643fa852685033b9c01081011dc20a04708821102fe126477189250fea4d32140cee702a2096e695934d030f07b406d87f90ff63f2c391876f21ce01cc8718b111b420c4c749901f1da504060108ee91dce04047758519030e39ec12d8e1102a234aca498d570e5206a43fe82c310e9096e28c8577087e036c41387cb0ff61dc429183570eed061e77381011dd614640108ee9029e38442bb818703ee395c24685c90c0a058c4128d2b0e46524a0c3c1011dd600847748ee7029e38447348f7f0e4a524c093c1631a5504060808e7b02c6021c0108455020239ec0a78e111dce34ac25e828129261c7c3a487cd10b6395c5f885711b121242080c45500423b9c0808e1102a234ac25e8f870b2e17245a7831082033b9c06d81870586049c72b8101040e4d2c30481a0824f3b9c06d81870586049c3fc8528824f00040c3825b1dce00847748c251b42060c06d92cb024e34ac810874d26f6402c77184a51fee3bb4000841b08aa3b7c1f384171da6407c47c82ef1d264eec1e8862d1609096e77381870586036c3b887fd0a51061e0f48ee700423ba404381a928861db43b5874d0eae1cb48648da10382395c07d8bf12016061ca318f750ae2172430a820d1dbe481c1f38b6c824f04bc010821100d205fa010cee70b5216f40b3816b02aa39ec6958e1104b63b8c24a84a11dc23bb4a49871f0f9a0fac77581270042395a1f5d4930e521ff4392876f01b614643bb887506af06a416141279862081c772803b80761852010d4930e421f4438f8749006e3b8c0f4805901b6000403e80fb17e2402c36583eb00421f9477585151dca3fdc88484491dbe0d5c21c870f045e00b402981271d260b0c4a04439887210ec2c143eba9261ca43fe80bd14ed096e0b38e7b02aa38440f4816b1a56016477380db0a2e1de42be8eeb04b612b41e28e5700fa0f2c3b6901508b23b4c1f58c251b411166000830707ef3fdc76f43eb82d634ac0b38e7b02aa384477380db0ef215f4775825b095a0f1472b807d01f63bb422a857b0b0212042d48087000231dc05f8c3f0e3e1f643a4900b21523a4c01a83eb1dca13e422184f524fe1784a1d927087d710f424488930c960ccc91989ea879734ac000872321ce01cc6d091d9017f0a7417a80be878b081c1bcc001018d096e0aa8e1102ce39ec773816b1a561de42be8eeb0a2e120406d85bd00023b8425f8037292610d4893865b0e3e1c8439487490ffa096c6d083791cae07043ad8c311fbe40f420d43798ef215ec2c0805900fa03ec805870f0666187c83d437781b624943b487768587000426e84e508363682140c1a9039643d46d0426d82ce39ea131c4ff09da36840458ee481d71d3c97240878b863ba40438ee704c603ac1368ee105863b8c25e905d05010b0e2528d2b29261ca43fe8b4306210a062e1826d1dc2098c77480871dce154c1408ee3094a34ac52c9492850309b477085c31dd2021c7738553296509b613185c31dd2021c7738553000211bc2b084650962125c6958ee304da36843c7841a84db439c39287290ede1ff414085750af23bac708814f1cf630949318e5709c235fc77240eb8a7e1e3c04385c304c603ac77190db0ae23ba477385530002106c6d0826d1dc212c469582818f661f7213fcbf11c2109b66a8803d09ca2752075d0db1dce154c00084a5092e)))) (q (q (ReplayFast.packedGroup 6 0x5ae26382ef000637ac77480cd03da06c4004821709561db477090211a9605aa177cd2b0196018e7748ee5000637ac695803300da1c7c39287d91026018c77085571a9616b477181cb8ae24522031c0631dce34ac28c80031bd600cc03687290ffa148c26e927f0b9234ac7748ee7000637ac019806d0e3e1d249ff8e1104da208428c81cb1dc615d4301426d800637ac0fe8203084639ea031c0031bd634ac019826d00da1c7c3ec891900c63ba2136c0031bd600cc00084dd09e6368404381b1035e39ec133c0191cad018e0318ee08273434c76f40639a9623147714061a0fa01b201cd4330c7e130a009c1571cf5002677380d1000637ac01c82671dd2018477085572192002439780130271018677380031bd600e40318ee509c21454030406384da3b9c0018deb0072018c775851929864092031c26d1dce0bbc73d806320490bbe1368441204a0b0e0018deb0072439c04384dd1f1e35fc2e482191cad09b61338ee701a2000c6f5803901063b8c28b806109ba1384772844304da39ec16184f51afe3a0493f8e570ad217241778d2b043234a2177c443242638f2161cee71dc6145c77594c30a4e34ac3fa89250503055c708426d8a2e000c6f5803900c2138477284dd01a20d743fd876f042e30940f68e571afe3baa133c26704da1cd213fc1711cf509b677380031bd600e428b826d1dc21394030426d895e099e77380031bd600e469590f51dc2439c043871f0e52137427087550ffa3b9410d84951dc6099c7758c3124fe395c2e48d49043239ea133d34d124a005473d421b8ae2000424a84af094e3b8c6958ee721ce145c38f87d9090e004c10d8e1104ce420c73d4267800637ac0d8806284371f747bf80031bd6000401ed49725de00f210cc0031bd606bc07c871f0eaa062400081f120263b7a080c4f30432368439787310e9a1dbc6128e57093e000c6f58101040e179430a85710b12505c70841019dc6000c6f580011dd607b40af93e70202384206cc0d9096a34aa06cc21b000637ac00082670e4a1dbc06c81a903623684091d34301410366000868d1f9e3b4c06380d90245099e0698003236237aa10dc0031bd612d4695803301a6429425a8d2b01a6000c6f58e5703ce06ac10b4219800637ac26e84f325c23682108c5c91ee505ee108800302f5036606c908083ab03dc96841cf9fea3b4a0e6cd4b143e42da0afc5750afa057c77441cb800245f20e1c0031bd6082c10082071c2239ec72b81ab0eed06ee4568380835b524c82d8b4282d7127c7714133a0923baa093c03713d1048e1028ede817f000424c84971a563bb406b80b50ff21c8c03980bf1585041663b82f281d7034c8528216817312ac69540b589ba13e4046c75d0a45018e06590e7024e1c94775876f1a3901562e4927e808f3e3c2ce403d87ee3baa001cc77000601547708063016a06a402384dd09e6368401e80871a5605ac24f81511dd23b8c7088579011a0224397874d17e2395c0e184f0811b000c05a81a9008e137403184f31b420154770803d010e34ac24f8ee302d63ba40a88e110af202c406690d91cf61f7c0dd8f7f0171021e87380cb21e1011e05a81a9000604cc6d08047096e1a446958ed3020a217a023c00300c604cc6d080b500aa021c0238e7b0376073c0e6816702c61bbc7748c770d1e395c69584c123b2439c7c792190e3e15c48cc85970e9209fa023c0030266368405a81a9008e3ba40b58d2b10be0b34346808d1da5011e02a8ee10006018c05a8133039616a426086ef02a206b404381511c2207a47718579008e0154770843500be04cc6d080cd007a01ec05a8063000631dc90c81230382075438980fb1cae30c40e181c501d608620eac22f049e21ac1348e92839736840d4849f1a56439c6ab87251dd61dbc93a8c251cad07067f58aa4826702d40998002835b3b747c440eb83d23b8c2bc8eeb15c6249400787690626086a05ac003010e018c2958d8909a9018e03180b502aa3ba205ac0b51b42021c03180eb000602d46d08133809a140c8608c77218503ae07f94de816b02d4776806302a201542d484c11a563b847728437000641d406584e329ba4ad416686270c5a3a4c029814f04ce39ec76681ad05a2395c769820310b902d603181511a5601547708ee5086e000c24e8ee30a3602d46d090e709c6022c38f85710aea1f3477584cd04164be205ac0551dc2000403181511a5602d40d481cb1cf6355c07540b5800612742d480550002018c0a892eb0835018e77280551dc2000c0008e11026612cc24e84b71dd23b8c6958579006e018c04592e51b421f7c3f1841b1efe1ca426e8bf113d228bc72b8e7b0b9207ec05a41339c223b940e081331dd1070602a8ee1000605ac24d8d2b1dc6146c0e0808b25ca297c6d087df23b20a747bf81d5203d0706001849b1dc6146c0b58d2b00b6020402a8ee10afa3bac0e081a904da098e01b805b0002034c0f4945d20a21c7c3aa87e50e0a3b7c06383e9040e472472b41c18006126c771851b00aa3b840b58d2b006e0204083871f0e0a3b7c0b38e7b17b61a3476941339c22000c2d481330aee15e47758ee3093e3fe40bf41339c223b9402a8ee10006098c24f8ee325ca1f6c3ef872d1efe2fc472b8133035206ec0e08e7b1b4200f406692dc8267000c24f8ee325ca1f7c7bf80551dc2) (q (ReplayFast.packedGroup 6 0x395c70881ab04c500ee00a8ee100263b9477384df01b63b8c0228e57040e14943fb87e70075011677380db000637ac02281ab03ce036c9a287fa808b004c77284df0a4900560098ee5092a3b8424d8ee701b6128c69594930e521ff4a48401380aa368400a8e7b000637ac0d88009008a3b84020801301b2137408080871a55015600a8e7b01a23bac0f6805509e63b9c06880ad035201542798ee7002a39ec0688eeb0a3202ac77180db09ba004c29184a3030e34aa068c0ab1dc6034400940ad802a39ec06d80ad042d03462c391488157005473d805509e63b9c26e80d11cae01f40f38105026602ac00080c7041a3b7c6b283071da60b8c93282c48267000c00a8e7b01a2395c0f3807d015601542798ee709f6137402280011a1a07741ed8105018e083476f82c71ac9041628b805f01b642aa068c001262202ae02a84f31dce01147708517002a39ec06d84dd1dd602b40f682170a4606a43fc8187204202ac695405580aa3b9c00a8e7b008a3b8400980031bd6034408285710b0e16247718e110a2e4364090cf81282d041606880151cf6004c0018deb020a3b8c7c792750b92128c72b8d591a5504160828d2b1e3644940688015000630c41ba85f709ad041602a8ee70a2e0114770843500be034430080151cf6036c0018deb0082131ca4991270e3e1f643aa8d510d8e30c472b807d01f2079c0d588670312426c3858f5d0a720cb430f8fae81a3005473d80551dce036c77581ed015a085c0d4912504b502b60228ee100261db439194931a561cd40228ee10eda1c8ca498d2b20423bac055c15f1aa1015600a8e7b01b2004a00ac013002a126c77180451dc2000c6f58001209240a48418eeb15c6395c708857d01f201549774015808a3b8400980011dce02ac695805901ae524c38f8755015a0054771844902b638440639049003207940ff8eeb1cae47ec76f85191ce20fb40c585c909b500560098015002602b40228ee1015634aca49871f0e9200049778132815b000c6f580f7002902ae0b8801280c7145c977857d00ab2e9c3a940458026000c6f582331b42086c24a8ee3008a3b9c00480d1036206bc73d8e5702e234ac694871f02b638444928a851dd50116253801380c6015400984991dc1004e02281a900aa112403180ab1cae02b477581f3000637ac07c816b1b423ba485b87430e921d549ff81891c22172426984f31dce18bc009404582d636840318045015a3bac0558e571dd2000c6f58001014213e46e88ee10aae04142d685b30ae215dc36c8e111a42055c0d58e7a820b000c6f580f9101e20347f68749216e4ffc0d5812080ab05ac6d08063008a02b47758ee9000637ac0008ee30aea015405084dd09e613e47738ee11aa252944784055815a3bac7748ee30aea2b8c0018deb0156395c07c816b1b4206a40e68ee109f201544114063815a3bac0b58da11dd2131c63b8d2b00c6084406a80d31dce3b4c73d84f3287a468c771810503a6074434741058aea000c6f58d1307023b842ab81371a9502b60018deb02d6368477480ad09ba13cc27c8ee71dc2041469594930e421f444788ee3130e05f2082c0ad02d6368427c8ee109e63b9c26e8ee9000637ac0828ee311e21f3c3e987d90ff24dec931812180263842082c0ad02d6368427c84fd020a12940018deb1d263ba477085571ba23bb432486ef0c5a065c5b74105815a05ac6d0812109f60412090c0031bd605ac6d080ad09f23b842798ee71ba213f426e80ab1cae03e40008c770242027c0bd906b1cf504860018deb1dd2155c0208045009e34ac74994930e421f447f68461024209644d440ada68629e477080031bd602ac72b80f902d636847748001014206a485b87430eaa05ec73d84d70b92062405681ef0e8a06d2119c4f914f100860108e7a836b3844091c1571a5502ae05583c51dd502ae0918ee702d6368477480031bd602ac0da81bd1cf607b406d82170eda1d349ff8e1104060de20dac0ab02d6368426381231dce084477480031bd6449427c8ee11ba2155c4bf40ab82d6368426381231dce08440228ee90a32000c6f580010352449426e84f91dc201042ab80ab0a461fe4810874d0fa620446a593ff08b611842d98ee31c2210cc41b877b203a42c2055c1231dce3ba40b58da10352131c108912509f23b840018deb008213743868519030602ac05480db01ba39ec769815705c6407c7088ecd1d2615dc1198c8b0a7606d2108cd2b01ae018a091c16b1b42000427982110352048a108c2670bce05ac6d082111dd613cc1bc838703f644946898e7b1a56355c770426782d636841088eeb09e63ba40018deb25023e3c2698ee11dc610cc78142118bca0b5a0b5c2111cf605ac10cceeb02f73ba40bd820b06f1084677480031bd6099c69580cb21ce0a0472b81af0c16086400482111dc10a061338d2b1dd2439c3928813098e0bbc77580031bd617941408f731ef23b842b891c08503131c13382ef1dd617941408201001206a47b092951ef90a06263826705de3bac69580030502395c2f28f8702f90a0622480031bd606bc16142678502127c0018deb000200240d7826685033ba417a84ab1dc20a0477180031bd6000409993ff1f02352a17acee3000637ac7738009035206bc72b81571c220c4417a8eea862317949a48f7c85eb145c0eac1f703a9) (ReplayFast.packedGroup 6 0x2e6a07cc2891d3903664af80d881eb48d406c40eb87ca39f206ccb6901b22b3c5438395017e29045b38197073203ac57b8b6513d6187473e827b206503ae06c8b69127a2d8c1cc80bf14820ffc07586af1f22455c0fd8e4a81d703645b4839907fe02fc52083dd150203ac3089035255a10b2075c0eb01b22da483c839881d703645b48cf9073103669b480d915ee02fc5398a4081b302fc52083b101af0c8433d83dd0806495c36a91570402377453740bf96ce27ac4af8b69150e0e8405f8b6501a318749f940bf92be2da40cb8b67017e2c6c57b83d716ca18740688f2d159d03465b480bf16362d9436089eb150e0e84128893527d634b499e8cf90f562d64420857b0cad02fe208881c816b4da4057c6d127a902b6863900d231102ae4dc8253142d02365b88a09166a2e6c52b8b0b1a6a2a92030cd0f1c9e0a5c72840559362283c4e98a5b228a270201dc8c10c461aac35986b1243e11e4142803b2082052c1c680418e0a488201dc03b002623043118285053a18a41f8403b90961cf40858a088043283c4f38a010fd5004e009921f1182126423c84af258604fc82040138c52004a00acaa514120e4c5724013802603a45b540138026012482092b70956200c193918880271aec00984af093218f42a540138b7a04fc03c86db21e63dea004c207022200b2000c0151cf600ec26e80011dc200242498ee700263b942708da1188a110402880211a56000c6f5803301ae01b43908fed035230e472b80f9023e154c283847e8077008469580031bd600cc00480011dc2124c77380d700da1ca43fe80130119000601d8ee9000637ac0108d2b0066002400a8e7b00263b9463b84370aae03d4773849d1dda117c74980010e42439c0838da1009e140c8354001800637ac01d8ee90aae008469580131dca10dc004803301ea3b9c24e8eed08be3a4c00a8e7b00021f447f6845b09ba138c6d088ad035206f402a90b680770084695800900263b9424d84951dce06b477040218012126401d8ee900423b9c00480131dca000c6f58ee1008210dc26f855708b61f5440984a51dda065c2d9403b802a09fa010c49f0013005473d802102ae34ac0018deb0066018401d81a90012004c7728ee3087a017c00a8e7b010231dc04592e50d4a36843f18fed037a1ca472b8071236203e406a870f023a3b4c127906b1d26013c1784061802a39ec773802100c2035c091406180263b940048ee325ca1f8c39480151cf600840018deb2362048a01dc00900423b8c00a8e7b00263b940018deb00763b9c0ab8d2b0066035c030403b8012005473d802100263b94771843d000637ac00081571a56056c0198ee90116368497286a51a261f7c3e88ee1102623c42ab84dd037616ba004c0151cf600840fe8ee30026000c0008571001200ec77485751dd608b47bc917f1eea348481980ab027a22c47968e4521bd02ae00a8e7b03fa004c0018deb000251340a691a90036395c8a081af0142368201dc0151cf6056c0104009802a39ec010815b002a39ec11385711dc6005473d802103fa004c004944d235200ec2fb85ee80773ba42ba8eeb0ae200547bc8e7a80133b8c77485751dd600243828e4480133b8c77485751dd606a400a8e7b007636847fc80088077005473d8ee31dd215d47758571002606f48dc85ef1ef1008677180151cf63844010803b0af205c4774403b9c22004c7728ee300764b9201ec3c9059500ee0018deb01ee00043ef8f7f007900867088ee300263b940018deb1a5600cc010803b25c900867088ee30afa3bac00a8020810f010486c803b8fbe1f8c7bf87291f364f9a00ac015010e3b9c06d80131dca14740018deb01563b8c01d8ee1008210dc26f81ad0a4634ac3fc84a30fa6243c774403b81563b8c043803b1b42005477381ed000637ac00084991a5602d405f80ac8157021c01d8da1002a3b9c06d81ed00263b94000843d01a23b840578ee90aea3ef43ef90210ede02aa068c0131dca10f400a80871dce036c28e84df035a148c69587f901a240847de40af810e00ec6d080151dce036c0f68001095e12b41e5876d01571fe40558216815b06a489e4087802a07b40098ee5000637ac0568ee1008202bc04384b5093634ac77180d300da02e63918a36810f3ba40098ee5010202b477080150a3a07b405780871a56000c6f58557086e127c3728ee2815f005406c80af017234aa068c15f002902e624f84b51dc615d477440af815e000c6f580ad1dc2010400a80b900da1c7c0808ee3124a384406880eb039d04060018deb0002126c77493ff1c22031c075c0131dca080ca11826c81b302bc06c8d2b000637ac0568ee10082004c77280150a3a01b438f87250fb2204c86c8ee30936470477440d980263b940568ee1086e00540018deb093e12d47718f031dd103460008307027102e67bf8725015e000c6f580ad1dc2010403640ad815a00540f680031bd602e405ac03301d502b60018deb035206c46898da0802b005410c40ab835202d489e408780b2034c7f0812680ab03e472b4015802a3baa022c87117b61e6a01dc0031bd606c40044015802a3b8c0098ee5000637ac022803b0ae2162497281211c21011600084a7095e12b477380db07961db40e180c68077004c77280151dc6146c04080031bd60004770803b096a34ac06382070416))) (q (ReplayFast.packedGroup 6 0x1b649d593a3132e019c122832d247627c20e9c5fb074e0f7c0e94311a3420fec18882c913060b8ca144311a2fe2582159c3d90f6a0acc474430b80ae42fa17ac2f50d5a1e3c3668ae5106e0c2a17ac5c305ea170c8c88ae506820c2e7f48ade85eb0e647d98ae485e32a8c0cb8f0c85df0a545308ada85af371406342c38c321d4412b865f24590ab612b834b06d623f43d642938a6a3e6430e880710a906be0d784d4851f3d9c5a8428190da37f213fca9715d509f6102892c84f71aec6b542738a9245ea136c3e122e509ae1b487ee84cf046429b818512d6429c39c42638b8a45fa12dcad716fe2ddc364832b162e18743e24253a6a62b92124cfe906420922127c3210cce3fa4124cbc5206628f4856837b0642169c13092c507ba26bc01480c709aa088c13e91570bfe3fdc5f190fc84274cdc819421184822a9410c8a8d064208448568667153e0d045398212842309045468219049208441d38a9f0cce3d12124c241154a0864546832106822a7c5b5866706f609248ab8223206109268198a8c848f0a2469842439a12342c15282991a0a3f746834241a46a2a320a3c9af028e02b207cc65f01f108ce37d916284332d7c10bc6d9042e08cc54f88370daa086420488e7080e4e8c1088aa706fa01440d042338466085c370423394322a8436082171292086c0cb8a7f0216093436c93a304664f5c042903714c63f744dd8275126508ce36c830f064a0b743a3879510ca1b8c7f481c084370a5444e421795421b6411982c92746085c10d42338db22a7c9d183410592084a10dca190592019c49e8a9f14c60e645518aa10d761b1430e86771a822d743508a7f01b219c454d4219953e20dc36c82132745085e03380d714322a8c15d861d0cde213c3cc8217049a4fd41879036842f4a4c085421380ce474c31380d71432264c551421194fe2a948e98aa308062a84108845508ae03646c28381049a4414264894c8423186455291d3255e20bc41d8aa30cde0ae48d0806701ae0aec50c4203852a0d041cb41f388120cd4544911d0f6907be2648185205e1eac3d288451f6e19b47b141e784b2186c15d9261205507461c98d32815f08ac94c4067939e02bc5358b0712be019a057c1d1015e2bbc345903683a302bc57781d1160a2f140f386d524ae1d1c583846b263618045848afd15e62b4458041e7815e035c57741d1815e2bbc06b81d10c4e02bc57781e71616474c14a8265158107460e88a6a83cf19ac1d440af8e1202bc58541e1849a0e020e9c227055a07720e8c257139d03ae06b826480cf07445858661156a019c51589350f5621049178b0880cf2c2c55a827526fe0e4c1a08b0500ce03ac64740678f4e0934949806683a32bbc3848b0a839f15042f985ef09ee1d9a0e6c3491441070e954898a83172a740c58a9883770d2c4298295156d062e0c58a82836b45bc08541af80a2136a0d6c3df059207820c5ce43154504f614a8a0f027a2a8a0c4c3fd21720e620c3c953069505ee474839902e31a2c94c416b93422634264897c82bf0a4c679414b9b36368c1488cf6827b0e4c57641239b3e29a2062d2c1161d02461f18a7a80c33bdc460405180a2048c2fa867900c2099485d8a7a80c317d40ca83db0dfa1aa47ca4051a526487480c80910bea018402881b309a2031423d870508e6346a09cc9511342266c4b29483125d024690e806100a206cc26880c50e0a346c04880c680cb01940bb413794b63182028c52b00a1045e1c786e916e1045652d8ebe80a3018409182c900a20a241428243077e102436a88e711060f52028c1230cf2018416485f50a1e197407080e32532142434984970cb6032402884550e1a020c2e484dd1ace060c0ce813926921bfc38281370dea0f0422286b7005a185c117813d0296057c1c5828d00be05ac08a8aa31436494c03f851b19f61fa408b8741060609cc1858ed4822f084c53a411580be0a3c12b836b022e045475a8d231d3105ae14784dd153e2944128816b0f2a490c597416b8f520cbc419805f04a228cc1a58699022e195475a8d2282bf280c0af8763105a4aba0afc9bb22ba3ddc4f5414b924e25c44c789ab127d04f65028b3114a626ac5c841398bea17a494590a0826f1bf435483cc82671bd435483d280c3018409985e5036504ce0918061058a092412381b3089e1c1437f83cf0dea1ada030c679244e17d4091867902663f4c946867902663f4c2fa86fd078645042a0854f29be048c386854d2416497c2e480e301c202442979439005a14243358241095a04dc03092191ca6379c73a8e731a49018669c8061071634840d58cfc826f296c38489a4826719e42fa86a721da3d9435385f521da4064353930f0d7a45040ce94df02461c341e485f50cf2197406480e301c21ccc6318bed18822eac62f803303d6105ca2741238cf217d41ec812321f61bf401187f1024619e42fa83d90dfa43ec099813705ce3d9209bc0230d520f6433c82fd1e56025c7fb412382660f6433c85f5026e1bf41ec86a900464fc406380970a5e048a09bc13307b219e419e93f1018e403404b83010bea29ec9974133836617d41ec8679276617a2091c3d90cf20bf4180847b05824112090c67b0bee272435489850e0a242a08fc24d1b6104762048335062d041e14491d8808f3b7402341058056007c1354101a54e) (q (ReplayFast.packedGroup 6 0x24c03e807b00fe064c10381bf1af9064e139803d032506fe9c68d748327185401082e2807b3db4049831b04e601ec040807f1b4e0b046be803d031e0f8475681c5037e4a440c9826d109609a40249142863709cc26b42eb80f601fc14a83ab1b4909ce1f086b904e5024e1f086b904e6024c1ad809d00fa020403f82e320060bac26b8e5e85c701f4040890100ce0364120914b103e3aba090d14b11e9024e1ad83b10126027416686b9015202cc03e808100fe048433d84d720d6397c72482e31cca031c205831b1cd50d6e0e483e10d720d5e42686fc869345b47574345909a234a19cd23512290bd603e807b01b204648ae896d0ec509ce4268dee84070bd41a086d9040608448e982590f16218c139825a866f0e9c51242f58db2080c17a8709278a084416682c91666079c03342f5859a189c0d48837052a474c38482110e6609943c5838110c6096c2d482f513b62ccc005861b07f2044c08c92bf01b10bd60d488370422189c1668733052a474c3c5886304b606a441b8273a4ae002c3098aa884b7474c14a86e322be1a5491641d39fb60002057d1d70c2640d405790f2828b2d1426c83d0827f106433d81d2824b4134180403f9eb2370c2708f5a804316d486d853f0d7a3efc010889f235e44e409284d7027e00fc400864710c21bdc0a286d31359051620c86d3067100fe37b8419091e0bd44b78301218200fc45d413f864214fc4e590db1f7e0d14010889f0dee04ac20c835b028a04fc24785b5235e44e426b81250d7a0e640a486cf0cd2480c37389ad04b609cc19c414996e20ebc5cc8dad13ce2a0c0a08acc828b03c47b5413f827e16d401091af028a054434884c0828b14fc2da8f88827f14fc2da8021235e12f40a88f8880431b4c29f8fbf21b600840a289cb08321af48fa867b13d9008623291e7028a0084232853f13963efc86d84190dee15944f68357059604fc20c853f13963efc86d85b5167a052496a81d3a01a0c020a2c4750a7e272c35e86d320c1008623a853f13961af436990611f7e436c2da8bd70da6119423a84550a7e272c09586bd0702051424b8499259a074c71f8b4d063e466c14480831a7600845058a0e83a71b4c20581d3034209ca0a2cfbf21b616d45eb86d308ca14fc4e585a3027e4e240a28273805a2ca4a3e41458da614fc2da85a30b3e272c7df90db0256106435e8df313da1bdc4c08ed1029e103c81a8a9082573534095803b066e1b5c29f86bd091e441a095cfbf21b6353409584410a7e1af436b8337007610641a4925c8257436c2dc8fbf028a0cdc36b84190a7e1af48ba856702561bdc4f6827323ea35721a4c67b06910d5e8d7847700590ce619c8804869318948838339803a299219bc339066e2b7469343399f7e0d2419c8337066a1b5c20c853f0d7a16e427491af0ace26b437b8804869311dc19b8339156200b21a3c34304210cbe5468311a056019a048c5ff01210bd6310845285e72a3c5228afb01a22dd212fc7ff10123edc3d785cf16062a749ec8a4e807700ec12f840d0cce431c009919e84bf097c3598623050a460a12fc03b0db500fe04980df0bfe16d425e403b88e211d423c8467203a00ec01f9182807700ec460825f081a18fc593425f8d7600ec9e0847908ce407436a86b70a66100c23a8455052a2304126863f04be004c0a285bd21fe05e40898a8d25a6036201dc63d0c7200ea150c22100dd09de821843084df2fd437e423d9eaa3bcc14f8d3e82bf08f411d92b91f2d052e0a5815f19e20a7c6c9415f8556057a12dc1530eb647ca124c25708ae0d1c3d587ad106a38d2055c24901562a4a124c257069107be19586c90f6220ac53383630cae14cc09787bc83a7009c00d8fa1207506b6180804918a5050613a8393000104a68078dde817f3fdc216400b8db204a40e08141248a1aec05f81ad00160f7c6a0810b049a074c07a85ab0cee2df46f7825a817f0a541ca914e801704a436c81c10282491489b86670dc209244d9838127ae363c04288770016046405f41d3874e04a40a09245254e065c36a82a110520b1c6c792510576199c78441418db204a40e092a7032e24f40d683a7028244dc36a82a11052363c13b9250835b04a490841418e2224f2094c5a90d7a05041cc821105ea0e540e985fb025247144c181ad05e604d20e9c141127a074c7f48b9305ea084436183990b52065c0f782a700ce2e2c29c8b91140618746b641ef86560e54361894b070209345c88a030f4e187413a85732679074e0a0893d062105062d48141232a11a426d8f768283074c09486d9070207bc9d59067074e29547ed814083df084414a81d3022604a41c0824d06961e947db87ab106a065c78681ef04de0c467f48b7a83df084414a81d3022604a41c0824d06961eac41a81971e1a0c442d4899900ce3fa44c781ef17150c467f48b4a84df0e0438486bd0db20c441378a27051d0c4635e854121221b5411f426f856623a42af86011c862cb20e9c5a90db245fc0e983110e1210249d58b25165a239c2db85390c022cc4122ce9f051d074e2d4826f03a6019c1978211065a09141d385a922fe0a540cb838123b61b5452a84030552351c3458364865f074c1088067065a472c122c211052a065c36c93ab048a16dc4f889550701074e14a85a9120e074c5e5832e86930944524432f832e) (ReplayFast.packedGroup 6 0x380c13a80f9161906fe3088fa6836f1a8c2f98774836b1a8c967891d22ae063409a81b504ca19dca0341b5923a10b435191df0d5a0dcc18791570d7e06340cb8135049a099477b8677242637bc43b800b05be1b8c4348785034605e403482b70cce3d3477f8dfb1c76440c78941a38daa1ab48d492aa832b2e6457489cd14d22adc12b8ed700f9064e5c88a0304ea2b7a0c6c21b052a2c4c00a4189864a0af20a2c68b17d24ab42174121a4324b5c6cc40b7978a484c063931b23be184411940a9815236746c140a9852a0bbc4e24085871e2dc4040c7c723ba2b1203fc1a30342006c0a2407d8cbe49aa03dc945125e01ec3d287b9291a268203dd3d9126a0a544b2403d950625440428a20800f001c38480a91212001c0cb807b007a244203dc0a9000e23940c4807b11ca01f4040807f024202dc45c92570c022a8c55e924c824302a403d88e500fa020403f890324ae180448b890d0c3a2af433a40b7849a095c12c88e5111626d406b40a98152239400380b7252604d205bc24d0152239403e807f0422454c033824f036d02a614a800701520e6c1ca888c815302dc447407b91ca001c03d85f5024202a40c4c341121102a600391d3052a02a44728939001649cc486412196b61b8203dc89511ca001c090834d07360d0409a8909032e01ea090c8e5000e02dc09a88cd23a601ec8e5826480f7020403d86bb178a199c33b86a1115a484c6df40b7800e0a541d088a881532394431818d01521eec05b86bd0a7a17cc0908193109a497a090c8470f2601ec03f9151114e4ce499982da816f211c3dd8761016e454409087bb108e06fa090c007068201f403d94ab11122a8c8ae88f6816f001c03e808100f601fc45e819311ea01448ae88870bee0654426925f17921aa461b8c2b121634dc0c482e705d102a64318819000e01f404081b5015202dc0e383410242240a0e3c08100f646848c083fb0e060b7c132932f12de4a5c0d781fb17ba372c0d040a990c61eec40c8847000e071c0548340838f01f403f89030326245c4a588ef1ec61a6c91140a9852a001c0cb81b5049a211c3dd883122a20bc4054878b2302229c9978cdb1796122a0dac84710321eec0da8193037f45440544193917e22f205bc8190f7601f404080b7037e3abc0c941bf90321eec4678eaf016d06d6003807d01020f5c0da834122a20a544828135229639dc47b41b587ae001c03e80811206452c47a8e77068a0e020c6c18d0d76001c040807b036a19dc92f81b7064248140df80510216071494c87c719f22e740b9800b1b7907162ec81b2837f218c40c81c7000e0f5c0df8e77021609340e241c780fa020445c85d50ba614e430091d7116d071640c8fc7000e01f404093d1111e23241d093990ba906fe43181b70d7619dc92f88191f8e1d8400380b70bfe06fc0e2824d27a1071600386bb0cee497c434884110c6211c040807f032e32544868505046a185c33a91d1113506fe03e807b10f2457446341b785921b84003810b27ae484c7c98e2e836b0fec8c086bb000e373c0da810b00a225820dac3fb23420f5c16f8428831b218c0c681b501ae22ac3c9807b00fe22848c78890836b218c3dd8eaf042106363dd8fc700fa01fc0c681b51d5e0cc445441b5914222ac46189351121063642387bb010201fc0da818d0c2e19cc05441b58cfe20643dd807d0102234c2ac80b71d5e233c0c9d14b11a102de03e8081016d06363dd807d00fe06344548331115506363dd8eaf1f8e1d84003807d00f6230c43d93d122ba09340da88ce816f22cc8a588b881532a8c75788d6807b3c348c59150800f0ce44728007007a2292003c895000e084405488cc800f245455c8007016e09641288896800f001c10840b7911a01ec4868fc31179001e48a86d1000e3a1c1d586eb0b520bd2054c391065601ec03f831504a209c201ec03d12020ce4472891501520084108807d010223ec29c85d510361ea42e28e87259a233444a85430cca2422054c211000e245401e818d052a02a406c8119016e0d24468418d800e00f419c80d9016e063446f83911191063603e807b22ba02dc3b188c90f5250da05bc07d010201ec40b40a98f0e0aca01ec03d0482245201ec9150152001c19c807d00f6239405b87ad0eca457406c803d036d02de1c89377286e00f406c40a98152245435c8067119a0f644e480b38f6a176c4744007800e2212054c007110a02a448a80b300fa084401e834907720a5446640b380fa01ec108875f01b102a648a8007067201f403d887f115e3abc3df876522ba06dc46d803d8226098a003c915067200f41648006812713cc8c34007807a1ae40d480a9016e02cc03e807f0d9a024c0c981bf26be0b1c73081c5169a06348098e4109b617240038606838b10340638295069a01f403f8d171cba3ffc06f80e306de0db442c41bf8326024c01e86cd0d7201f403f82c7037e0a541d58e5c837f063468b81bf0c22135404a80c6837f46ac80484da832700f41638093032606fc2f2820710f906fe9af820505d6103a049c03d00fa020403f8093058e397a049c03d0126064e35c81c703920d5a049c08100f601fc1638da6807b020403d807f012609cc01e8193037e369c6be935f273e492a0dfc19304e6024c35c81bf1a2e1b34564935f04fa247a0dfc03d04e64e320c9c03d04e6))))) (q (q (q (ReplayFast.packedGroup 6 0x96c34b824d04da4f1213ec70900762cbc1018a35004203646e282110daa0a542d487c9162a2cb413393c484e7474c14a827304f3474c14a833700160eec37140bb8daa28e4474870923a60a54139860d007626fc10180bb146909ce005867c84e31af411f830b142615aa0e8c9d313a2080c4d1407f83421fcc03f4045928a25444b489a112ca07444974007800e011204cc007013109a600385cc84c7001c85e4249800e5072120c00725e908d600390aa8467001c387421b800e3f8a026c04d196907f637c86430c460a120d5c1ab29950756108908700cd073622b8257031a092434e869f0c6a4e442ae41c987b229ec05982b2838f1f840bb41bb84ca3a746d18ded125239fa0dbc40522ad06d66f98fe50595039e33c910a816302c407341b1a9164a6207ed2c5059503be33392c5050a051a073c0e727aa2e3a073c6cd171d039633b8bc50d76497c16486e10e8e17fc83c86ab119502c607380e5032e199c5e280ef1a822d74085824d049e0b2407e87470016063405841238aa21aec490916481fb19dc35d86d5007624841428d03070903be07380e50cee199c5e286e1049e0e047c9824d032e1d1c0058fdb1a0606341c28e2701630bec43182191f8e02c2072cb8b01ca472c1a040e78e122cb2072cb8b0406293205ec4090daa00ec47384070c2902ee1ec83bf066a102415991fd230502c658b8ab281274cbc0d0406980d20b4c16a8c8880d331741688c5e809b005c5fa402581de02c407e868d009a147c28e8069093605841668f1501263e4c0128daf1d71024e78a82cd1e0a362c16780931d7101a60b081c6809b01a428e80e71e763c8c09181b11b7a039402690d31bee3d2405d81871d1102ee28e80bb017a424c6e491171cda1c7c0d487c322420ec41fa404d859a06c46de80e519ba013484e41b1859a0b541688ec91f263c42091c1231a85061e0fe903081cf147c28e81c90c0223148a4859b0a5a039a0a1c143052e0ac477f4143a60e3ca207ec0b10a3a180407e81d51c6503f6058851f028603f43468e1c81fb0b3407e414381620b3424d868d03623882090c29f05621a3470740b181de14640588e370a32147c715851d036e38c2058c1b50a3e14647a881210b36164c66f851d1eae3cfc05d815902a6050c7458df9006623b405881a903561adc7379267272a014489040b18066146405880bb017a46c4476871f035206ac3e18e6f1bd2396c1d883f51e95048628f85191ea214748a48f5681df147428f82cd0c02061c0dd80ef024238847198e2d0363073470d82d1059e35bc0498e0c824306c409081d5893638a2090c2cd093603f607e8e171f26009470482d51ad103f616682d1059e35a40498e0881df06ec0c3851d0a3e180407780fd038e048424d8f1482430b3409081b3058d071e24d8f308243048424d8d8a8243056c07290d30936071c74140fd859a3cd479d81cd1b6a3af4049c04f012503be0dd8187024214740b081d51e46086c07780e51d1236f407e81531bed086e869908315963d220eac51f0a3a072429588c4839b112426a82c700a23e320e4c2cd1e9e3c7c0e48dbb05aa0b447628f931e1d07261668024838f105c7a38417059a071c0128db8838f0b3416a82d11d823e4c78541bb830e048428e851f0a3206ec0e38f3302c23d420e3c41123c6071c8a4858d0b363cfc7928cdf02b23a2c20b8f4b02a60dbc104840f1bf20ec46e4871f0eaa426c73783c70d6e499c0289394838f3ce40b08f56837738dc7188e2b036f16f48a441878a3a147c28c86010d1a061c0db8e311c5645242c585851bad06de34681b58a3a147c28c81611e663ce42c69148830f1a3409085191c6e1044166868d0a32120c7458f3f208e37040a980fd1bf1048628f8519062a04840c3868d0d1606dc0da8f3f1d963d6c71b829f099e3bea0dbcf331c563b0c7a9829f099e3bc20dac519036a0a7c7a081611c7106d60da8e0b1fb6384a0dac58d049605840004187830e387c7928f1d0b1a12841258f27053e3b620c3c1871c4206c624d8e1c830f061c78c8f1f1d661274794829f099e3b6a0c3c49b02c23c52090c51f0a320a44155824d00d204840c381b11db60a342508d3a83630aac0d88f2909363c820d8c28903620dc42598e2083633c642508f14830f3c5c76c8e1f02470dc414441218d1a1a2c71c8f5b1dfa3d4c2c6824a81fb03340d881ed268e372207cc79d00e502965518257173d00f67808ef90a3a00f203dc6d3034209e401c403d9e02385477a81d51bd900e636691df0d561a8c356818d123a455c216830f06e60c9496781bf0eea1a1c063868b0bee029401c85f30b520584107818303360b1c01e824d026a190c52d403d8d9a1b5435f803d032e1b8c4318fc704324f4472a8186807b2e640e684e700f62704534803d155e104a03dc1210f561e5c16e807b12d100e648e91570d464b3c21683250daa06fc3ba85f7014a1a2c34680c70d0e477c3568373061e1b3435586af031a06d45cc81b701f23e4c12682651fb2267c32084910072115403481230f0606ec4e69219138224bc4f9832b01f906ee15a827514d228a45768ab727e6193415b41238f263f1c0908a21155e0b62090cb17024606ea07cc6ab0c861b343568a5b024203e410785f102ba29e426240f98d9a296c5cc86d5031a46a40cd82c7032a) (ReplayFast.packedGroup 6 0x51c2e380b7873209e2056c6670cfe41bc05b803d017202b2062d00d01cd02e633f86670d66190c3b9833e816f199c9628285049e485c0a383af016d02b633392c5050a093c0a385c7135e02b41d78103040205da05bc6b30cfe26bc0818109074502d61278b70807b199c01e92c5050e028e12785c707322dc40ce40a19f8e0cba048c3110421022e36a823e809f29a413a89c080970c8ca5440458c22239a01fd133059600740508124807b00ec0e4401393ae004c58e915b26d1004e5388257031a2c7c009865f13ad004e05a8abb163e18643188839230a29c2006c04b00070eb40098677178a40cc0c6803f094e4624063830f012200340cb8003040e1c1c3558643049a0182001c013007e129c7f48bc5017a40cc0638091009e00340cb8b99031a0bcc314822303ca462418785a908f211ac051841d216a119c20884550006444405c80b10b224bf43ff88091f6e1ebc01e80b7041d00f60b08155240e0a6c022400d978a02f48198013007e129c0638629044611ac20e90b500064444045800d007a02e60cc931b0c22068c107403d817a4444001801308aa18a485a8bc5206611ac20e803f1fd2129c063804f01162e640c6809105e6003411181e50b5211e40518467082202c42c892fd0ffe20247db87af007a02de30086ff0316097c2e88123018a0614680814b27b2095489f403d841e0584139400d844606348d48207001a05b4129803c812303940cd8aa6811719dc01f85a9031a18a423580bd04fe2d4c045404f807e16a433b818d0c5211ac05e827f002611545a98fe9009d00fe5e28677031a004c23c862908d6028c20e90b5017a09fc22a800316a644447f48a15007e4864027c04f032e022e085824d1f26389c101404f973227ec4e689f3141e0a4c4e0403fa066063401f81971732013c11e864f1a5e1a340a1404f832e2e64819818d04a6000402791a90116024451e8ceb19ea15e40e14091884a109c886404f800207040808197154e013c585808b01223bbc72c82c7076a3b3a048c57901a2292a045c1211a0d00fe01f800b04a6091c77c8da300023bd404585791c2a46a4027c15302b226440ec8d20807f08f46a28eff1e9a3d646e18143061a00c40658fa700da079405c4013800602f433b86bb0c92190435886ab04b6004c027803e80bb0e5472a404f818651e46d4874721a60fc40bb403f802619dc32486410d761ac4355825b000602f401f8bc5018d00fe1f8803f0b7a060201fcfb52411004e23580b70cee19243208ef72082013c35d86b10d56096c7c98b53017a3fa4009805d012200fc3838317040e0f5201fc6770c821aac7f480b7002602f435d86490d62096c77b9041009e0174048840b218e00fa02ec2c90112017483940898e0e417c7834013816e19dc5a986491f26389c20880b10c821aac20e8ef72082013c01786bb0d62096c30b8fd9049a000c88880bd16ae14c48638dd520664c440f282010416076434680890026259c4ad8979127638644c4408999da264489d93d51b56065c1294013923633fc67a9283019a0854476876d0ed6090c3a6872d01ee04c40448ff116e6004c4ce40b78cee1904355803f009614c498d404b817a0ada01fc6770c923f642488003097d004e0c682750d8e0cac58b87ab0f4a21043d88658800719dc13d801309564624074832708d640cc001803f016e109401c403f8cee2d4c255918901d20c9c00186ab0c863e4c713824d13b2088c0c6801308d63c6c20e8411061e485c146804b02d200fc03041a58c3a20fa030c2111736295c6e38066807f065c0058e8d1bf600fc8668dc2809719dc5a984ab231203a419380030d56190c7c98e271fd2004c2358061017a40cc4ec8223031a3c6c1879217051a481c74a81a50b2a348402281971e85000e255918901d20c9c05e903313b20634009846b0932119c025921722223fa4383931b0416048c421810b27f600240b482530005048e77b8122851b19dc257827b80ee192488c86da820f05d437340bd9572041c05e423f881a526a087c99714ad02f601d86d50cce043c11f80bd11d2102419a88b10c220e34863815d142908fe087823f0cce19dc21091ba847f023401d8295032e002c05d88631f8e11ac085824d04f5043e3339110820f19dc3338bc70d763fa401d82bd0daa199c33b842108d610749ee8409021e041c046410f8daa3fa401d86670cee10849ee90d1081a4624235828d0812431435d82bd01220b040b681d91ee2043c11f808c858343141c4908d02aa3dc215ec6d520ce495c1d39303276a295215bc6670b8e0e645b88289033b0ebc1394107820e042c0cb800b073202ec1268f93052a218c7e3819d040608fc4748409056d08fe08586bb07321b5411f8295049a02ec4318fc7033a002c0cb86670cee3bdc7ec8d031fb6080ca369017081245da15bc5e3126109ee101819d8d320d0c54a41078d761b4c01d85471e5e183c9008399040a396c063840f254229740ce828704f6041c332863b0d160ebc50480750add041e1cc86d307e21ba403a8a09053a041c5e793d727920ad61cc8148851b468c07191f70c9109f636686d504f32dc41d78fdd04e7094c0004219a0be086212dc05312850866345842c8407086472a80668177474c14a87090176019c13c821104e600ec6e28b2f040628d401080d904fa)) (q (ReplayFast.packedGroup 6 0x2dc454685190046428c32d85270ff21c8c35d86b900e6524c8d882ad13e104c696d8c1282471af406c41218242048c5d5829718b5048e1518de08243008c5d88c5f052231d208ac6bb0d72027a088c2f9013d040e01186bb0dea1bc411c810280d3008c0348bd3179a0b3c5e840f58046470c62f404381ea2edc0218baa8217008c14f8299176104263278b98820741dc132410180461bd48ac40fd8d761ae435e839d1676115c1cf40f5806e00d463240d18006034206dc6bb0d72005614080148133307c62a8cdf1906330466a8c0106b2036c1868517013103c69228b9481df1c2452d40238d16008a062c6a30d5241a205dc157094a12e40b18c13195e32d42bc804c80831aec35c86bd03824864a568257248a2e12011c6b90082000c07780e901da03c4261832516e202ec1a680230d761ae41328a5b01ca2eac620816d02c20312077c00301de008c06840ef81de000c02086bb0d72008c1328a5b18ce03d435c8b990512534207ac6f5052a0e9c072831f206a156c4e140418006010435d86a30d521bd435c80f500460c941328a5b1e5a031c819818d0e0e528c631824b27e2302c62d8359032903d602080ef01d203c4071914900821bcc35d86b90de2143c011826514b603441258c6b18b62eac6348bcd053e13844f340efa12e031a075cc551906330463680d315a5039635d86b904ca04da068c6bb0d7235c2020cdf1008202ee01186bb0d7209941d78b7118c2027e0018a5a80831aa404f91830d4e010204fc023017616f404f40bb850a03a414483270ab63f5204fc0230dea0a24142801d004e02ec135809e818b302c4898bec813f1af405d91ef06e21bcc37a83a702f23fec823812d1e7a027a05dc6a9286a43fc8b540b983d608d2050c003173648d403f93d52755000e36c80032756028405c80bb10c620c40cb80030db23c349d187091be9028606880b9017a199c00480a111ce103406240d1800626fa066d00d019719ec1f08a23018d01fe03f86d50173000c1cc40af8c3218745cf407f80fe084204ac089016d01fe03f80b70daa1b34044407f80fe1b345ca407f80fe1b3450486cd05862e6203fc6cd0daa2b9203dc9b316a1017697f8286807308aca4580c68017099408a40038016093c00586670005002e00583df00fe17f4057800b00fe17f41ef90d700ba0d0403d840528f21af4922800b044201fc2fe83df01863754103842b0072065c10c86df19cd01fe005807b044210148ab807e80f701ec04a807e815f1a8c86b40958072002c03d82c9012a031a04fc1df24d2078a04ac3df04523e7404a9269260901fe140885680f7002c59583ff050201fc09a809f0dee01ea04fd005042501ee005828100f600e40d38f37018d01fe00589bd083d01ee997813480bb1c44005c07b00ba170c03f834115ce027c1ee802123d20784005409f8502215c2958e7721b6491c237871880ff01ec20180eb01ae0e9c1c081890b6e3f7c923405d80f6017414a80bb01ae218c7e387330121017603d834115ce01741c0807f00161ccc33c83dd0096020606390330db901fe02e838100f60d043a38d73012e0a045c88a511726084403380d11405017601c828900f60d045738197049a4014132932f1c9a002c2b88747235a17fc8a6805d002e064c5f7400b832e002c02e407b80f60ffc1eb8039154e01fc03d8081071e215c553819707fe0f5c06181fb040e495c0bd933b1cee0d0414482c5003a4d7404f8193037501ee05783ff00720c844da915703623de482b932f00f623aa037d299036240c201cc06f01960e0412681970172184430680390e0a002c108806707763954063838f0311017602e8210819702e405a80390c2203340df81970c1a002c38280e720ce05141a08ad9071e1b8c4318fc70195033633c83dd018e46b4802804a8197019c7118733068d01be05c81bf0172089c382806e8173495c1a08039016a065c05c821115be2e4c033853d072a03d45c8861d0196263ca1b8dcd0d2e1e945bd85a90da6064c0f740cb8cf60f742fb80cd0322427c383903316c209b205cd2570072032c05c80cd8bee17ac2f686ad0a9a1c1c95984d4819702d406589e080bb2b7c02e8066819717d40659257068202d40cb91b52646002c10b898f15be03d41ca86968197495c01c80b9868202d40c18b9114a22e4c0338e231b0d00e605a80390502014442b40399f9a0f5c1ff80391502184481a92970456412205bc667001902d6333824f0019028601e824f1bfa0e6405d810b10c6093405040a381de022612783af073202d433392c5050e09ca004c0a3007a199c127867f01fa002401d861307e248dc80680b705f1002601e866701fa028c33f80090112403417c4089801219fc333808905da02b68638692811319fc01e866701fa028c17e8323018e0026333803d258a19fc14280fd014629ec056824f0c220804103820b041a022c9c783990172098406582fd0112188431e80090d1a142c0a492cd02da48da044c667258a093c35d944504fa2f3c35b93b108fa022496f40cb94f6199c127867f05da1a4c86085c7135e0ebc08883a28173082c06192c50cfe51ec32493f70c4215b473c81d70011028e01e86670cfe0f8407e80b90c92028c689868d05ed028e33380b903fa02b4a1c8323018e022c33380a28173199c9628285049e) (q (ReplayFast.packedGroup 6 0x30fa03dc0190cb61304007852b0de61a9c2f5927f0d761af484286a30b3a001c1c780ff0a421bd435c81c100f605e408994cd0352077c04184eb0fda1ea481780d31842306c6038c190b9627bc5bb40d38046523c8278c2d187a30d46a98025924a1c7a00cc0ff001e008c249801926a2009460b949d199e327466681f70aee035415890c70462081407d8c32804b1a8c35385a1093a14ac35d86b90d7a00946738ce9184603c403d857708ae2d62012c0230d461a9c2d0852b0de6431c0f282050bd63e3c0128ca7182232946168ca10aee3a6a012c52b0de61a9c2f58f8f006e1a8c2d082b1225a1c7c3a48025183e339466e8c3b0a3a402c134834d0289009635e86b924310066011800f093a124c298800701fe434c00c8ca7199e33a466182b1225a1c9c3d0887102b2315a00cc00f01fe001c2988019004a05646254025801e03fc00385310046127400c812f071e07e406980370202329467380d505620c1c952802504910406007849d000e04040ac8c58820303fc0118007020205646234101806e07e409780d505620c1c124851d02b2052462881cb002d034e249815918990066249802301a60064a4e8c9d0562434c0398cbb28961c9a00cc0230d7a049c6ab80d904221c9408c876f028e054c5f9841721a62fda003c0ff001e008c00c8133193232dc0808135189214c40038137092612746568cb9024e0ac439390d30f4221c465541378d7a036465a8cb70d461ae43538caf0b3a15d47d440078a62008c64c80590966126c65c8caf0562147c8698007195504d60078187003104ce00781011015006600786a30d4e006409985a0815303547484019801e006465b80a919ca14ac2538137199d02a600c8cb7001e02a466b8493026a333a054c9ef0151006600c818d182504d62958136803303fc007802303ee00642bb857d026a0a5409d8ca519aa1e340a2c21f190504ee295849b094e331c09bc10101f904d665a849b195d006607f800f026a16a40bf817d0a6214ac23180a917aa439c38f87491cd2006461740a98d7202a209ac00f01fe1ae40548023196a3264259849b094e32e46578cad0562364207fc00f0d461a9c5e080ff174a04d45df85a10aee005c35d86b90d7a14ac07881c100f603645c081cd1d4d04d65e080ff174a07dc00780230a56126c2538bb9176e15f428f90d90fbe3dfc9f38ba302ce05b45d98f8301f904ce24d930081ff03fc5e0800f0d7a05840a98bbf1746005c06c85750aae2ee42498bb681ff1ae45d98133177e03fc2b88017174604d45b840ff801e2ecc14a86a3026e2e8c07f87e10e0d04de0998113030e0602099cbb3052a008c37986bb0dea1ae435e815502b62e8c7c18881073a16f48d481dd106e0e9206dc29704c5016e0118c79052e326a007c05b001e008c851813327b6036c60e8c21183e14642568c17292652e439440db8266008c85186b901b612b40b0815b1f062dc46568cb719663124322949281b7008c09993db001e337c09b8cb5052a036a09bcce50a32054c600852720b646c2099c05b001e2e945df80230d7205840ad8bb31f062dc2055c02319462ec408d8ca080b704bc01190a30d461a9c8f980232146196c35d86b901560934132932f00b602a409b80030d721aec5c28a9900461bcc35486f50de21a9c5c48355220a36c457f84c7057204cc31585e905fa068404e8b78826f1ae406e405b8046428c35d80ab12de124413282cd1fb6003c32d86b90d7a016c6708bc1194e335c64283050a2e0a5c22387a30006194409b88dd13e5016e02d81f70afa008c6698c9f177231f40918519060a0a5c10d40ab801e008c37886bb0dea1ae4055813b024247f412582f9013e31bc2be8c668277008c37890a30cb61bcc35c86bd026e000c4f989c117321b1c30c88dd13ce283c518883d24b2194c242857d19c2329c637830504b21e8a09bc6bb140502ae35c80ab01bb000c4fd40ab8046428c02d800f0de21bd409091fd04960be400a84ad01562eac6358c6f18be31746338c6527b607dc28c8cef20423542055c6bb015500560118a8a801f008c35186b90d7a1a9c2d48015025e168490c8041031a04dc6308c6f18be04840fb8577051247f41b6824b027631ac28c80dd001e319a09bc5a90d461a9c00a812f0b421af435c8023214648640c681c10d7603c432d896f092212f4a47845516fa005c30c836a8247008c09b40158046048c00a8137a7b603745d841238d763074670812317fe005c2b8857519a61244a5d896f18d5048e35c813502a62dc465940158046428c00a8bc102462e9443987fb0ede04dc0a281351745051600b85570aea2edc24b8bb8826b008c0a9814f1f05005609a80232146005443987f90ff61c8c3b7949321c6439c8d8818d028a051c0a4c14902ca054c604414997d605645f3414783da2c420a2c6f30d761bd435e86f1182609bc6568c6117aa053c5c6826512de0274a71401598421aec35c8145028e32dc14a8014828f008c6538153074e300c1448033227632120a2c6a90d721af45b88cb7075e0dbc1b88143a3062db209ac0230d72104409a8ca718422dc465b83af02b20dbc62b8417198504de35e80d90d722dc45468ba5176605640a98ba9174607b408c9442826b104435c8b71004604d45d28bb302b22ea41d9836f297d04d635e80d90d72) (ReplayFast.packedGroup 6 0xe3401c82b48067004401784a90de61aec35e86f1006a00ca017c00700461bc401786928067003c090845500220ae432d8003006500c6008800f175a00145dc82b90de61aec35c86bd0de200945e1803108aa12a40018033024200d64b7904b0a1e538a019c6bb0d72283c50d8a0c80631ae4002800f175a2ee40128bc317761bcc3788bb7006204843448509177a000c26f89e6806300145dc802317621aec37a904b04ca2e843bf82cd019e44a427180530e5e27745d187d3177a23c42598bbe8023001c1038005001e008c37986bb0d521bd435c86f10d4e1c141e6801117622ee45d68bbb176a017c182851b004a2f0c018868904ca4cbc02c8bbd05fa399c39b8bb7024606f426f80b9175100c601186f50de22eac17c8114802301a400886f5000e1bc438282070046016417c8031022a317a018c007040e1bd435483cd006201c40364031806600c401a8bcd24da2fb2038c30500461bd437882f9001e04849ed81830d761ae403587270f420c742088b710e120152036c00f024231e4639830718b600d416792a480b31bd435483cd00461bcc35d86bd0d4e015c4b78265265e1dfca71809d0e6e399a008c0590dea1aa4002800f000e1c141e682070306008c008806927b612f4036807118fa31ec6408c7918fe145c18384df031a08d400081f502c23032038c00f0d761a8c35486b9052e0c14508850d059a1c9c3d0831d08222dc402a93dd073101b600284bd001e001c38280231946327c64e8c9b1912328463a85170612137c0c68235193207d40b08c1080d3001c017c207218d009632780c0802300cc01b803117f249b45ec400f801e14ac01186f50d721bc40088003050e0a2c00e823905f2461c0348a56802347f4003800f0a621c1434480230d761aa437a86b90de2040c1e682f901a2474c837931114b609dc6208c2718be317463184171d55003e00280230d761bd435e86f11fb60a1414491fd05f200740158295022a2eac6358c5f18ce3ac462e8c6100b2145c181837106da302c63181f519de08d439184dd08fe4e5a002c0230d761bd435c86f1000a003c7ed91fd02222eaa007c005001e12845df80230d521bd435c86bd00222ea400c842d0766050ca5f40198e0a001a008c0070e0a03140038201000a4ab4a5f400f8046001400386a30d521bc43498bc300321c145d28bb5001e2eb41c6810b06b2271a007c0230de201b43494005800e008c37880050926127438280111976327406a800f00e61c9c3d0906f10e23132008c023000a12740178ca900220aac14f8c5f1fb631d2008c025004600bc60880070e0a326c01b80710e3e1d24803807b18ea445400881b880f701b4002402f806e001c002849d0e0a0354007802f00d5003e158800e805f1c9c0128005005e01b62988b22805f1e842988007005e31e44389049188500be3d080d50a560c1418e841101fa1e8406a8305063a104435486a3071a14c4003802f10e24ba48248c08805f1ae400ac3af1955001600380232146128424b807b091e00146668cdf006e01b400a811b005e3372036c023194a1aec1328fdb059a28446414005800a01ec2478007005f1c1479784da800b01ec2b880230de2428c24b93db004a1aec37a86b9000a3f6c8fe808300860be43fc87230006296c07a400580464f6c01787f90e4601b400280428107008c85184970de21aec37a86b91fb647f417c800314b631aca6a8c64805f008c9ed86bb010609941668005005e021c0118ca329223282017c0230155001637886f30a12005c01186bb0dea00bc00280370efe32746658c7b1992305c5fc84630a2a0c141208c4c8153008c05480ab993a284463d40a980464f6c0558087942231fca488c808107008c9ed80430242021c0558083024201ac39387a10e3e401c3a48c1b18d231fc5f892f30632324c89d8c37069a324465f8411234d021e01193db1996332428a852680f7008c851849709424f6c35d86b90d7a1244125914912de010c090806b0e521ff490c807a8107008c9ed812100d61ca43fe86bb0d7202aca488c8118d60c1450880a9059a03ba03dcccd19be524466e4025800e008c35d86b90d7a082c2cb801921461284248824b12de00a4090814d069a1c1490c80c501d50066003820b218d003e14b82a3190e3f6c6384007800e03fc02c800f004614c400c84b30936129c0128ca7199e335c67480d5006e10d489682b10e3e1c8439387230e921e8403d8c2102da05cc6018c5701ee244c0f48871282e08cc1a68cc30d9615ec1178333050e431c6428205060a08dc61e8a372202356203dc023194e434c661887102b6315a012c4b3094e126c0b0816d02e601ec06a80251aa60ac439287270f42020c60c8bfb189e21c465e90c7040a06ac61a40839aa61c9c3d087230e3e0ac406a80590a3e2d1c4928c0d181207b44388cef182a381c60740258de61bd43788cd919a2308c0128c0480f7008c64e8c9f18222fcc012c51f0afa021a00cc6a30e0e0064007802508aa1a2426040258d4e1a8c00c859d001e14c400380ff00461ae4012807b010633646748ca921a6404c2ba80d5184631646ff89250ed24bec5c0408380461ae435e84a92432010464e829718ca0a0c63d407b999a12a467340258032003c29880ff0046434c80990c7040a01ec60f8ce5194a315466a82b1004a)))) (q (q (ReplayFast.packedGroup 6 0x49600185908247000c4a741218006280208dc00308a10456001910e8227000c5c0411180062bc2085c003147d04260018a828207000c5a4410180062c6207fc003132903f6001894481f7000c53e40f9800629b207bc00314d103d60018ac681e3000c56a40ef80062822075c003148903960018a3a81b7000c57240d980062bd206ac003156d034e0018a2881a3000c4e940cb8006279a05bc003144102d600189b08157000c4a840a58006270202dc00300b64df405a8b4080b7000c50780a5027a2e54551805b161e40ac3d5883500fa2e6202dc00326fa2d0455180ab07fe00e45cc91570586016c57640b38daa10244738407066a0f64943803d00624d240598071034102ae9d580b701a219ec19080ab018e032c80282e8816f000c1ef8f2d15da2a8c5cc8a0f058602dc5ca40d1859248149d540cf866a008a062d2ed008a031a00cc5ff003103060ff900f15f102fea5b895081771d9c68c40b983aa52d410840ab844606da054c5391f4a1b1c7d7409d8e0e2e643008e9e813300e44fa408788a219ec02f405d8dee4c4a002c00500b9020e00292ce80f700140da4079800a07ca039c0051f4501c60028b3e80db0014985406b800a26b2034c00521ad018e002927880bf00146f7405b800a157a02cc00511fd01360028de2809300146b14043800a1dd2020c0050b1d00de00285de806b001493e4033800a45a2018c005139100be002844c8047001435b4019800a1bf200bc52b002e11bc52185c30bf2436c923867905c9005e2e1846f0bf211a489c86810a56136c2844015803a007c3124011800a0b8485f400f800a374a003cf69000b0014003815d02ea05a40088015096e1294258943f002e003c60f8cdf199a339407b8062802f001c002817502d205740088015094a50fc35386a31bae000c35c89ef1701005600a8011000a001c37886f502d205d40ae86f3180a339c61189f919d100560028007002a1aec353815d0d4600446eb81751fb6000c35c86bd0cb600c424f802f173203c432f92188023001400386f10dea005435d8265009244bc0b48023024a057406f816f1fb61a8c3548ff7071a004200ac007000a05d400c8003000a1aec35c86bd002a00cc00b84a5093231c46688557043a2a3a00bc0190066005c0898007000a0574a5682be8067005400180190226001c00280230d761bd435c86f118da339c25b84a50962337c66a8ccd14b60c0406f816f02ba315460f81e901ee018c6728ff721de026200ac003000e001401186bb0dea1ae4378865b006600d46528c6d005e0a9452d82f90516381c0b783a7002a277a01ac019002e15c40198113000e0014020815d057d00ce002849f0063196c01190a28033001c00c800e805f320c67386b902123352007c00502ea003a00cc007000a1a8c35385a9003212940ae81690b4601045f640198b52000c003800500461bcc35d86a30dea1ae437886a702ba05a45f68bf3180a0a94506862d17f212642d18040802b008c6608ca5082e3152008c00500f2001c0ae817500461bd435c80bf26ad003e0b48c00800f06340028023000e003c25a90a2801f001c65c802319321ae435e8cb5001e4864020829903a63182007c00500461a8c37886a70ae201340a8929d0d25001e00284b1195a12e465a84a5195e12dc659802319321bcc35186f50d721af437886a7017631247c180d90aae09bc0a885a3182648641f7857906262c92002c019000a00c400786a90d72001c8c18b710029001e01180051936003c63c8305176a035402d841101f20c72002c6f50046001421680311fe6001a002c007006218340198689005e06342b88011001e001401186a90d72460ca5f83af27b632cc64c8c2f000232bc6588515060e07c406d403380461bc434985310e2a00c6008800f000e180401186f30d521bd435c86bd0de21a9c01885310a5600cc1e78003006a2e647528689018e17bc837808b016210b401b82451d2d00de01880330d121ae4002800f00062e6465e8c790c9e331201ac007006214ac2988a4709ad00ce00380310a623fda018c0070e0a00cc37986a7002200c42f780070046003c35486f50d7210b45b886150416022ca5f83af193232ac0008131189100ce37986a7002200c42f78f79000d00c6003802f0e0a1844063818d00623ffc0118011001e001435c80c5045652fc1d78cb3193232ac6178001195e2f5418381f1052e145c4ac40318046001c382818d005e1844063800f000a1a8c35486f50d7203cc21694a1097a4f74a5f83af195a326465589ff189200dc20b913a805f131c00380230de2428c32d8011001e1aec35486f50d72000c38284db079e25bc9c6812105f228345078a5b22090046008802f2942001c2f282070de2031c26b8a1d274d00be00380110bca008c37986bb0dea1bc4018802f060204944b7932f09a641144794031800e30c4008402f800e00442f286a3000a1a9c2de85a31a2a0b2494a4011800e081c0078005004600c4019802f0242010c03493db097a031c03587290ffa02a4166801101e6000c0c6817301c900460188069002200cc007802f0242010c01193db00d61ca43fe80a9059a1bc43798509058a2e5c46a402f802200bc0198007040e1a248258023018e03cc0038005097a056c37886f32096144411d86a3001e1aa435c87050596) (q (ReplayFast.packedGroup 6 0xdc59e4053800a1a4c006826500220a2401581af0df60f5c1938ffb208e03a4516805307e201e63748059853a2e1a029c8b50056009c019814d097e49c44af83af02ed004600282c90daa102419a88e9080e01e4a1c8011004e014c8de878100da178c08e4053800a1b5420488e9080e031c01580e9066a22c41c6879f0ef9004636a8409000a23a420382c900f250e406380e9066a0a14458838d02c2460c50a40058022001402986d5017a102419a88e90f020b2420380710bc601b2029c28900210016002867b07b20044059868d05163f7417c4005806200442fb9065000a48c47ed826c800b01fc15980048023431c918840b00220f6401e80531f720164832818f06520cd4042c3d10572171c03ec05b00ef04cc09d80af04fe04949b7924c80a7004486380530d1a00c42f980b107b219ec723840b007a48c40d880570e0e4d7c357813300b60f3c0c1828f034a14e408940578c021bfc2e0813300b602bc14783610225014e863840b002200c403f87070d1a184485685fe8023171c00690c724621a34205807703621a1403e86fb0592258c02f86ff080e09fc061931104021804058813300b6187409d809f010a3e4c811810507aa06bc2488d1b0d6a0ca4029805700221444092813d220227f409b407d836201f47c980859a762e1a03bc68d242e42b403b407d88163eb4103933a80ef0034863840b00ee1bec03e8fad0336081c042933a80ef127c255840b0186258c26b808500fe1c1c98883d500ee409a042c05b03623e4c162833b0116021404f83af055e048475d407183423d840868070810704d4058407d838a13bc26b40698cd601a2038cfa1004501ae4af8069812a01a2027c08902660ebc5b88001009e2e1c128814101a501a609d8069013e01bc0358257274501ae0378b8680d304ec09980690f5620d48ce865f01dd01a609d805b026601a4035865f00e101ae035807181a20634815406b831a520c81580d480d304cc30c80a501ee197c46c405f80fe1c1a023d3a300ce0cb455593ef278e043c007c00f0075005e03893a30266186400b80b10c1a3cbc02d83e5008e019c19683b70576043c33d802108324da4041805f051e25d49e3404780b64e8c02c8051125603049e3401782664e8c00b8849105a01a200bc05b02664e8c038924f098e005c0338b7100d5005e023807d215a016c295801726d24e8c0389231000e4f1c2ee84550a16038c063407d808e005c9b48133274601c432d919d16e220e403587af00ce0d2c0038119278d011e00b81330c3201c414781270c6a20bc41d8e8f00b5005e2e4813327461b4c03886270b86008429f801704e2043c147807d23fe1684023805b0412132409e8e8f0cb6212486387a9105a2dc404890cb1d8e2d5483280a71b2d01f63008017051e04cc9d1807100b6132403e919d105e20e47db87af16e24e642e7407d826601ee32f8b8680e34e8c12b8b8680d740ac3d5883500d301f45c3405d87be17f4034403b83520a3c5e5808700fe4da4058853700b6027402e813b011200ec206807b019901765b893692746019c196828f06fe03ba00dc05d00de19ec1ec80e100e2016c01e840b08122f2c01091e900d60be417f89ed224a475400d83af038d01ae1ec867b280e01bc5e5813b049a024c35a83290d5e0cf404d84550b8601ac2b5409ba7462dc47d8409387b2024a038c3d90cf6038404d807105f1026e04d80e1049a102c02d803d027601bc06f80cd01fd026e007852b01e200b61ec803d00a24cbc4b7815f035e00b404d80570a1503c633d83d90096496a049c09307a503868fe806f017f2dc420480b9875e04e400040718816403202ec1ff201a19ec6ad86930cce19ec03781ff1ab602fc20782950d26196c1f2813b00ba03c408f822d01c21c04382805b00e2067c8da80b1027a093417b82b9017104f6882813589920a3a038c54500e1047e09d805d179603c202ec67b00de07fc6ad80bf0d26196c7dd805b045a1c14070811f05ee017415c86370a25047e1269005220a0bf48b884c71fde0d3a078c13b0cf607fc6ad86930cb6047c00e805b018e0384078824d128d047e09d867b00de07fc6ad80bf081e1a4c32d807f00b63ffc078824d05ee251c1de89e51abe00ac09f8033218a4cd2078c06f0cf6037c6d8811b07e5037e9d180c1824e17749b440bf9ab607fc037867b07b202fc11680e101820bf412682b901b7016c01e813b21ee36c205fc1ff044a031a037c06f00b5020606f81ac80df093c09d83dd064219ec03790ad0cb602048d6811f009501be19080db1d460e3c07883e507ba093c09d867b00de1a4c32d88a30f5604cc30d83a7027a030c58a9299026a02fc07c80f706be029205fc0bf282250dc06a413da06603c206dc67b0642089c11580da823f0ae408f40f1a2ae08ac8ab83210cf628f406dc3dd007200fa037c3dd064219ec298903322ae036c037803e81b70a8481840bf817e14f401080b1049e04ec30d80ef0226036c29c86cb065642bc3a840bf93d6472c078824f02760b0c0994003800602fa05cc003017104ee0018b94813b000c04e40878006021a057c003015d013e001804e80c3000c030400b8006002a09cc00304a50236001808c80ab000c02a4137800605aa09ac003027104ce0018b988263000c96b412f80062aba093c003157d) (ReplayFast.packedGroup 6 0x19ec344868b005a4254437804b05720254194866b00f90016001806b00620f6400086670cf600142ff80990012002c79787070d121a2c30885db018e4a1c04080f3067a023c0a6812d00c9002e001806b00160002004c00300d60004004800b8cd6006a004c67b000601ac1ec8031000a17fc0948ae10572026400087070d1218448dc8301049a19ac06d4005800219ac33d800300d60f64a0380b100420004333801b00de015c38340038002199c32d82950166035c050895f026604ec0028009005e000c0069139024e002c957400d8cb6115425692af054e002e41c806727464da43d7941080130004333813b0bea19ec000865b0d120314061809708f6257451640058002199c00280b3052a035c32d895f02760284017824d0d121a2c1a8809705ae02c409980af25da239c3008036800b02cc06b80010cb6199c4af813b0142002422a868900090026058918d051d001633d800b01420004333895f027604cc05980d70cb60024002800d097a16a42e1812522aa2072006c0b301ae257c09980010cce04ec050867b0016001414a865b005e000c12680b1015e124401984a1003e112c6b089ed0df6019c2df8fe70ace2d62005c12b08320062004c4d701660a5406b800112be028415480b1094a4494000865b0cce04ec01781330972000c00284c91b5a05740b4816f0e3635e459b825d1b0235ec22b81151b19001606c80cb021216ec0804001800201ac36a8937000201ac14a805b001a04ec00b80050012019c0f3810e801300040358009206d0016000806b001200149d184031479001600b8001025e03e403586d5058e003400280b1052a0aa405581850016398a00bc00100d6035c9d180090cf6016c099861d000a02c4000806b003a0f944738601004a005c0618dc500ce0cb4015803f023606140548b39020500ae000802500d6035c01d4025801242b200ec009215a000403580d700b6003400280b1003a048c42787c1008d0076002800100d6035c041805a802f002433d80ac801b0004012806a80130004035800d017a002419192ed11cd0036000806b0daa24dc000806b027600346e28fa7002d003601e802b061e0014020801d25c60032020c13b00b6000407c80b7013e1e4200ec00100d60a5436a813b00b60014058801d0276019c0f380eb04ce03f200ec005024a0004035805b01621b5414a92ed013a010402e801c8083042c06c81e7021100f6002800100d61b5414a80d706460b5c2e3900d25da04a44738601040e00f483f803a805700ac010800100d61b5406b8bcb0646001414a92ed11ce180449b803d816204cc09d805b015e01ec01780378006019c9d1832d030a0d5405480dc805f019c68893a28057171c000830f00d60a5404f8060801704ec099865f0cc607440c28054800b000403580050be60314061802b00163e9c191804313ee0f8a015c06b22b6009605180bc801700040358005018a030c073800b02560094797400b800201ac062800b0cf62ab2005c00b000201ac36a80050a8201b406280c301ce00942f986930056073c05d85ef0ace05548a481db070500ae000806b0daa00142a080c5018627dc0244025800201ac36a800508061c1468f84d500c60d9c0124005800a19dc2e3805b0cf61be409d800100d60a54796801d80ce043c0f393a28023005c09d4005800a002e000806b0022002c473401180024344035400b8c22431a002c00100d61b543498005017a00443068611018e2764071800b050a01b4125801d0056113c2eb84bf145a11fa005c0110d26000400281bf011a000403582950daa1a4c1878005017a004430889d90756002a008c00100d61b54002925711ce00941b68010804b1ba404640118d26000403586d511ce10344ec8005017a0c3c14a800b07560036000806b24ae0232005c2650dd20a740e8805b013e02946e380b4800b1a4c000806b06464bb4022900c80030014000867b0d264034205800b0c22017a005c001000a19ec349900d2462002c50a85c3000a000433d8693201a48c4159840b064600f41ec807f012a024c19493110109002e00080050cf61a4c80692310566102c191803d07b20dec005807f012a024c044832926221ba41e8805b057201da005c001000a19ec349900d24620acc144818d06f64aec05c400180fe004400086b5006a0b24006802f0cf200dc0058024806f1bdc01c804c80171c34132811701121ba400581330276027c32f81311b2900be0028693005e3fec4ec801100021ad401a802f001a00962e38024805f00143498aa715020c94988402584ca0ebc02c40018022001401b82c51c4e00340298693064e3fec07480ed000200cc01783f10c4a008c020926f02fd000601b82c51c4e0034132811700220a1c2e3809f075e3ae475f80250001014e0068037058a389c00882870df248fc063805301d201e2029c6f9006e001491f82c9001a255c03880c7058a0f3433c86f71c4e00441438705011606cc891803300ea0b240299241097d025604993f1018d024e92d8706806f007400880050512003401b8a810e0e102c063808b0d26276403cc07927aa0eba03cc26500f1022e002800d04ca004414482c90cf21a1c053805301121ba41578b868113041c1d7405384ca03cc69d8b870dce05cc37440378e0a0b2401b86f900a500de015801d079a))) (q (ReplayFast.packedGroup 4 0x1fc0028667010e006c09d80b10e0e016c30093690e3a0a3a004c00300160b244af80090006002c832801300fe001c08081a9010e006c058805b0a6e0272005c95f0012000c007800100d20a544af8009022203ec099865b01ca02f409d86191ebd0026001800100de0b2403484030d1628f2002c2c900070034002806b0016014400180090002196c333866b026604ec04f8619233a20e43d793a3278e043c147875120aa03d2006c95f00122e1a005c0010cd60014035800b00120a2405f400b80be002c000866b001200141d7400b80160014035800300023eb434486830df60034061895f0cce02c400180090002196c02d813b013e04f45039104801b185490180010cce0024008400b81620024002806b000600049c49349040e0684280802700520cf426d800b00fe01c401a8023058a031c8ad804f0c76032402d818d1d763adc6f283531d42381426587888017002c10386ff00e1002e004800522b60eba004c00500d6000401c8170800b000400180bd0cd6027c09d805b000a1b5432d86890d1601cc6d882b908020f8c204833511d224c4203934900e2031c03680cf00a222c41c6801502b2029c5fe4005800602f414a80010cb61bec335805b0276027c6d882b9077e3cb4017400380fe0004333800300d60f640028e7700a2) (q (ReplayFast.packedGroup 1 0x19ac00480010cb604cc0028069000602f409d829508224e8c087825912e60242001c005001210440078002800b002420880030352000432d800720ca) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37871 : (runProg 6 (evenMask 217) (s37871,get4 s37871 0) p37871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h48 h64 h69 h76 h84 h90 h100 h112 h119 h120 h127
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u55 := (R u119 Z2825 119)
  have u117 := (R u127 (R u120 (R u119 Z2853 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2856 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2859 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2860 119) 120) 127)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s37871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z740 71),(R Z5170 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1585,Z6154,Z1585,Z1585⟩,⟨Z2401,Z7202,Z2401,Z2401⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4086,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,(R (R Z5369 u90 90) u117 117),Z943,Z943⟩,⟨Z1765,Z6430,Z1765,Z1765⟩,⟨(R u126 Z2818 126),Z7442,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4623 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1128,(R (R Z5559 u48 48) u112 112),Z1128,Z1128⟩,⟨Z1965,Z6737,Z1965,Z1965⟩,⟨(R u127 (R u119 Z3255 119) 127),Z7630,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨(R u76 Z598 76),Z5015,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1387,(R (R Z5800 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2209,Z6928,Z2209,Z2209⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3750,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z787,(R Z5206 u90 90),Z787,Z787⟩,⟨Z1638,Z6222,Z1638,Z1638⟩,⟨(R u121 Z2541 121),Z7244,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z295 u69 69),Z4199,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z981,(R (R (R (R Z5398 u48 48) u90 90) u112 112) u115 115),Z981,Z981⟩,⟨(R u100 Z1852 100),Z6510,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7502,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4907 u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u120 Z1223 120),(R Z5613 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2030,Z6799,Z2030,Z2030⟩,⟨Z3352,Z7716,Z3352,Z3352⟩⟩,⟨⟨(R Z647 u69 69),(R Z5052 u117 117),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1409,Z5954,Z1409,Z1409⟩,⟨Z2238,Z6961,Z2238,Z2238⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),(R (R Z5270 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z6294,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,Z7295,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z319 71),(R Z4306 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1054,Z5437,Z1054,Z1054⟩,⟨(R u100 Z1868 100),Z6586,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u57 Z3020 57),Z7532,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4931,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1302,(R Z5648 u117 117),Z1302,Z1302⟩,⟨(R u121 Z2115 121),Z6867,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3390,Z7761,Z3390,Z3390⟩⟩,⟨⟨Z683,(R (R Z5086 u84 84) u90 90),Z683,Z683⟩,⟨Z1479,Z6018,Z1479,Z1479⟩,⟨(R u100 Z2282 100),Z7027,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,(R Z5318 u90 90),Z909,Z909⟩,⟨(R Z1738 u36 36),Z6362,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2675,Z7340,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4441 u48 48) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1104,(R (R (R Z5489 u48 48) u112 112) u115 115),Z1104,Z1104⟩,⟨Z1928,Z6678,Z1928,Z1928⟩,⟨Z3091,Z7589,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z582 76),(R Z4961 u115 115),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1364,Z5766,Z1364,Z1364⟩,⟨Z2171,Z6897,Z2171,Z2171⟩,Z3452⟩,⟨⟨Z703,(R Z5138 u84 84),Z703,Z703⟩,⟨(R u126 Z1546 126),Z6086,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2332,Z7082,Z2332,Z2332⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3715,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z748 71),(R (R (R Z5176 u48 48) u84 84) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1592 127),Z6174,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2426 u48 48) u63 63),Z7208,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩⟩,⟨⟨Z269,(R Z4107 u117 117),Z269,Z269⟩,⟨(R (R (R Z968 u84 84) u87 87) u115 115),(R Z5376 u90 90),(R (R (R Z968 u84 84) u87 87) u115 115),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,⟨(R Z1788 u36 36),Z6450,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u120 (R u119 Z2910 119) 120),Z7475,(R u120 (R u119 Z2910 119) 120),(R u120 (R u119 Z2910 119) 120)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4651 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5568 u48 48) u112 112) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1971,Z6753,Z1971,Z1971⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7650,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z621,(R Z5025 u117 117),Z621,Z621⟩,⟨Z1391,(R Z5812 u117 117),Z1391,Z1391⟩,⟨Z2222,Z6938,Z2222,Z2222⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z798,Z5220,Z798,Z798⟩,⟨(R Z1654 u128 128),Z6242,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2563,Z7272,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z302 7),(R Z4255 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z985,(R Z5406 u90 90),Z985,Z985⟩,⟨(R u100 Z1856 100),Z6526,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u121 Z2953 121),Z7512,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4915 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1235,(R Z5621 u117 117),Z1235,Z1235⟩,⟨(R (R (R Z2056 u36 36) u48 48) u56 56),Z6807,(R (R (R Z2056 u36 36) u48 48) u56 56),(R (R (R Z2056 u36 36) u48 48) u56 56)⟩,⟨Z3359,Z7728,Z3359,Z3359⟩⟩,⟨⟨Z652,(R Z5063 u84 84),Z652,Z652⟩,⟨Z1427,Z5970,Z1427,Z1427⟩,⟨Z2242,Z6980,Z2242,Z2242⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3805,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z856 65),Z5279,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),Z6310,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2612,Z7301,Z2612,Z2612⟩⟩,⟨⟨Z334,Z4339,Z334,Z334⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5457 u48 48) u112 112),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1879,Z6606,Z1879,Z1879⟩,⟨(R u57 Z3033 57),Z7553,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z532,(R (R (R Z4945 u48 48) u90 90) u112 112),Z532,Z532⟩,⟨(R (R Z1313 u30 30) u58 58),Z5723,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z6885,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3422,Z7783,Z3422,Z3422⟩⟩,⟨⟨Z687,(R Z5096 u84 84),Z687,Z687⟩,⟨Z1487,Z6038,Z1487,Z1487⟩,⟨Z2295,Z7058,Z2295,Z2295⟩,Z3611⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5325 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1743,Z6378,Z1743,Z1743⟩,⟨(R u100 Z2706 100),Z7360,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4454 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1110,Z5497,Z1110,Z1110⟩,⟨(R (R Z1949 u46 46) u54 54),Z6702,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z3119 u128 128),Z7593,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u76 Z586 76),Z4977,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1369,(R (R Z5772 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2185,Z6910,Z2185,Z2185⟩,Z3469⟩,⟨⟨(R u7 Z710 7),(R Z5148 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1555,Z6106,Z1555,Z1555⟩,⟨(R Z2342 u125 125),Z7096,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z758,(R Z5195 u90 90),Z758,Z758⟩,⟨Z1606,Z6190,Z1606,Z1606⟩,⟨(R u127 Z2443 127),Z7217,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z286,(R Z4135 u84 84),Z286,Z286⟩,⟨Z973,(R (R (R Z5383 u48 48) u90 90) u112 112),Z973,Z973⟩,⟨(R (R Z1817 u103 103) u115 115),Z6470,(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,⟨(R u120 Z2923 120),Z7490,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨Z436,(R (R (R Z4659 u48 48) u112 112) u117 117),Z436,Z436⟩,⟨Z1183,(R (R Z5601 u48 48) u112 112),Z1183,Z1183⟩,⟨Z1975,Z6767,Z1975,Z1975⟩,⟨Z3322,Z7674,Z3322,Z3322⟩⟩,⟨⟨Z629,(R (R (R Z5037 u48 48) u112 112) u115 115),Z629,Z629⟩,⟨Z1395,(R (R (R Z5838 u48 48) u112 112) u115 115),Z1395,Z1395⟩,⟨Z2228,Z6942,Z2228,Z2228⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),Z5237,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1658 u128 128),Z6258,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7278,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4271 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z989,Z5421,Z989,Z989⟩,⟨(R u100 Z1860 100),Z6546,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u121 Z2961 121),Z7517,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4921 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1248 57),(R (R (R Z5633 u48 48) u112 112) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6816,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨Z3376,Z7748,Z3376,Z3376⟩⟩,⟨⟨Z663,(R Z5071 u84 84),Z663,Z663⟩,⟨Z1447,Z5986,Z1447,Z1447⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z6995,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z875,(R (R Z5292 u48 48) u112 112),Z875,Z875⟩,⟨(R u65 Z1704 65),Z6326,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,Z7309,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z338 7),Z4391,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1079,(R Z5468 u115 115),Z1079,Z1079⟩,⟨Z1902,Z6622,Z1902,Z1902⟩,⟨(R u121 Z3048 121),Z7572,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4950 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1347,(R (R Z5736 u48 48) u112 112),Z1347,Z1347⟩,⟨Z2131,Z6889,Z2131,Z2131⟩,⟨Z3428,Z7823,Z3428,Z3428⟩⟩,⟨⟨Z692,(R Z5109 u84 84),Z692,Z692⟩,⟨(R Z1497 u125 125),Z6054,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7064,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3868,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z922,(R Z5342 u90 90),Z922,Z922⟩,⟨(R u100 Z1750 100),Z6394,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z7398,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),Z4554,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1118,Z5519,Z1118,Z1118⟩,⟨Z1953,Z6717,Z1953,Z1953⟩,⟨(R u126 Z3204 126),Z7613,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4984 u48 48) u112 112),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1375,(R (R Z5779 u115 115) u117 117),Z1375,Z1375⟩,⟨Z2189,Z6918,Z2189,Z2189⟩,Z3475⟩,⟨⟨(R u7 Z719 7),(R (R Z5153 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1575 u63 63),Z6122,(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R Z2347 u125 125),Z7146,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z782 u48 48),(R (R (R Z5201 u48 48) u90 90) u112 112),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u64 Z1616 64),Z6206,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u57 Z2509 57),Z7232,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z290,(R (R Z4170 u84 84) u115 115),Z290,Z290⟩,⟨Z977,(R Z5388 u90 90),Z977,Z977⟩,⟨(R u100 Z1848 100),Z6494,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2941 57),Z7495,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z459,(R Z4702 u115 115),Z459,Z459⟩,⟨(R Z1205 u56 56),Z5606,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u7 Z1986 7),Z6791,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3327,Z7693,Z3327,Z3327⟩⟩,⟨⟨Z638,(R Z5043 u117 117),Z638,Z638⟩,⟨Z1401,(R (R (R Z5845 u48 48) u112 112) u115 115),Z1401,Z1401⟩,⟨Z2234,Z6955,Z2234,Z2234⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z840 65),(R Z5243 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1668 1),Z6274,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2589,Z7285,Z2589,Z2589⟩⟩,⟨⟨(R u7 Z314 7),(R Z4283 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,Z5432,Z1023,Z1023⟩,⟨(R u100 Z1864 100),Z6562,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7524,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z519,Z4927,Z519,Z519⟩,⟨(R u121 Z1277 121),(R Z5639 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z6835,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3384,Z7754,Z3384,Z3384⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5079 u84 84) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6002,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u76 Z2272 76),Z7002,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,(R Z5298 u115 115),Z882,Z882⟩,⟨(R Z1733 u36 36),Z6342,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2639 u55 55),Z7325,(R Z2639 u55 55),(R Z2639 u55 55)⟩⟩,⟨⟨(R u7 Z342 7),Z4430,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5475,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6646,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z3071,Z7583,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z578 76),Z4956,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1358,(R (R Z5754 u48 48) u112 112),Z1358,Z1358⟩,⟨(R (R Z2157 u46 46) u58 58),Z6893,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3445,Z7838,Z3445,Z3445⟩⟩,⟨⟨Z699,(R Z5118 u84 84),Z699,Z699⟩,⟨(R u126 Z1535 126),Z6070,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2323,Z7074,Z2323,Z2323⟩,Z3642⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4063,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z938,(R (R Z5347 u90 90) u115 115),Z938,Z938⟩,⟨(R u100 Z1754 100),Z6414,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7412,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4594 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1124,Z5545,Z1124,Z1124⟩,⟨Z1957,Z6732,Z1957,Z1957⟩,⟨(R u126 Z3208 126),Z7621,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z594 76),Z5003,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1379,Z5794,Z1379,Z1379⟩,⟨Z2198,Z6924,Z2198,Z2198⟩,Z3500⟩,⟨⟨(R u7 Z725 7),(R (R Z5160 u84 84) u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1579 u63 63),Z6138,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2391 126),Z7163,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1586 127),Z6158,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2422 u48 48) u63 63),Z7203,(R (R Z2422 u48 48) u63 63),(R (R Z2422 u48 48) u63 63)⟩⟩,⟨⟨Z247,(R (R Z4094 u48 48) u112 112),Z247,Z247⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5371 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1779,Z6434,Z1779,Z1779⟩,⟨(R u120 (R u119 Z2905 119) 120),Z7446,(R u120 (R u119 Z2905 119) 120),(R u120 (R u119 Z2905 119) 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4627,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),Z5564,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1966,Z6746,Z1966,Z1966⟩,⟨(R u127 Z3256 127),Z7641,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z599,(R Z5016 u115 115),Z599,Z599⟩,⟨Z1388,(R Z5802 u115 115),Z1388,Z1388⟩,⟨Z2210,Z6932,Z2210,Z2210⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3752,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z790 76),Z5213,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1640,Z6226,Z1640,Z1640⟩,⟨(R u121 Z2542 121),Z7255,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4226 u48 48) u112 112),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z982,(R (R (R (R Z5399 u48 48) u90 90) u112 112) u117 117),Z982,Z982⟩,⟨(R u100 Z1853 100),Z6514,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2949 121),Z7503,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4910 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u120 Z1224 120),Z5615,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2052 u36 36) u48 48),Z6800,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z3353,Z7719,Z3353,Z3353⟩⟩,⟨⟨(R Z649 u69 69),(R Z5059 u84 84),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1412,Z5958,Z1412,Z1412⟩,⟨Z2239,Z6969,Z2239,Z2239⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3792,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z851 65),(R Z5273 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z6298,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,Z7297,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z320 71),Z4315,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5438 u115 115),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u100 Z1869 100),Z6590,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u57 Z3021 57),Z7547,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4933 u117 117),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5710 u48 48) u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z6870,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3412,Z7764,Z3412,Z3412⟩⟩,⟨⟨Z684,(R Z5088 u84 84),Z684,Z684⟩,⟨Z1481,Z6022,Z1481,Z1481⟩,⟨(R u100 (R u76 Z2283 76) 100),Z7032,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5320 u48 48) u90 90) u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1739 100),Z6366,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2681,Z7341,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4442 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1105,(R (R (R Z5490 u48 48) u112 112) u117 117),Z1105,Z1105⟩,⟨Z1931,Z6682,Z1931,Z1931⟩,⟨(R Z3095 u58 58),Z7590,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4962 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1365,(R (R Z5768 u48 48) u112 112),Z1365,Z1365⟩,⟨Z2177,Z6898,Z2177,Z2177⟩,Z3454⟩,⟨⟨Z704,(R (R (R Z5141 u48 48) u84 84) u112 112),Z704,Z704⟩,⟨(R Z1547 u90 90),Z6090,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2334,Z7084,Z2334,Z2334⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z749 71),(R (R Z5178 u84 84) u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1595 127),Z6178,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2427 u63 63),Z7210,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z270,(R Z4123 u84 84),Z270,Z270⟩,⟨(R (R Z969 u87 87) u115 115),(R (R Z5377 u90 90) u115 115),(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨(R Z1789 u36 36),Z6454,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u120 (R u119 Z2911 119) 120),Z7479,(R u120 (R u119 Z2911 119) 120),(R u120 (R u119 Z2911 119) 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4654 u48 48) u112 112) u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),(R (R Z5570 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1972,Z6762,Z1972,Z1972⟩,⟨Z3317,Z7653,Z3317,Z3317⟩⟩,⟨⟨Z625,Z5027,Z625,Z625⟩,⟨Z1392,(R (R Z5817 u48 48) u112 112),Z1392,Z1392⟩,⟨Z2223,Z6939,Z2223,Z2223⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z801 76),(R (R Z5228 u48 48) u112 112),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1655 u128 128),Z6246,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2564,Z7273,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z303 7),(R Z4259 u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z986,(R (R (R Z5408 u90 90) u115 115) u117 117),Z986,Z986⟩,⟨(R u100 Z1857 100),Z6534,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2955 121),Z7513,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4916 u84 84) u115 115),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1239 57),Z5623,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6808,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨Z3372,Z7739,Z3372,Z3372⟩⟩,⟨⟨Z653,(R Z5064 u84 84),Z653,Z653⟩,⟨(R u76 Z1430 76),Z5974,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2245,Z6990,Z2245,Z2245⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z859,Z5283,Z859,Z859⟩,⟨(R u65 Z1700 65),Z6314,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2616,Z7302,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4342 u48 48) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5458,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z1885,Z6610,Z1885,Z1885⟩,⟨(R u57 Z3034 57),Z7557,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z535,(R Z4946 u90 90),Z535,Z535⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5732 u48 48) u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6886,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3424,Z7787,Z3424,Z3424⟩⟩,⟨⟨Z689,(R (R Z5097 u84 84) u115 115),Z689,Z689⟩,⟨Z1490,Z6042,Z1490,Z1490⟩,⟨Z2310,Z7060,Z2310,Z2310⟩,Z3613⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3863,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z915 u90 90),(R (R (R Z5333 u48 48) u90 90) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1744,Z6382,Z1744,Z1744⟩,⟨(R u120 (R u100 Z2709 100) 120),Z7364,(R u120 (R u100 Z2709 100) 120),(R u120 (R u100 Z2709 100) 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4462,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1112,(R Z5501 u115 115),Z1112,Z1112⟩,⟨(R (R Z1950 u46 46) u54 54),Z6713,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z3120 u128 128),Z7594,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z587 76),Z4980,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1370,(R Z5774 u115 115),Z1370,Z1370⟩,⟨Z2186,Z6911,Z2186,Z2186⟩,Z3470⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5150 u48 48) u84 84) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1558,Z6110,Z1558,Z1558⟩,⟨(R Z2344 u125 125),Z7097,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z761,(R Z5197 u90 90),Z761,Z761⟩,⟨Z1611,Z6194,Z1611,Z1611⟩,⟨(R u127 Z2446 127),Z7222,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z287,(R (R (R Z4162 u48 48) u84 84) u112 112),Z287,Z287⟩,⟨Z974,(R Z5384 u90 90),Z974,Z974⟩,⟨(R u100 Z1845 100),Z6474,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R u120 Z2930 120) u128 128),Z7491,(R (R u120 Z2930 120) u128 128),(R (R u120 Z2930 120) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4666 u48 48) u112 112),Z440,Z440⟩,⟨Z1187,Z5602,Z1187,Z1187⟩,⟨Z1976,Z6779,Z1976,Z1976⟩,⟨Z3323,Z7683,Z3323,Z3323⟩⟩,⟨⟨Z631,(R (R (R Z5038 u48 48) u112 112) u117 117),Z631,Z631⟩,⟨Z1396,(R (R (R Z5839 u48 48) u112 112) u117 117),Z1396,Z1396⟩,⟨Z2230,Z6946,Z2230,Z2230⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),Z5238,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z6262,Z1659,Z1659⟩,⟨(R Z2584 u58 58),Z7279,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4275 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z990,Z5423,Z990,Z990⟩,⟨(R u100 Z1861 100),Z6550,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u121 Z2962 121),Z7518,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4922,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 Z1250 57),(R (R (R Z5634 u48 48) u112 112) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2083,Z6829,Z2083,Z2083⟩,⟨Z3378,Z7749,Z3378,Z3378⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5075 u84 84) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1458,Z5990,Z1458,Z1458⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),Z6996,(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z877,(R (R (R Z5293 u48 48) u112 112) u115 115),Z877,Z877⟩,⟨Z1706,Z6330,Z1706,Z1706⟩,⟨(R Z2634 u55 55),Z7316,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4394 u48 48) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1082,(R Z5469 u117 117),Z1082,Z1082⟩,⟨(R (R Z1919 u69 69) u103 103),Z6634,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7578,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u76 Z575 76),Z4952,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1349,(R Z5738 u115 115),Z1349,Z1349⟩,⟨Z2136,Z6890,Z2136,Z2136⟩,⟨Z3430,Z7825,Z3430,Z3430⟩⟩,⟨⟨Z693,(R Z5113 u84 84),Z693,Z693⟩,⟨(R Z1498 u125 125),Z6058,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7068,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3875,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z924,(R Z5343 u90 90),Z924,Z924⟩,⟨(R u100 Z1751 100),Z6402,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7400,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z386,(R (R Z4562 u48 48) u112 112),Z386,Z386⟩,⟨Z1119,(R (R Z5535 u48 48) u112 112),Z1119,Z1119⟩,⟨Z1954,Z6718,Z1954,Z1954⟩,⟨(R u126 Z3205 126),Z7614,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z591 76),Z4985,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1376,(R Z5781 u115 115),Z1376,Z1376⟩,⟨Z2193,Z6919,Z2193,Z2193⟩,Z3488⟩,⟨⟨(R u7 Z720 7),(R Z5155 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1576 u63 63),Z6126,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u126 Z2380 126),Z7147,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z783 u12 12) u48 48),(R Z5202 u90 90),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1623,Z6210,Z1623,Z1623⟩,⟨(R u57 Z2512 57),Z7234,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z292,(R (R Z4175 u84 84) u117 117),Z292,Z292⟩,⟨Z978,(R (R (R Z5390 u48 48) u90 90) u112 112),Z978,Z978⟩,⟨(R u100 Z1849 100),Z6498,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2945 57),Z7497,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z460,(R Z4904 u84 84),Z460,Z460⟩,⟨(R Z1206 u56 56),(R (R Z5610 u48 48) u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1990 7),Z6793,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3339,Z7695,Z3339,Z3339⟩⟩,⟨⟨Z641,Z5045,Z641,Z641⟩,⟨Z1403,(R (R (R Z5848 u48 48) u112 112) u117 117),Z1403,Z1403⟩,⟨Z2235,Z6957,Z2235,Z2235⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),Z5245,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1669 1),Z6278,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2590,Z7288,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4286 u48 48) u90 90) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1032,Z5433,Z1032,Z1032⟩,⟨(R u100 Z1865 100),Z6570,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7525,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z520 76),Z4928,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1279 121),Z5641,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),Z6837,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3385,Z7755,Z3385,Z3385⟩⟩,⟨⟨Z679,(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),Z679,Z679⟩,⟨(R (R Z1472 u30 30) u61 61),Z6006,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u100 Z2276 100),Z7018,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3840,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z885,Z5301,Z885,Z885⟩,⟨(R Z1734 u36 36),Z6350,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2666,Z7332,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z343 7),Z4431,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5479,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6654,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u64 Z3088 64),Z7584,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u76 Z579 76),Z4957,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1359,Z5755,Z1359,Z1359⟩,⟨(R (R Z2159 u46 46) u58 58),Z6894,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3446,Z7844,Z3446,Z3446⟩⟩,⟨⟨Z700,(R (R (R Z5120 u48 48) u84 84) u112 112),Z700,Z700⟩,⟨(R u126 Z1536 126),Z6074,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2325,Z7075,Z2325,Z2325⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4067,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z940,(R (R Z5348 u90 90) u117 117),Z940,Z940⟩,⟨Z1755,Z6418,Z1755,Z1755⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7413,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4595 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1125,Z5549,Z1125,Z1125⟩,⟨Z1959,Z6733,Z1959,Z1959⟩,⟨(R u126 Z3209 126),Z7623,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z595 76),(R Z5008 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1381,(R (R Z5796 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2204,Z6925,Z2204,Z2204⟩,Z3501⟩,⟨⟨(R u71 Z733 71),(R Z5163 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1580,Z6142,Z1580,Z1580⟩,⟨(R u126 Z2393 126),Z7168,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),(R (R (R (R Z5173 u48 48) u84 84) u112 112) u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1589 127),Z6162,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2423 u48 48),Z7205,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨Z267,(R (R Z4095 u48 48) u112 112),Z267,Z267⟩,⟨(R (R (R Z966 u84 84) u87 87) u115 115),(R Z5373 u90 90),(R (R (R Z966 u84 84) u87 87) u115 115),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,⟨Z1782,Z6438,Z1782,Z1782⟩,⟨(R u120 (R u119 Z2907 119) 120),Z7451,(R u120 (R u119 Z2907 119) 120),(R u120 (R u119 Z2907 119) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4635 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),(R (R Z5566 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1968,Z6750,Z1968,Z1968⟩,⟨(R u127 (R u119 Z3257 119) 127),Z7645,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨Z609,(R Z5017 u117 117),Z609,Z609⟩,⟨Z1389,Z5805,Z1389,Z1389⟩,⟨Z2217,Z6933,Z2217,Z2217⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3753,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z795 76),(R (R Z5215 u48 48) u112 112),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1643,Z6234,Z1643,Z1643⟩,⟨(R (R Z2556 u115 115) u117 117),Z7266,(R (R Z2556 u115 115) u117 117),(R (R Z2556 u115 115) u117 117)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4227 u48 48) u112 112),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z983,(R (R (R Z5401 u48 48) u90 90) u112 112),Z983,Z983⟩,⟨(R u100 Z1854 100),Z6518,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 Z2951 121),Z7506,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4913 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u120 Z1228 120),(R (R Z5618 u48 48) u112 112),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6802,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3355,Z7723,Z3355,Z3355⟩⟩,⟨⟨(R Z650 u69 69),(R Z5060 u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1415 u12 12),Z5962,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2240,Z6972,Z2240,Z2240⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3801,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z853 65),Z5275,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),Z6302,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,Z7299,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z327 71),Z4318,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5439 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u100 Z1870 100),Z6594,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u57 Z3022 57),Z7548,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4935,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5713 u117 117),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z6879,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3413,Z7766,Z3413,Z3413⟩⟩,⟨⟨Z685,(R Z5093 u84 84),Z685,Z685⟩,⟨Z1484,Z6030,Z1484,Z1484⟩,⟨(R u76 Z2284 76),Z7054,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5321 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1740 100),Z6370,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u120 Z2703 120),Z7347,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4443 u48 48) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1107,(R (R Z5492 u48 48) u112 112),Z1107,Z1107⟩,⟨Z1937,Z6690,Z1937,Z1937⟩,⟨Z3117,Z7591,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z584 76),Z4964,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1366,(R (R (R Z5769 u48 48) u112 112) u115 115),Z1366,Z1366⟩,⟨Z2180,Z6899,Z2180,Z2180⟩,Z3456⟩,⟨⟨Z705,(R (R Z5143 u84 84) u115 115),Z705,Z705⟩,⟨Z1553,Z6094,Z1553,Z1553⟩,⟨Z2336,Z7085,Z2336,Z2336⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z751 71),(R Z5181 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1598 127),Z6182,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2439 127),Z7211,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z271,(R (R Z4127 u84 84) u90 90),Z271,Z271⟩,⟨Z971,(R (R Z5378 u90 90) u117 117),Z971,Z971⟩,⟨(R Z1790 u36 36),Z6462,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u120 (R u119 Z2914 119) 120),Z7484,(R u120 (R u119 Z2914 119) 120),(R u120 (R u119 Z2914 119) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4655 u48 48) u112 112) u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),Z5575,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1973,Z6764,Z1973,Z1973⟩,⟨Z3318,Z7654,Z3318,Z3318⟩⟩,⟨⟨Z626,Z5034,Z626,Z626⟩,⟨Z1393,(R (R (R Z5818 u48 48) u112 112) u115 115),Z1393,Z1393⟩,⟨Z2224,Z6940,Z2224,Z2224⟩,Z3522⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3763,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z808 u112 112),Z5233,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1656 u128 128),Z6250,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2576,Z7274,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z304 7),(R Z4262 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z987,(R (R Z5410 u90 90) u115 115),Z987,Z987⟩,⟨(R u100 Z1858 100),Z6538,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u121 Z2956 121),Z7515,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4917 u84 84) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u57 Z1242 57),(R (R Z5625 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2069 100),Z6811,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3373,Z7742,Z3373,Z3373⟩⟩,⟨⟨Z654,(R (R (R Z5066 u48 48) u84 84) u112 112),Z654,Z654⟩,⟨(R u76 Z1439 76),Z5978,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z6993,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3808,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z864,(R (R Z5285 u48 48) u112 112),Z864,Z864⟩,⟨(R u65 Z1701 65),Z6318,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2617,Z7303,Z2617,Z2617⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4343 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,Z5462,Z1076,Z1076⟩,⟨Z1893,Z6614,Z1893,Z1893⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7568,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z545,(R (R Z4947 u90 90) u115 115),Z545,Z545⟩,⟨Z1341,(R (R (R Z5733 u48 48) u112 112) u115 115),Z1341,Z1341⟩,⟨(R u121 Z2126 121),Z6887,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3425,Z7792,Z3425,Z3425⟩⟩,⟨⟨Z690,(R Z5100 u84 84),Z690,Z690⟩,⟨(R Z1495 u125 125),Z6046,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2313,Z7061,Z2313,Z2313⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3864,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5338 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1746,Z6386,Z1746,Z1746⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7384,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4526 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,(R Z5504 u117 117),Z1114,Z1114⟩,⟨Z1951,Z6715,Z1951,Z1951⟩,⟨Z3121,Z7595,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z588 76),Z4981,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1372,(R Z5775 u117 117),Z1372,Z1372⟩,⟨Z2187,Z6912,Z2187,Z2187⟩,Z3471⟩,⟨⟨(R u7 Z714 7),(R Z5151 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1564,Z6114,Z1564,Z1564⟩,⟨(R Z2345 u125 125),Z7105,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z779 u12 12),(R Z5198 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1612,Z6198,Z1612,Z1612⟩,⟨(R (R Z2449 u103 103) u112 112),Z7225,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩⟩,⟨⟨Z288,(R (R (R Z4163 u48 48) u84 84) u112 112),Z288,Z288⟩,⟨Z975,(R (R Z5385 u90 90) u115 115),Z975,Z975⟩,⟨(R u100 Z1846 100),Z6478,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2939 57),Z7492,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z446,(R (R Z4667 u48 48) u112 112),Z446,Z446⟩,⟨Z1193,(R Z5603 u115 115),Z1193,Z1193⟩,⟨(R u7 Z1981 7),Z6780,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3324,Z7690,Z3324,Z3324⟩⟩,⟨⟨Z635,(R (R Z5040 u48 48) u112 112),Z635,Z635⟩,⟨Z1398,(R (R Z5841 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2232,Z6949,Z2232,Z2232⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R (R Z5240 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),Z6266,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7280,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4278 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z991,(R (R Z5424 u48 48) u112 112),Z991,Z991⟩,⟨(R u100 Z1862 100),Z6554,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2963 121),Z7520,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4924,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1274 121),(R (R Z5636 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2086 57),Z6832,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3380,Z7750,Z3380,Z3380⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5077 u84 84) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1461,Z5994,Z1461,Z1461⟩,⟨(R u100 Z2270 100),Z6997,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z878,(R (R (R Z5294 u48 48) u112 112) u117 117),Z878,Z878⟩,⟨Z1712,Z6334,Z1712,Z1712⟩,⟨(R Z2635 u55 55),Z7320,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u7 Z340 7),Z4399,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,Z5471,Z1088,Z1088⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6638,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7579,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u76 Z576 76),Z4953,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1352,(R Z5745 u115 115),Z1352,Z1352⟩,⟨Z2138,Z6891,Z2138,Z2138⟩,⟨Z3441,Z7828,Z3441,Z3441⟩⟩,⟨⟨Z695,(R Z5116 u84 84),Z695,Z695⟩,⟨(R Z1499 u125 125),Z6062,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7069,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3637⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3881,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z926,(R (R (R Z5345 u48 48) u90 90) u112 112),Z926,Z926⟩,⟨(R u100 Z1752 100),Z6406,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2745 u55 55) u61 61),Z7407,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩⟩,⟨⟨Z387,Z4567,Z387,Z387⟩,⟨Z1121,Z5540,Z1121,Z1121⟩,⟨Z1955,Z6720,Z1955,Z1955⟩,⟨(R u126 Z3206 126),Z7616,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4987 u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1377,(R Z5784 u117 117),Z1377,Z1377⟩,⟨Z2194,Z6920,Z2194,Z2194⟩,Z3489⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5158 u48 48) u84 84) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1577 u63 63),Z6130,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2382 126),Z7158,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z784 u12 12) u48 48),(R (R Z5203 u90 90) u115 115),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u64 Z1625 64),Z6214,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u57 Z2518 57),Z7241,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z293,(R Z4182 u84 84),Z293,Z293⟩,⟨Z979,(R Z5395 u90 90),Z979,Z979⟩,⟨(R u100 Z1850 100),Z6502,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u57 Z2946 57),Z7499,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4905 u84 84) u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1207 u56 56),Z5611,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u7 Z1992 7),Z6795,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3341,Z7713,Z3341,Z3341⟩⟩,⟨⟨Z644,(R (R Z5047 u115 115) u117 117),Z644,Z644⟩,⟨Z1405,(R Z5855 u115 115),Z1405,Z1405⟩,⟨Z2236,Z6959,Z2236,Z2236⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z845 65),(R (R Z5261 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),Z6282,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z7293,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z316 7),(R Z4291 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1044,Z5434,Z1044,Z1044⟩,⟨(R u100 Z1866 100),Z6574,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7527,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4929,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1280 121),(R (R Z5643 u115 115) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),Z6846,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3386,Z7757,Z3386,Z3386⟩⟩,⟨⟨Z680,(R (R Z5082 u84 84) u90 90),Z680,Z680⟩,⟨Z1475,Z6010,Z1475,Z1475⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7023,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3841,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z887,(R Z5308 u117 117),Z887,Z887⟩,⟨(R Z1735 u36 36),Z6354,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2668,Z7333,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z344 7),Z4434,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5481 u48 48) u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1924,Z6658,Z1924,Z1924⟩,⟨(R u64 Z3089 64),Z7586,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4959 u48 48) u112 112),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1362,Z5759,Z1362,Z1362⟩,⟨(R (R Z2161 u46 46) u58 58),Z6895,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3449⟩,⟨⟨Z701,(R Z5121 u84 84),Z701,Z701⟩,⟨(R u126 Z1541 126),Z6078,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2326,Z7077,Z2326,Z2326⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4070,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z941,(R Z5350 u90 90),Z941,Z941⟩,⟨Z1758,Z6422,Z1758,Z1758⟩,⟨(R u126 Z2815 126),Z7418,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4614,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1126,(R (R Z5552 u48 48) u112 112),Z1126,Z1126⟩,⟨Z1960,Z6734,Z1960,Z1960⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7625,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z596 76),Z5010,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1384,(R (R (R Z5797 u48 48) u112 112) u115 115),Z1384,Z1384⟩,⟨Z2207,Z6926,Z2207,Z2207⟩,Z3503⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1582,Z6146,Z1582,Z1582⟩,⟨(R u126 Z2394 126),Z7176,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R (R (R (R Z5174 u48 48) u84 84) u112 112) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1591,Z6170,Z1591,Z1591⟩,⟨(R (R Z2425 u48 48) u63 63),Z7206,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩⟩,⟨⟨Z268,Z4099,Z268,Z268⟩,⟨(R (R Z967 u84 84) u115 115),(R (R (R Z5375 u48 48) u90 90) u112 112),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R Z1787 u36 36),Z6442,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u120 (R u119 Z2908 119) 120),Z7462,(R u120 (R u119 Z2908 119) 120),(R u120 (R u119 Z2908 119) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4650 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5567 u48 48) u112 112) u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1969,Z6751,Z1969,Z1969⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7648,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z620,(R (R Z5022 u48 48) u112 112),Z620,Z620⟩,⟨Z1390,(R Z5809 u115 115),Z1390,Z1390⟩,⟨Z2220,Z6936,Z2220,Z2220⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z796 76),Z5216,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1649,Z6238,Z1649,Z1649⟩,⟨Z2560,Z7267,Z2560,Z2560⟩⟩,⟨⟨(R Z298 u69 69),(R Z4239 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z984,(R (R Z5404 u90 90) u117 117),Z984,Z984⟩,⟨(R u100 Z1855 100),Z6522,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2952 121),Z7510,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4914 u48 48) u84 84) u112 112),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5620 u115 115),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R (R Z2055 u36 36) u48 48) u56 56),Z6804,(R (R (R Z2055 u36 36) u48 48) u56 56),(R (R (R Z2055 u36 36) u48 48) u56 56)⟩,⟨Z3357,Z7725,Z3357,Z3357⟩⟩,⟨⟨(R Z651 u69 69),(R Z5062 u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u76 Z1426 76),Z5966,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2241,Z6976,Z2241,Z2241⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3803,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z854 65),(R (R Z5278 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),Z6306,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,Z7300,Z2611,Z2611⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103),Z4331,(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5441,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z1871,Z6602,Z1871,Z1871⟩,⟨(R u57 Z3032 57),Z7552,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z531,(R Z4942 u90 90),Z531,Z531⟩,⟨(R Z1312 u58 58),(R (R Z5718 u48 48) u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2121 121),Z6884,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3415,Z7776,Z3415,Z3415⟩⟩,⟨⟨Z686,(R (R (R Z5095 u48 48) u84 84) u112 112),Z686,Z686⟩,⟨Z1485,Z6034,Z1485,Z1485⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7055,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z913 u84 84),(R (R Z5323 u90 90) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1741 100),Z6374,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u120 (R u100 Z2704 100) 120),Z7351,(R u120 (R u100 Z2704 100) 120),(R u120 (R u100 Z2704 100) 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4446,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1108,(R Z5494 u115 115),Z1108,Z1108⟩,⟨(R (R Z1948 u46 46) u54 54),Z6694,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z3118 u128 128),Z7592,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u76 Z585 76),Z4970,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1368,(R (R (R Z5770 u48 48) u112 112) u117 117),Z1368,Z1368⟩,⟨Z2183,Z6909,Z2183,Z2183⟩,Z3458⟩,⟨⟨(R u7 Z707 7),(R Z5146 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1554,Z6102,Z1554,Z1554⟩,⟨Z2339,Z7091,Z2339,Z2339⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z754,(R (R Z5188 u84 84) u117 117),Z754,Z754⟩,⟨(R Z1600 u87 87),Z6186,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2440,Z7216,Z2440,Z2440⟩⟩,⟨⟨Z285,(R Z4131 u84 84),Z285,Z285⟩,⟨Z972,(R Z5380 u90 90),Z972,Z972⟩,⟨(R u100 Z1793 100),Z6466,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u120 Z2920 120),Z7489,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4658 u48 48) u112 112) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,(R Z5582 u117 117),Z1182,Z1182⟩,⟨Z1974,Z6765,Z1974,Z1974⟩,⟨Z3319,Z7669,Z3319,Z3319⟩⟩,⟨⟨Z628,(R (R Z5036 u48 48) u112 112),Z628,Z628⟩,⟨Z1394,(R (R Z5821 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2226,Z6941,Z2226,Z2226⟩,Z3524⟩⟩,⟨⟨⟨Z35,Z3775,Z35,Z35⟩,⟨Z811,Z5236,Z811,Z811⟩,⟨(R Z1657 u128 128),Z6254,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7275,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4263 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z988,(R (R Z5413 u90 90) u117 117),Z988,Z988⟩,⟨(R u100 Z1859 100),Z6542,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2957 121),Z7516,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,(R Z4919 u84 84),Z493,Z493⟩,⟨(R u57 Z1245 57),(R (R Z5632 u48 48) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2072 120),Z6814,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3375,Z7743,Z3375,Z3375⟩⟩,⟨⟨Z657,(R Z5067 u84 84),Z657,Z657⟩,⟨(R (R Z1442 u84 84) u90 90),Z5982,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6994,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3809,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z866,Z5290,Z866,Z866⟩,⟨(R u65 Z1703 65),Z6322,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z7307,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z337 7),Z4383,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1077,(R (R Z5466 u48 48) u112 112),Z1077,Z1077⟩,⟨Z1894,Z6618,Z1894,Z1894⟩,⟨(R u121 Z3047 121),Z7571,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4948 u90 90) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1346,(R (R (R Z5734 u48 48) u112 112) u117 117),Z1346,Z1346⟩,⟨(R u121 Z2128 121),Z6888,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3427,Z7819,Z3427,Z3427⟩⟩,⟨⟨Z691,(R (R (R Z5108 u48 48) u84 84) u112 112),Z691,Z691⟩,⟨(R Z1496 u125 125),Z6050,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7063,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3632⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3866,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z917,(R Z5341 u90 90),Z917,Z917⟩,⟨(R u100 Z1749 100),Z6390,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7388,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),Z4531,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1116,(R (R Z5514 u48 48) u112 112),Z1116,Z1116⟩,⟨Z1952,Z6716,Z1952,Z1952⟩,⟨(R Z3123 u128 128),Z7598,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u76 Z589 76),Z4982,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1373,Z5777,Z1373,Z1373⟩,⟨Z2188,Z6913,Z2188,Z2188⟩,Z3472⟩,⟨⟨(R u7 Z716 7),(R (R Z5152 u84 84) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1574,Z6118,Z1574,Z1574⟩,⟨(R Z2346 u125 125),Z7126,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z780 u12 12) u48 48),(R Z5199 u90 90),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1614,Z6202,Z1614,Z1614⟩,⟨Z2507,Z7231,Z2507,Z2507⟩⟩,⟨⟨Z289,(R Z4167 u84 84),Z289,Z289⟩,⟨Z976,(R (R Z5386 u90 90) u117 117),Z976,Z976⟩,⟨(R u100 Z1847 100),Z6486,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u57 Z2940 57),Z7494,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z457,(R Z4679 u117 117),Z457,Z457⟩,⟨Z1203,(R Z5604 u117 117),Z1203,Z1203⟩,⟨(R u7 Z1984 7),Z6782,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3326,Z7692,Z3326,Z3326⟩⟩,⟨⟨Z637,(R Z5042 u115 115),Z637,Z637⟩,⟨Z1399,(R (R (R (R Z5843 u48 48) u112 112) u115 115) u117 117),Z1399,Z1399⟩,⟨Z2233,Z6953,Z2233,Z2233⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z827 1),Z5241,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1666 1),Z6270,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7283,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4279 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z996,Z5429,Z996,Z996⟩,⟨(R u100 Z1863 100),Z6558,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7522,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z518 u12 12),Z4926,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5638 u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),Z6833,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3382,Z7752,Z3382,Z3382⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5078 u84 84) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5998,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2271,Z6999,Z2271,Z2271⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z879,(R (R Z5296 u48 48) u112 112),Z879,Z879⟩,⟨Z1729,Z6338,Z1729,Z1729⟩,⟨Z2637,Z7322,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z341 7),(R Z4407 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1097 u30 30),(R (R Z5474 u48 48) u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6642,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z3060 121),Z7581,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4955,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1353,(R Z5748 u117 117),Z1353,Z1353⟩,⟨Z2151,Z6892,Z2151,Z2151⟩,⟨Z3443,Z7833,Z3443,Z3443⟩⟩,⟨⟨Z696,(R Z5117 u84 84),Z696,Z696⟩,⟨(R u126 Z1530 126),Z6066,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2322,Z7072,Z2322,Z2322⟩,Z3641⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z3903 u84 84),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z935,(R Z5346 u90 90),Z935,Z935⟩,⟨(R u100 Z1753 100),Z6410,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7409,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4575 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1123,(R (R Z5544 u48 48) u112 112),Z1123,Z1123⟩,⟨Z1956,Z6729,Z1956,Z1956⟩,⟨(R u126 Z3207 126),Z7619,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z593 76),Z4989,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1378,(R (R Z5789 u48 48) u112 112),Z1378,Z1378⟩,⟨Z2196,Z6922,Z2196,Z2196⟩,Z3498⟩,⟨⟨(R u7 Z723 7),(R Z5159 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1578 u63 63),Z6134,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2384 126),Z7159,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z785 76),(R (R Z5204 u90 90) u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1637,Z6218,Z1637,Z1637⟩,⟨(R u57 Z2522 57),Z7243,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4191 u90 90),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z980,(R (R (R Z5397 u48 48) u90 90) u112 112),Z980,Z980⟩,⟨(R u100 Z1851 100),Z6506,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u57 Z2947 57),Z7501,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4906 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1222,(R Z5612 u115 115),Z1222,Z1222⟩,⟨(R u7 Z1995 7),Z6796,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3351,Z7714,Z3351,Z3351⟩⟩,⟨⟨(R Z646 u69 69),(R Z5049 u115 115),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1407,(R Z5858 u117 117),Z1407,Z1407⟩,⟨Z2237,Z6960,Z2237,Z2237⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),Z5266,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1674 1),Z6286,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2602,Z7294,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4299 u90 90) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1046,(R (R Z5436 u48 48) u112 112),Z1046,Z1046⟩,⟨(R u100 Z1867 100),Z6578,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z3018,Z7529,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4930 u48 48) u112 112),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1282 u90 90),(R Z5645 u115 115),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2112 121),Z6865,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3388,Z7759,Z3388,Z3388⟩⟩,⟨⟨Z682,(R (R (R Z5084 u84 84) u90 90) u117 117),Z682,Z682⟩,⟨Z1476,Z6014,Z1476,Z1476⟩,⟨(R u76 Z2278 76),Z7025,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,(R Z5313 u90 90),Z897,Z897⟩,⟨(R Z1736 u36 36),Z6358,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2670,Z7337,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z361 71),Z4439,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1103,(R (R Z5488 u48 48) u112 112),Z1103,Z1103⟩,⟨Z1925,Z6674,Z1925,Z1925⟩,⟨(R u64 Z3090 64),Z7588,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4960,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1363,(R (R Z5761 u48 48) u112 112),Z1363,Z1363⟩,⟨(R (R Z2162 u46 46) u58 58),Z6896,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3451⟩,⟨⟨Z702,(R Z5125 u84 84),Z702,Z702⟩,⟨(R u126 Z1542 126),Z6082,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2330,Z7078,Z2330,Z2330⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4071,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z942,(R (R (R Z5366 u48 48) u90 90) u112 112),Z942,Z942⟩,⟨Z1763,Z6426,Z1763,Z1763⟩,⟨(R u126 Z2816 126),Z7421,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4622 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1127,Z5557,Z1127,Z1127⟩,⟨Z1963,Z6735,Z1963,Z1963⟩,⟨(R u127 (R u119 Z3254 119) 127),Z7628,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5014 u48 48) u112 112),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1385,(R (R (R Z5798 u48 48) u112 112) u117 117),Z1385,Z1385⟩,⟨Z2208,Z6927,Z2208,Z2208⟩,Z3505⟩,⟨⟨(R u71 Z739 71),(R (R Z5167 u84 84) u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1583 127),Z6150,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2396 u112 112),Z7200,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37871 ok37871)
