import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s22574 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954848888546885656) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 1103492968507588616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843434569) (lf 6272640672762163413028) (lf 62127843434569) (lf 62127843434569)) (lf 69826438225983)) (node (node (lf 106507) (lf 8043744272225569259548) (lf 106507) (lf 106507)) (node (lf 11216124826914795126800) (lf 134701583630378) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103971162662587912732344344) (lf 6980042832) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3375405)) (node (node (lf 14161191059) (lf 102262634922038) (lf 14161191059) (lf 14161191059)) (node (lf 1548465) (lf 6493920523659648335884) (lf 1548465) (lf 1548465)) (lf 1892579) (lf 3424613)) (node (node (lf 1279039888305586188) (lf 8855446078252865290324) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 57729259986953) (lf 7453232284685629177876) (lf 57729259986953) (lf 57729259986953)) (lf 15906676909) (lf 1008900883859898412))) (node (node (node (lf 1204359) (lf 131948911951896) (lf 1204359) (lf 1204359)) (node (lf 10994520702000933650442) (lf 1103472078591655956) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14295916691) (lf 909817291662245924) (lf 14295916691) (lf 14295916691)) (lf 3260681)) (node (node (lf 112711552966797) (lf 8855473069064303984668) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959857203) (lf 1103512763743715396) (lf 3959857203) (lf 3959857203)) (lf 999920078253801626) (lf 3359031)) (node (node (lf 116558702747794) (lf 1026922978078392378) (lf 116558702747794) (lf 116558702747794)) (node (lf 46734412161093) (lf 5903651734897633214476) (lf 46734412161093) (lf 46734412161093)) (lf 57731273482279) (lf 3424627)) (node (node (lf 2214846487) (lf 8855446079352376918102) (lf 2214846487) (lf 2214846487)) (node (lf 1663051) (lf 6272613643467817746454) (lf 1663051) (lf 1663051)) (lf 62129856913457) (lf 102263909990454))) (node (node (node (lf 4630618117) (lf 1080981565829988376) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 134700241453078) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098999269653250196) (lf 7453340383171314171946) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3277079)) (node (node (lf 1433745) (lf 1026915281094344748) (lf 1433745) (lf 1433745)) (node (lf 1531963) (lf 5460866824533992112136) (lf 1531963) (lf 1531963)) (lf 69825498701911) (lf 3162439)) (node (node (lf 48929945346069) (lf 8855464086054305038408) (lf 48929945346069) (lf 48929945346069)) (node (lf 8412670170696942895236) (lf 7010528436916257636364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1108016365720617126) (lf 9328574488)) (node (node (lf 123705863938193) (lf 1080983765390327898) (lf 123705863938193) (lf 123705863938193)) (node (lf 1495237412451287052) (lf 8781559988681230073878) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 811059) (lf 1080976068271767563))) (node (node (node (lf 581639) (lf 774704905868115996) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 134701180911652) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568553951382) (lf 909831583702794302) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244321)) (node (node (lf 5436088337) (lf 116556286296116) (lf 5436088337) (lf 5436088337)) (node (lf 1548461) (lf 891787498379329544) (lf 1548461) (lf 1548461)) (lf 6510338129) (lf 3539285)) (node (node (lf 85232590831888008332066826) (lf 1026932873280389196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 127008023060679) (lf 5903633724897170210836) (lf 127008023060679) (lf 127008023060679)) (lf 16040878283) (lf 963856091493089308)) (node (node (lf 55528894341157) (lf 1080989263351119972) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 7453376403172240179226) (lf 5302214727) (lf 5302214727)) (lf 8523817079) (lf 123153356161035)))) (node (node (node (node (lf 548869) (lf 1080949679992307736) (lf 548869) (lf 548869)) (node (lf 1450151) (lf 1103512759717183496) (lf 1450151) (lf 1450151)) (node (lf 101553901283135817486237712) (lf 7305676355290286866468) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 991345)) (node (node (lf 1155211) (lf 8265123215508996046876) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 1103492971191943216) (lf 11879702701) (lf 11879702701)) (lf 50033349713947) (lf 3178801)) (node (node (lf 12013756563) (lf 119854821228598) (lf 12013756563) (lf 12013756563)) (node (lf 104466222547104) (lf 7453151215494289850380) (lf 104466222547104) (lf 104466222547104)) (lf 57731139018789) (lf 3178857)) (node (node (lf 88521223348365) (lf 8855464092651374805076) (lf 88521223348365) (lf 88521223348365)) (node (lf 57730333745221) (lf 765693306419363860) (lf 57730333745221) (lf 57730333745221)) (lf 69826572574799) (lf 94566456066059))) (node (node (node (lf 1335435) (lf 109959216431128) (lf 1335435) (lf 1335435)) (node (lf 6862972516324592599178) (lf 1103486372243030036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569923) (lf 7453277330577507614758) (lf 14698569923) (lf 14698569923)) (lf 3195149)) (node (node (lf 7527046286980976582794) (lf 1080949680932519964) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 169328347856932) (lf 1103512763877933126) (lf 169328347856932) (lf 169328347856932)) (lf 14832853197) (lf 3359035)) (node (node (lf 1237015) (lf 1080966173606936634) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 7453178237092054122508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61029808136231) (lf 3408249)) (node (node (lf 4228112411) (lf 1026938371241181270) (lf 4228112411) (lf 4228112411)) (node (lf 120410416455883) (lf 7453223278585886048278) (lf 120410416455883) (lf 120410416455883)) (lf 7584161841) (lf 9329115190))) (node (node (node (lf 10000343173) (lf 1080987063388209176) (lf 10000343173) (lf 10000343173)) (node (lf 8707655931444491223180) (lf 1103472079396962336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775720983) (lf 909820589123387434) (lf 52232775720983) (lf 52232775720983)) (lf 3162395)) (node (node (lf 1695879) (lf 1080958477025542188) (lf 1695879) (lf 1695879)) (node (lf 1414164371814629402) (lf 7453151213295266594824) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 105784551419033653416149022) (lf 3342663)) (node (node (lf 18143619751945) (lf 1035937873511891016) (lf 18143619751945) (lf 18143619751945)) (node (lf 56629748359235) (lf 765688909446594572) (lf 56629748359235) (lf 56629748359235)) (lf 66528037642343) (lf 119856096296984)) (node (node (lf 1335331) (lf 8855464099248444571744) (lf 1335331) (lf 1335331)) (node (lf 130305886822541) (lf 7453205266386399789082) (lf 130305886822541) (lf 130305886822541)) (lf 2007267) (lf 1008922871206674443))) (node (node (node (lf 1630343) (lf 85770363109404) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 1103478676869480486) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 8781560010671462629438) (lf 66526426882133) (lf 66526426882133)) (lf 3227941)) (node (node (lf 11879456909) (lf 123153356161076) (lf 11879456909) (lf 11879456909)) (node (lf 34638576148527) (lf 909801897425715208) (lf 34638576148527) (lf 34638576148527)) (lf 123710025212065) (lf 3277145)) (node (node (lf 120409073868947) (lf 1035940072937799756) (lf 120409073868947) (lf 120409073868947)) (node (lf 7896134315035445444742) (lf 6051225691885624573972) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 130857723248842) (lf 1080949679992307723)) (node (node (lf 15369281699) (lf 126452293894246) (lf 15369281699) (lf 15369281699)) (node (lf 7449731143) (lf 909811794104107034) (lf 7449731143) (lf 7449731143)) (lf 16577781975) (lf 125353654681700)))) (node (node (node (node (lf 286739) (lf 954857684640038936) (lf 286739) (lf 286739)) (node (lf 11879620745) (lf 1103473177566429196) (lf 11879620745) (lf 11879620745)) (node (lf 5839167571) (lf 8781415881189735350308) (lf 5839167571) (lf 5839167571)) (lf 3187075)) (node (node (lf 1155085) (lf 8486511165991677591580) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 134701986414640) (lf 16174686381) (lf 16174686381)) (lf 1558295504352788506) (lf 3309873)) (node (node (lf 29139004497941) (lf 125352379449398) (lf 29139004497941) (lf 29139004497941)) (node (lf 5033746499) (lf 666609717644263436) (lf 5033746499) (lf 5033746499)) (lf 1603338648727093284) (lf 3162479)) (node (node (lf 121506572181645) (lf 1035944470581657684) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933703852041) (lf 7453376399873705295892) (lf 48933703852041) (lf 48933703852041)) (lf 16175194343) (lf 116557561364532))) (node (node (node (lf 7158066364012550996100) (lf 1026937269984591896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 134700107235348) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522516036) (lf 909818390100131878) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211535)) (node (node (lf 647185) (lf 94566053494828) (lf 647185) (lf 647185)) (node (lf 34638307680295) (lf 134705073340496) (lf 34638307680295) (lf 34638307680295)) (lf 15101304989) (lf 3506491)) (node (node (lf 84023517546404981246148614) (lf 918844283602698312) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 125907840344261) (lf 6272631652368769122316) (lf 125907840344261) (lf 125907840344261)) (lf 135805726941383) (lf 3219847)) (node (node (lf 6375858207) (lf 1080981566769725526) (lf 6375858207) (lf 6375858207)) (node (lf 14698504387) (lf 765694405930991638) (lf 14698504387) (lf 14698504387)) (lf 132507124990128) (lf 1008908580441292858))) (node (node (node (lf 11074117765) (lf 1080989262411497496) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 134700912476192) (lf 1433647) (lf 1433647)) (node (lf 103367511405016791359471638) (lf 7453367408067613327408) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293467)) (node (node (lf 1140957193) (lf 954865381221548084) (lf 1140957193) (lf 1140957193)) (node (lf 855787295844221098) (lf 6272631650169745866760) (lf 855787295844221098) (lf 855787295844221098)) (lf 1008928926708973774) (lf 3440975)) (node (node (lf 10330573015638421454868) (lf 109959619477576) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 47834057990211) (lf 7453340366678639755276) (lf 47834057990211) (lf 47834057990211)) (lf 62129454227529) (lf 9060728856)) (node (node (lf 11208532131) (lf 1035951068054077536) (lf 11208532131) (lf 11208532131)) (node (lf 1062970472097464460) (lf 6272640667264605274138) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2023635) (lf 117657073287254))) (node (node (node (lf 79791760533807327459983364) (lf 7822257242551085383708) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226795) (lf 1103492970520854566) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882073) (lf 108857557385286) (lf 66526426882073) (lf 66526426882073)) (lf 3260711)) (node (node (lf 792721505079361672) (lf 125352379449396) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11732696719070832476190) (lf 74773770665992) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 15101313184) (lf 3490139)) (node (node (lf 1286173) (lf 8265105231896812109908) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 693635712381304852) (lf 1646665) (lf 1646665)) (lf 1974509) (lf 85771236130844)) (node (node (lf 1026915284114751620) (lf 1103464381204840456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972619) (lf 765699903489130528) (lf 14966972619) (lf 14966972619)) (lf 2007277) (lf 126452293746699)))) (node (node (node (node (lf 1138821) (lf 116553870114840) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 134699570298892) (lf 1400875) (lf 1400875)) (node (lf 6107586627) (lf 7453367401470543560740) (lf 6107586627) (lf 6107586627)) (lf 3547567)) (node (node (lf 81000834017446539126980612) (lf 8486529180390187106332) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1974449) (lf 1103490773510832196) (lf 1974449) (lf 1974449)) (lf 122610245066907) (lf 3424565)) (node (node (lf 46732801187861) (lf 131949449314358) (lf 46732801187861) (lf 46732801187861)) (node (lf 15235326147) (lf 6272568601973985820684) (lf 15235326147) (lf 15235326147)) (lf 1099004218327990436) (lf 3342703)) (node (node (lf 8117414157133615939724) (lf 116556689244244) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13490503876) (lf 8781559987581718446100) (lf 13490503876) (lf 13490503876)) (lf 16040911023) (lf 8053489675))) (node (node (node (lf 2483101701) (lf 116556688949272) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 1103469879702585366) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112149942421) (lf 7305703380186586021930) (lf 117112149942421) (lf 117112149942421)) (lf 3326223)) (node (node (lf 647215) (lf 963864886311043116) (lf 647215) (lf 647215)) (node (lf 65424633159703) (lf 16442523736) (lf 65424633159703) (lf 65424633159703)) (lf 1826911) (lf 3547567)) (node (node (lf 117657878806662) (lf 963880279876485192) (lf 117657878806662) (lf 117657878806662)) (node (lf 125907840311429) (lf 8781388846397831544844) (lf 125907840311429) (lf 125907840311429)) (lf 1108016365720846534) (lf 85771235328024)) (node (node (lf 87046200935750735069642768) (lf 8855464095949909688410) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388921869) (lf 909809593470238742) (lf 44535388921869) (lf 44535388921869)) (lf 974947) (lf 102263910498362))) (node (node (node (lf 13221798021) (lf 126451891093528) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 1103473179177041956) (lf 7449485359) (lf 7449485359)) (node (lf 122609976533143) (lf 909823888732012592) (lf 122609976533143) (lf 122609976533143)) (lf 3490077)) (node (node (lf 2214731785) (lf 112158642372660) (lf 2214731785) (lf 2214731785)) (node (lf 855786745484361882) (lf 7453250292487068925960) (lf 855786745484361882) (lf 855786745484361882)) (lf 122610177982670) (lf 3342673)) (node (node (lf 50031738724379) (lf 981896877006602316) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217821735768226848774) (lf 909804096448970764) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 13282196226605860044872) (lf 85771235541020)) (node (node (lf 11476983971) (lf 8855473108646722584676) (lf 11476983971) (lf 11476983971)) (node (lf 5436465227) (lf 7453250302382673575962) (lf 5436465227) (lf 5436465227)) (lf 1728691) (lf 119856096542810))) (node (node (node (lf 9731907717) (lf 8486457122796149047324) (lf 9731907717) (lf 9731907717)) (node (lf 16040583343) (lf 134701315325990) (lf 16040583343) (lf 16040583343)) (node (lf 48933972287513) (lf 999910174259544138) (lf 48933972287513) (lf 48933972287513)) (lf 3195179)) (node (node (lf 1812127763) (lf 126452293746740) (lf 1812127763) (lf 1812127763)) (node (lf 12819341473) (lf 5903624713299868942348) (lf 12819341473) (lf 12819341473)) (lf 6913024067) (lf 3342687)) (node (node (lf 18143888187405) (lf 963886876543598676) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729796874311) (lf 720657310145576980) (lf 57729796874311) (lf 57729796874311)) (lf 16175177957) (lf 954857688331354156)) (node (node (lf 10847144912193109417990) (lf 1103475376321282056) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040845519) (lf 909815091028377632) (lf 16040845519) (lf 16040845519)) (lf 1941693) (lf 8456699915))))) (node (node (node (node (node (lf 90117) (lf 963856087935844376) (lf 90117) (lf 90117)) (node (lf 11879637157) (lf 134699301863432) (lf 11879637157) (lf 11879637157)) (node (lf 62128917192783) (lf 7453232293481722200100) (lf 62128917192783) (lf 62128917192783)) (lf 1040505)) (node (node (lf 221195) (lf 8265105201110486532124) (lf 221195) (lf 221195)) (node (lf 1369155862660497424) (lf 134701583761450) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 103972048137830297584074776) (lf 3440941)) (node (node (lf 10403111059) (lf 109959619084342) (lf 10403111059) (lf 10403111059)) (node (lf 1548449) (lf 7010429357724455305228) (lf 1548449) (lf 1548449)) (lf 15504007331) (lf 3457381)) (node (node (lf 88521223397525) (lf 1008922872817385556) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933703852101) (lf 6494019607249497178132) (lf 48933703852101) (lf 48933703852101)) (lf 15906480301) (lf 1080958476085461003))) (node (node (node (lf 1335431) (lf 8053489688) (lf 1335431) (lf 1335431)) (node (lf 12550774955) (lf 1103473178103300116) (lf 12550774955) (lf 12550774955)) (node (lf 14698602707) (lf 8781559996377811468324) (lf 14698602707) (lf 14698602707)) (lf 3293449)) (node (node (lf 6346382602072256233604) (lf 1035913684256079900) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959873587) (lf 134703462613062) (lf 3959873587) (lf 3959873587)) (lf 990912328639266970) (lf 3408183)) (node (node (lf 116558232961156) (lf 1035930176930496570) (lf 116558232961156) (lf 116558232961156)) (node (lf 55530505183301) (lf 6051225687487578062860) (lf 55530505183301) (lf 55530505183301)) (lf 61029942616135) (lf 3473779)) (node (node (lf 4228128799) (lf 1008923972329013334) (lf 4228128799) (lf 4228128799)) (node (lf 12175202411205714526218) (lf 7453205264187376533526) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 7584210993) (lf 112159514787894))) (node (node (node (lf 2483200005) (lf 117655797940248) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 134700241584150) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 7453367404769078444074) (lf 1761367) (lf 1761367)) (lf 3293463)) (node (node (lf 1695889) (lf 1026915281496997932) (lf 1695889) (lf 1695889)) (node (lf 34638576050203) (lf 6051162634893771505672) (lf 34638576050203) (lf 34638576050203)) (lf 69825498701855) (lf 3227975)) (node (node (lf 18143619768329) (lf 1026930674257133640) (lf 18143619768329) (lf 18143619768329)) (node (lf 8412670172895966150788) (lf 7305676342096147333132) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129454243941) (lf 102263909990424)) (node (node (lf 15100813469) (lf 1080983765792981082) (lf 15100813469) (lf 15100813469)) (node (lf 121509793849541) (lf 6051252716781923729434) (lf 121509793849541) (lf 121509793849541)) (lf 679987) (lf 112158239719435))) (node (node (node (lf 1122439) (lf 1026906483658752028) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 134701180977188) (lf 7449468967) (lf 7449468967)) (node (lf 1108003719927611542) (lf 909831584239665214) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3277089)) (node (node (lf 5436219409) (lf 116556688949300) (lf 5436219409) (lf 5436219409)) (node (lf 1548445) (lf 891787498916200456) (lf 1548445) (lf 1548445)) (lf 53332689952801) (lf 3359063)) (node (node (lf 85232590957989897477251082) (lf 1026932873683042380) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 127007486173379) (lf 6272568606372032331796) (lf 127007486173379) (lf 127007486173379)) (lf 16040878251) (lf 981870490002604060)) (node (node (lf 10773348923200854310916) (lf 125352782266468) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6375989323) (lf 909811792493494298) (lf 6375989323) (lf 6375989323)) (lf 8121147447) (lf 123154631426144)))) (node (node (node (node (lf 155659) (lf 85769960259608) (lf 155659) (lf 155659)) (node (lf 11879637129) (lf 1103463281961631756) (lf 11879637129) (lf 11879637129)) (node (lf 101553901350691461298454544) (lf 7453250307880231714852) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 991329)) (node (node (lf 1269899) (lf 981870488727535644) (lf 1269899) (lf 1269899)) (node (lf 1450159) (lf 134701986218032) (lf 1450159) (lf 1450159)) (lf 1558297154224275530) (lf 3211569)) (node (node (lf 14161240211) (lf 123153758814262) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 666609716033650700) (lf 1597507) (lf 1597507)) (lf 1603338648727339076) (lf 3228009)) (node (node (lf 103914654638221) (lf 1026937271326900308) (lf 103914654638221) (lf 103914654638221)) (node (lf 48933166948361) (lf 7010555462912068419604) (lf 48933166948361) (lf 48933166948361)) (lf 13503584177088541540430) (lf 9328574516))) (node (node (node (lf 1335443) (lf 109959619084312) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 1103489670777962516) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 7453340380972290916390) (lf 14698569875) (lf 14698569875)) (lf 3244301)) (node (node (lf 7527046286980775231620) (lf 85770363666460) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 169328347856916) (lf 134703731048522) (lf 169328347856916) (lf 169328347856916)) (lf 14832853149) (lf 3391803)) (node (node (lf 47832447000599) (lf 102263038083130) (lf 47832447000599) (lf 47832447000599)) (node (lf 97926681115943860034904068) (lf 6272613637970259607564) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 131407143526599) (lf 3449251)) (node (node (lf 6375596059) (lf 8855473100950141190230) (lf 6375596059) (lf 6375596059)) (node (lf 13893214411) (lf 7453232285785140805654) (lf 13893214411) (lf 13893214411)) (lf 62129454063665) (lf 954865384912748602))) (node (node (node (lf 11074084997) (lf 123153356161048) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486540) (lf 1103473178908606496) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106488855) (lf 909820590197129258) (lf 48934106488855) (lf 48934106488855)) (lf 3195163)) (node (node (lf 1695919) (lf 94566456688684) (lf 1695919) (lf 1695919)) (node (lf 1414162721943142426) (lf 7453160220494521352200) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 105785658228184424395685918) (lf 3342667)) (node (node (lf 48930482233365) (lf 1035937873914544200) (lf 48930482233365) (lf 48930482233365)) (node (lf 47834058006599) (lf 8781415867995595816972) (lf 47834058006599) (lf 47834058006599)) (lf 62129454243913) (lf 125353654517784)) (node (node (lf 2617548835) (lf 1026943868396666976) (lf 2617548835) (lf 2617548835)) (node (lf 1062970472097464516) (lf 6272631660065350516762) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2007251) (lf 116556286296075))) (node (node (node (lf 1122313) (lf 954848888547098652) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 1103486373450989606) (lf 12819243183) (lf 12819243183)) (node (lf 48934106603545) (lf 909834882237677636) (lf 48934106603545) (lf 48934106603545)) (lf 3162407)) (node (node (lf 10805715081) (lf 123153758814260) (lf 10805715081) (lf 10805715081)) (node (lf 34638576148511) (lf 8191264170624869285896) (lf 34638576148511) (lf 34638576148511)) (lf 15101313244) (lf 3359067)) (node (node (lf 837755303000948874) (lf 1080976068808933452) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 8486430125394151096454) (lf 6272586620770541846548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 130857723248810) (lf 1080949681804935196)) (node (node (lf 15369347237) (lf 131949852033136) (lf 15369347237) (lf 15369347237)) (node (lf 7449862223) (lf 7453223284083444187168) (lf 7449862223) (lf 7449862223)) (lf 16577773782) (lf 125352782102539)))) (node (node (node (node (lf 548883) (lf 963864884028997656) (lf 548883) (lf 548883)) (node (lf 1351817) (lf 1103475376589717516) (lf 1351817) (lf 1351817)) (node (lf 6107603027) (lf 7010555471708161441828) (lf 6107603027) (lf 6107603027)) (lf 3227907)) (node (node (lf 42334217805837) (lf 8855446047466539712540) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 1103512762401538096) (lf 11879686289) (lf 11879686289)) (lf 122610379350219) (lf 3326257)) (node (node (lf 46731190542357) (lf 125352782102582) (lf 46731190542357) (lf 46731190542357)) (node (lf 97322144410151951708749891) (lf 8781316788803793485836) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 130307497435301) (lf 3260783)) (node (node (lf 6936696433977169445004) (lf 1035944470984310868) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729796874249) (lf 909808493958610964) (lf 57729796874249) (lf 57729796874249)) (lf 16175194319) (lf 119856096297012))) (node (node (node (lf 1089541) (lf 1035944469373550616) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 1103503964429336596) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522515988) (lf 8191264187117543702566) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244303)) (node (node (lf 647179) (lf 7896161321232462676012) (lf 647179) (lf 647179)) (node (lf 30239992635415) (lf 16442523728) (lf 30239992635415) (lf 30239992635415)) (lf 14832804045) (lf 3162431)) (node (node (lf 84023517546408279848181766) (lf 8855392028460266979400) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 125908377215173) (lf 7010501415318493364236) (lf 125908377215173) (lf 125908377215173)) (lf 135805726941351) (lf 3416479)) (node (node (lf 1318945) (lf 117656200872022) (lf 1318945) (lf 1318945)) (node (lf 8043708269824413548682) (lf 7453277321781414592534) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507124990128) (lf 1080966172666970123))) (node (node (node (lf 13221601413) (lf 125352379449368) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 134700912541728) (lf 3288719403) (lf 3288719403)) (node (lf 122609976631495) (lf 7453376415266868084784) (lf 122609976631495) (lf 122609976631495)) (lf 3326235)) (node (node (lf 2214731789) (lf 102262634922036) (lf 2214731789) (lf 2214731789)) (node (lf 855787295844221082) (lf 7453223270889304653832) (lf 855787295844221082) (lf 855787295844221082)) (lf 123160269373654) (lf 3178833)) (node (node (lf 10330573015638421438472) (lf 8855392030659290234956) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 56630151012419) (lf 7453367388276404027404) (lf 56630151012419) (lf 56630151012419)) (lf 66527500738633) (lf 774704907143184412)) (node (node (lf 11476967587) (lf 1080987063925211232) (lf 11476967587) (lf 11476967587)) (node (lf 8707854107422429315212) (lf 7453232287984164061210) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023603) (lf 1008926169741606923))) (node (node (node (lf 9740205138888510980100) (lf 900805695837372444) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 134701315129382) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 108858631127110) (lf 66526963769429) (lf 66526963769429)) (lf 3309863)) (node (node (lf 1204243) (lf 125352782102580) (lf 1204243) (lf 1204243)) (node (lf 12819325103) (lf 74773770731528) (lf 12819325103) (lf 12819325103)) (lf 15101296800) (lf 3539291)) (node (node (lf 18143888236565) (lf 8412679184486756958292) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120453701) (lf 6272613642368306118676) (lf 44535120453701) (lf 44535120453701)) (lf 1941733) (lf 94567328546860)) (node (node (lf 1368103) (lf 1103469878763061256) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 7453277327278972731424) (lf 16040714443) (lf 16040714443)) (lf 2007261) (lf 131950724448368)))) (node (node (node (node (lf 1204357) (lf 117653515960344) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 134699570495500) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430150867) (lf 7453376408669798318116) (lf 14430150867) (lf 14430150867)) (lf 3178761)) (node (node (lf 95118293082253) (lf 8855464061865049227292) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686353) (lf 134703328395332) (lf 16174686353) (lf 16174686353)) (lf 122610245001371) (lf 3473717)) (node (node (lf 83417800140907063963435012) (lf 131949851967542) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 13624729795) (lf 6493929530858903093260) (lf 13624729795) (lf 13624729795)) (lf 9003074083391570215076) (lf 3482023)) (node (node (lf 8117414155484147122316) (lf 8412697199984778100822) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 110514207752328) (lf 6051225692985136201750) (lf 110514207752328) (lf 110514207752328)) (lf 1080995317645164718) (lf 9329115188))) (node (node (node (lf 4630585349) (lf 1008923970718318616) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059301) (lf 1103478675795738646) (lf 103915460059301) (lf 103915460059301)) (node (lf 1098999269653364932) (lf 7453277332776530870314) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195157)) (node (node (lf 81605370723245044590002182) (lf 981879284820557868) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 134706147213400) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 53332690034775) (lf 3457347)) (node (node (lf 14362534022) (lf 981894678385999944) (lf 14362534022) (lf 14362534022)) (node (lf 8412670172896167502018) (lf 6272640659568023879692) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1108016365720846502) (lf 94567328481304)) (node (node (lf 10625756950164884652048) (lf 1026940569861783642) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 42336231399437) (lf 909809594007109654) (lf 42336231399437) (lf 42336231399437)) (lf 974931) (lf 109960223457352))) (node (node (node (lf 73735) (lf 131949449314328) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 1103475378200330276) (lf 3154468903) (lf 3154468903)) (node (lf 135804653068439) (lf 8781560002974881234992) (lf 135804653068439) (lf 135804653068439)) (lf 3522845)) (node (node (lf 3288473609) (lf 963886874261880884) (lf 3288473609) (lf 3288473609)) (node (lf 1548475) (lf 7453277314084833198088) (lf 1548475) (lf 1548475)) (lf 1843297) (lf 3375445)) (node (node (lf 32437673615379) (lf 1008918475173527628) (lf 32437673615379) (lf 32437673615379)) (node (lf 98531217821735768159698950) (lf 909804097522712588) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040960203) (lf 837755301926486044)) (node (node (lf 12013854883) (lf 1035953266674679908) (lf 12013854883) (lf 12013854883)) (node (lf 5436465223) (lf 7453277323980437848090) (lf 5436465223) (lf 5436465223)) (lf 1108019663920054450) (lf 1026943867054456843))) (node (node (node (lf 13490069641) (lf 8855392004271011168284) (lf 13490069641) (lf 13490069641)) (node (lf 1450033) (lf 1103512761730449446) (lf 1450033) (lf 1450033)) (node (lf 66526426865689) (lf 111057654382666) (lf 66526426865689) (lf 66526426865689)) (lf 3244331)) (node (node (lf 10134659219) (lf 131949449314356) (lf 10134659219) (lf 10134659219)) (node (lf 1564849) (lf 6051198665889813790732) (lf 1564849) (lf 1564849)) (lf 15504023779) (lf 3514795)) (node (node (lf 1279039888305635348) (lf 981901275053113428) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 44535120453641) (lf 6272631656766815633428) (lf 44535120453641) (lf 44535120453641)) (lf 16175177933) (lf 963864887586111532)) (node (node (lf 88859811120685952352403462) (lf 1103478674856214536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750412365) (lf 909815091565248544) (lf 53331750412365) (lf 53331750412365)) (lf 1810621) (lf 9329164408))))) (node (node (node (node (node (lf 155653) (lf 1026906483658555416) (lf 155653) (lf 155653)) (node (lf 1368229) (lf 134699301928968) (lf 1368229) (lf 1368229)) (node (lf 62127843418185) (lf 6494019616045590200356) (lf 62127843418185) (lf 62127843418185)) (lf 1040497)) (node (node (lf 352267) (lf 963856090218020892) (lf 352267) (lf 352267)) (node (lf 1369155862660481040) (lf 1103486374122078256) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 1794139) (lf 3457325)) (node (node (lf 12013723795) (lf 112158642372662) (lf 12013723795) (lf 12013723795)) (node (lf 12685025441) (lf 7231790286609372577804) (lf 12685025441) (lf 12685025441)) (lf 1859747) (lf 3506533)) (node (node (lf 86322065875085) (lf 1008922873220038740) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874309) (lf 7010528441314304147476) (lf 57729796874309) (lf 57729796874309)) (lf 1957999) (lf 94566053412875))) (node (node (node (lf 1597575) (lf 8456142872) (lf 1597575) (lf 1597575)) (node (lf 11745452195) (lf 1103475377126588436) (lf 11745452195) (lf 11745452195)) (node (lf 14430134467) (lf 6494019617145101828134) (lf 14430134467) (lf 14430134467)) (lf 3326217)) (node (node (lf 7526974222789667537028) (lf 1035913684658733084) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824099) (lf 134703462678598) (lf 12550824099) (lf 12550824099)) (lf 15101305051) (lf 3424567)) (node (node (lf 954848892909928580) (lf 1035930177333149754) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042054213) (lf 6272586616372495335436) (lf 55531042054213) (lf 55531042054213)) (lf 61029942616103) (lf 3539315)) (node (node (lf 6375612447) (lf 8486529212276024311894) (lf 6375612447) (lf 6375612447)) (node (lf 12175256455500821782538) (lf 6272631657866327261206) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 62129856716849) (lf 119856096297014))) (node (node (node (lf 4630814725) (lf 1026943867054456856) (lf 4630814725) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 1103478676064174106) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106587159) (lf 7453376411968333201450) (lf 48934106587159) (lf 48934106587159)) (lf 3326231)) (node (node (lf 1433739) (lf 1035922480349102124) (lf 1433739) (lf 1433739)) (node (lf 32439015923739) (lf 6272523563778688778248) (lf 32439015923739) (lf 32439015923739)) (lf 52232909938767) (lf 3260743)) (node (node (lf 48930482233367) (lf 1026930674659786824) (lf 48930482233367) (lf 48930482233367)) (node (lf 8412670172896167501956) (lf 7453250294686092181516) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 66527500755045) (lf 116557292929048)) (node (node (lf 15100813457) (lf 119855224127578) (lf 15100813457) (lf 15100813457)) (node (lf 130305886871749) (lf 6272613645666841002010) (lf 130305886871749) (lf 130305886871749)) (lf 1666396739890462770) (lf 112158642372619))) (node (node (node (lf 1237127) (lf 1080949679992504348) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 134701181108260) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 8191264200311683235902) (lf 53332287348821) (lf 53332287348821)) (lf 3326241)) (node (node (lf 9731940489) (lf 117655797940276) (lf 9731940489) (lf 9731940489)) (node (lf 12684992669) (lf 891787499989942280) (lf 12684992669) (lf 12684992669)) (lf 6510338081) (lf 3408215)) (node (node (lf 85232590957989897410068490) (lf 8855473095452583051340) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 127008023044291) (lf 7010438369321756573716) (lf 127008023044291) (lf 127008023044291)) (lf 16040681643) (lf 1008892087766876188)) (node (node (lf 10773348927598900822020) (lf 1080990362460094566) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449731147) (lf 909811793030365210) (lf 7449731147) (lf 7449731147)) (lf 7986798647) (lf 1080989262411497483)))) (node (node (node (node (lf 286731) (lf 85770362912792) (lf 286731) (lf 286731)) (node (lf 1368201) (lf 1103464381473275916) (lf 1368201) (lf 1368201)) (node (lf 101553901350691461164236816) (lf 8191120070829955956772) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 925793)) (node (node (lf 1400971) (lf 981870489130188828) (lf 1400971) (lf 1400971)) (node (lf 16174686383) (lf 134701986283568) (lf 16174686383) (lf 16174686383)) (lf 1558297154224275482) (lf 3244337)) (node (node (lf 7748434236364146507923) (lf 1035953265466703926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4765294659) (lf 666609716570521612) (lf 4765294659) (lf 4765294659)) (lf 1603338648727339044) (lf 3309929)) (node (node (lf 121506840682637) (lf 1026937271729553492) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259970569) (lf 7453277320681902964756) (lf 57729259970569) (lf 57729259970569)) (lf 13503521126143398363182) (lf 102263909990452))) (node (node (node (lf 1597587) (lf 963886874261880856) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 1103490770289606676) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972369429) (lf 7453367402570055188518) (lf 48933972369429) (lf 48933972369429)) (lf 3293453)) (node (node (lf 253969) (lf 837764092583641132) (lf 253969) (lf 253969)) (node (lf 1387137825643986964) (lf 134703731245130) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15101305045) (lf 3440955)) (node (node (lf 84022336846697872777953286) (lf 8265060189303468556360) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377182403) (lf 7010483400919983849484) (lf 125908377182403) (lf 125908377182403)) (lf 131407143526567) (lf 3539321)) (node (node (lf 4228112407) (lf 1035945570093285462) (lf 4228112407) (lf 4228112407)) (node (lf 13758980291) (lf 6494019608349008805910) (lf 13758980291) (lf 13758980291)) (lf 7583965233) (lf 963872584167505978))) (node (node (node (lf 13221568645) (lf 123153758814232) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 1103478676466827296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232641372183) (lf 8781559999676346351658) (lf 52232641372183) (lf 52232641372183)) (lf 3244315)) (node (node (lf 927837190414745734) (lf 116553870131252) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 103916399583387) (lf 7453178234893030866952) (lf 103916399583387) (lf 103916399583387)) (lf 123710025195735) (lf 3457357)) (node (node (lf 48929945329673) (lf 1080973869785677896) (lf 48929945329673) (lf 48929945329673)) (node (lf 56630151028807) (lf 7010555458514021908492) (lf 56630151028807) (lf 56630151028807)) (lf 66527500755017) (lf 126453166161944)) (node (node (lf 2885984291) (lf 1026943868799320160) (lf 2885984291) (lf 2885984291)) (node (lf 990904631520952460) (lf 6493992588950267789338) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007219) (lf 116557561659476))) (node (node (node (lf 40133852209157) (lf 1008892084880850972) (lf 40133852209157) (lf 40133852209157)) (node (lf 16040468655) (lf 1103489671985922086) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 909834883848290372) (lf 66526963769431) (lf 66526963769431)) (lf 3211559)) (node (node (lf 11879456905) (lf 1035953265466703924) (lf 11879456905) (lf 11879456905)) (node (lf 69823216705591) (lf 8781559980984648679432) (lf 69823216705591) (lf 69823216705591)) (lf 123709958095008) (lf 3391835)) (node (node (lf 981870491076804746) (lf 1080976069211586636) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8486466157489772093574) (lf 6493947549655459119124) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 129757540335786) (lf 85769960259595)) (node (node (lf 15369281669) (lf 1103458883646619656) (lf 15369281669) (lf 15369281669)) (node (lf 100949364644900102929465414) (lf 7453232291282698944544) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8121032793) (lf 126451891093515)))) (node (node (node (node (lf 548899) (lf 1008900880973791256) (lf 548899) (lf 548899)) (node (lf 1450121) (lf 1103478675124649996) (lf 1450121) (lf 1450121)) (node (lf 5704933443) (lf 7453277329477995986980) (lf 5704933443) (lf 5704933443)) (lf 3252619)) (node (node (lf 80999653353768227677749252) (lf 1008892086491807772) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686381) (lf 1103492972131467326) (lf 16174686381) (lf 16174686381)) (lf 121510733373595) (lf 3375413)) (node (node (lf 46732801155093) (lf 1080990361923141686) (lf 46732801155093) (lf 46732801155093)) (node (lf 13356277955) (lf 5682272791614206427148) (lf 13356277955) (lf 13356277955)) (lf 1099008066820260036) (lf 3285391)) (node (node (lf 8117288054694580748428) (lf 1080980466855444564) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57730333745161) (lf 909808494495481876) (lf 57730333745161) (lf 57730333745161)) (lf 16175194287) (lf 131948911951883))) (node (node (node (lf 872488965) (lf 1080980466318344216) (lf 872488965) (lf 872488965)) (node (lf 1351104630041640972) (lf 134700107366420) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1531270608053633044) (lf 909818391173873702) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260687)) (node (node (lf 385055) (lf 8265096202707324796972) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 134706147213392) (lf 34638307581975) (lf 34638307581975)) (lf 14832803997) (lf 3211583)) (node (node (lf 84023517546408279781031942) (lf 954873080219074632) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 117111478853765) (lf 7453223273088327909388) (lf 117111478853765) (lf 117111478853765)) (lf 131407143297191) (lf 3383707)) (node (node (lf 18143888220177) (lf 8412724223781565628506) (lf 18143888220177) (lf 18143888220177)) (node (lf 1679437) (lf 7453340372176197894166) (lf 1679437) (lf 1679437)) (lf 16175186096) (lf 1080966174479351866))) (node (node (node (lf 11074183301) (lf 125352782102552) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 1103503965234642976) (lf 3288719399) (lf 3288719399)) (node (lf 118211661586583) (lf 909823887121399856) (lf 118211661586583) (lf 118211661586583)) (lf 3375389)) (node (node (lf 3288473613) (lf 109959216431156) (lf 3288473613) (lf 3288473613)) (node (lf 855787295844155546) (lf 7453232278088559411208) (lf 855787295844155546) (lf 855787295844155546)) (lf 123160269373646) (lf 3244369)) (node (node (lf 1269787) (lf 954875279242330188) (lf 1269787) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 7453376395475658784780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 66528037642313) (lf 85770967089180)) (node (node (lf 12013838499) (lf 1080987064327864416) (lf 12013838499) (lf 12013838499)) (node (lf 1062970472097415308) (lf 6494019610548032061466) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1859795) (lf 1080983764853276683))) (node (node (node (lf 9740205143286557491204) (lf 7896161312436369653788) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819226791) (lf 134701315194918) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332377) (lf 108858631192646) (lf 53332287332377) (lf 53332287332377)) (lf 3326247)) (node (node (lf 1543675923) (lf 1080990361923141684) (lf 1543675923) (lf 1543675923)) (node (lf 12819316910) (lf 5534689831825006821388) (lf 12819316910) (lf 12819316910)) (lf 1859683) (lf 3277151)) (node (node (lf 18143888236557) (lf 8486466160781729382484) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166964805) (lf 7010483405318030360596) (lf 48933166964805) (lf 48933166964805)) (lf 1941709) (lf 94567328563244)) (node (node (lf 10846928735012479320070) (lf 1103472077786349576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966972615) (lf 7453340377673756033056) (lf 14966972615) (lf 14966972615)) (lf 2007229) (lf 131949851967499)))) (node (node (node (node (lf 1335429) (lf 123151745187864) (lf 1335429) (lf 1335429)) (node (lf 10994466657705893576714) (lf 1103464382010146836) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698586323) (lf 909817290051633188) (lf 14698586323) (lf 14698586323)) (lf 3211529)) (node (node (lf 112710479126669) (lf 1026906485001322524) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686353) (lf 134703328460868) (lf 16174686353) (lf 16174686353)) (lf 999920078253867210) (lf 3506485)) (node (node (lf 83418980732527781374738436) (lf 8456699958) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1613893) (lf 7453160222693544607756) (lf 1613893) (lf 1613893)) (lf 1099008066820014244) (lf 3359091)) (node (node (lf 8117414157133615890572) (lf 981902374564741206) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13490503816) (lf 6272586621870053474326) (lf 13490503816) (lf 13490503816)) (lf 1974385) (lf 8456142859))) (node (node (node (lf 1409392645) (lf 1026938369496236056) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 1103489670912180246) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653364884) (lf 792726999885283370) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3162391)) (node (node (lf 1187979) (lf 1008900882584829996) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578646) (lf 134705073422430) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 53332690034767) (lf 3195205)) (node (node (lf 18143619768341) (lf 1008916276150272072) (lf 18143619768341) (lf 18143619768341)) (node (lf 7822338331541218279556) (lf 7453232280287582666764) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1071983720075411622) (lf 9060122648)) (node (node (lf 10625756950164884619280) (lf 1026940570264436826) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535388872717) (lf 8191264178321450680342) (lf 44535388872717) (lf 44535388872717)) (lf 974899) (lf 109960223506504))) (node (node (node (lf 188423) (lf 131949851967512) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 1103478676735262756) (lf 4228243499) (lf 4228243499)) (node (lf 135804116066455) (lf 7453367415764194721854) (lf 135804116066455) (lf 135804116066455)) (lf 3178785)) (node (node (lf 5435957257) (lf 1026937269984591924) (lf 5435957257) (lf 5435957257)) (node (lf 12685107373) (lf 7453340364479616499720) (lf 12685107373) (lf 12685107373)) (lf 53332690018385) (lf 3391829)) (node (node (lf 50031738740763) (lf 8486529206778466173004) (lf 50031738740763) (lf 50031738740763)) (node (lf 118211393167559) (lf 8781559983183671934988) (lf 118211393167559) (lf 118211393167559)) (lf 16040960171) (lf 954848891969896476)) (node (node (lf 15235080355) (lf 1035953267077333092) (lf 15235080355) (lf 15235080355)) (node (lf 6376005711) (lf 7453340374375221149722) (lf 6376005711) (lf 6376005711)) (lf 2007269) (lf 1026943869671735392))) (node (node (node (lf 900799099506311300) (lf 954848890963263516) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1369121227842879504) (lf 1103478677137915946) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526963769369) (lf 111057654448202) (lf 66526963769369) (lf 66526963769369)) (lf 3260715)) (node (node (lf 10403094675) (lf 131949851967540) (lf 10403094675) (lf 10403094675)) (node (lf 1564833) (lf 6124985642184786214924) (lf 1564833) (lf 1564833)) (lf 1876195) (lf 3375461)) (node (node (lf 1279039888305635340) (lf 8412724220483030745172) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 57730333745223) (lf 7453223277486374420500) (lf 57730333745223) (lf 57730333745223)) (lf 16175177901) (lf 981879286095626284)) (node (node (lf 15503515811) (lf 1103489669972656136) (lf 15503515811) (lf 15503515811)) (node (lf 62127843434573) (lf 8191264183819008819232) (lf 62127843434573) (lf 62127843434573)) (lf 134156258083004) (lf 85765531074584))))) (node (node (node (node (node (lf 286725) (lf 1035913683047514136) (lf 286725) (lf 286725)) (node (lf 11208532105) (lf 134699302060040) (lf 11208532105) (lf 11208532105)) (node (lf 101553310987325458780586000) (lf 7010528450110397169700) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1040481)) (node (node (lf 614411) (lf 963856090620674076) (lf 614411) (lf 614411)) (node (lf 11879702701) (lf 1103489672657010736) (lf 11879702701) (lf 11879702701)) (lf 52232909840411) (lf 3506477)) (node (node (lf 14161207443) (lf 116556688949302) (lf 14161207443) (lf 14161207443)) (node (lf 1450145) (lf 7305577262904345001996) (lf 1450145) (lf 1450145)) (lf 1876069) (lf 3539301)) (node (node (lf 121506572230797) (lf 8486529211176512684116) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535120437257) (lf 7453250299084138692628) (lf 44535120437257) (lf 44535120437257)) (lf 62129856897103) (lf 94567329103916))) (node (node (node (lf 1204363) (lf 954873077803057176) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 1103478675661520916) (lf 12550758563) (lf 12550758563)) (node (lf 14430134419) (lf 7453250308979743342630) (lf 14430134419) (lf 14430134419)) (lf 3178765)) (node (node (lf 7527046280383705464964) (lf 1080949680529866780) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 134703462809670) (lf 12550824083) (lf 12550824083)) (lf 14832853205) (lf 3522871)) (node (node (lf 116558702747780) (lf 1080966173204283450) (lf 116558702747780) (lf 116558702747780)) (node (lf 55531042086981) (lf 6493947545257412608012) (lf 55531042086981) (lf 55531042086981)) (lf 57731273252903) (lf 3252619)) (node (node (lf 2080595991) (lf 8855464093750886432854) (lf 2080595991) (lf 2080595991)) (node (lf 12175256455500754599946) (lf 6493992586751244533782) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7584161873) (lf 123154631229494))) (node (node (node (lf 9463472261) (lf 1035951066443415576) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486564) (lf 1103492969715548186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232775721031) (lf 909820588586516522) (lf 52232775721031) (lf 52232775721031)) (lf 3408153)) (node (node (lf 1695883) (lf 1080958476622889004) (lf 1695883) (lf 1695883)) (node (lf 1414164371814629418) (lf 7453115184498247565320) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 69825364451415) (lf 3293511)) (node (node (lf 48929945346057) (lf 8855473093253559795784) (lf 48929945346057) (lf 48929945346057)) (node (lf 1630279) (lf 8191120057635816423436) (lf 1630279) (lf 1630279)) (lf 57731273498697) (lf 116557561364504)) (node (node (lf 123156108116112) (lf 8486529217773582450784) (lf 123156108116112) (lf 123156108116112)) (node (lf 112713566560397) (lf 6493974574551758274586) (lf 112713566560397) (lf 112713566560397)) (lf 2023669) (lf 963886877550231636))) (node (node (node (lf 1368199) (lf 85769960456220) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 1103512761596231716) (lf 11879702699) (lf 11879702699)) (node (lf 48934106603593) (lf 909831585313407038) (lf 48934106603593) (lf 48934106603593)) (lf 3195173)) (node (node (lf 10805715085) (lf 119854821228596) (lf 10805715085) (lf 10805715085)) (node (lf 1564735) (lf 909801896888844296) (lf 1564735) (lf 1564735)) (lf 53332287299617) (lf 3424599)) (node (node (lf 120409073885339) (lf 1035940072535146572) (lf 120409073885339) (lf 120409073885339)) (node (lf 127008023109831) (lf 7453160227091591118868) (lf 127008023109831) (lf 127008023109831)) (lf 15235375275) (lf 1026906486276390940)) (node (node (lf 11611185315) (lf 1080990362862747750) (lf 11611185315) (lf 11611185315)) (node (lf 6375989319) (lf 8191264180520473935898) (lf 6375989319) (lf 6375989319)) (lf 7986667575) (lf 125352379449355)))) (node (node (node (node (lf 548875) (lf 837764092583575576) (lf 548875) (lf 548875)) (node (lf 1450149) (lf 1103472078054785036) (lf 1450149) (lf 1450149)) (node (lf 1728595) (lf 765702103586127908) (lf 1728595) (lf 1728595)) (lf 3162371)) (node (node (lf 1663115) (lf 8412724189696705167388) (lf 1663115) (lf 1663115)) (node (lf 1450157) (lf 1103503966308384816) (lf 1450157) (lf 1450157)) (lf 1558297154224209946) (lf 3260721)) (node (node (lf 1220629) (lf 1080989262411497526) (lf 1220629) (lf 1220629)) (node (lf 5033730115) (lf 8191020978444014092300) (lf 5033730115) (lf 5033730115)) (lf 1603336999258325028) (lf 3342697)) (node (node (lf 103914386137229) (lf 8855473099850629562452) (lf 103914386137229) (lf 103914386137229)) (node (lf 57730333810761) (lf 7453340371076686266388) (lf 57730333810761) (lf 57730333810761)) (lf 110621361578709332299202606) (lf 116557292929076))) (node (node (node (lf 1597603) (lf 1008922871206674456) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 134700107169812) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 909818389563260966) (lf 48933972254741) (lf 48933972254741)) (lf 3162383)) (node (node (lf 385041) (lf 94566053478444) (lf 385041) (lf 385041)) (node (lf 169328347742228) (lf 16442392656) (lf 169328347742228) (lf 169328347742228)) (lf 15101305037) (lf 3473723)) (node (node (lf 84023517438318590189256710) (lf 8855355999663247949896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 117111747322053) (lf 7453205258689818394636) (lf 117111747322053) (lf 117111747322053)) (lf 127008828350631) (lf 3187075)) (node (node (lf 6375596055) (lf 1080981566367072342) (lf 6375596055) (lf 6375596055)) (node (lf 14698520779) (lf 7453250300183650320406) (lf 14698520779) (lf 14698520779)) (lf 16175186156) (lf 981886982677020730))) (node (node (node (lf 10000375941) (lf 1035953265466703896) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 1103489671583268896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215151126) (lf 7453340386469849055280) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277083)) (node (node (lf 1187857) (lf 8053506100) (lf 1187857) (lf 1187857)) (node (lf 105015911211163) (lf 7453205256490795139080) (lf 105015911211163) (lf 105015911211163)) (lf 123710025162959) (lf 3490125)) (node (node (lf 48930482233353) (lf 1080973870188331080) (lf 48930482233353) (lf 48930482233353)) (node (lf 56630687899719) (lf 7453277316283856453644) (lf 56630687899719) (lf 56630687899719)) (lf 66528037642341) (lf 9329115160)) (node (node (lf 2886000675) (lf 1035951067651424352) (lf 2886000675) (lf 2886000675)) (node (lf 1062962225558880396) (lf 7453223280784909303834) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023651) (lf 1026938372113596502))) (node (node (node (lf 9739988966106397196292) (lf 85770363125788) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452199) (lf 1103490771497566246) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348761) (lf 909835981749305414) (lf 53332287348761) (lf 53332287348761)) (lf 3227943)) (node (node (lf 11879587985) (lf 1080989262411497524) (lf 11879587985) (lf 11879587985)) (node (lf 11732412989545260630046) (lf 74772696924168) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 123709958095008) (lf 3440987)) (node (node (lf 981886983751221386) (lf 112158642733132) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8486466157489704943750) (lf 7453178241490100633620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 130857051963562) (lf 85771236081692)) (node (node (lf 125905692565637) (lf 1103463281693196296) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893198023) (lf 7453250305681208459296) (lf 13893198023) (lf 13893198023)) (lf 1693419988264484952) (lf 126453166309478)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94566053412888) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768164659336) (lf 1103486371706159116) (lf 96768164659336) (lf 96768164659336)) (node (lf 6107619411) (lf 7453340379872779288612) (lf 6107619411) (lf 6107619411)) (lf 3318163)) (node (node (lf 81000833945388945089052676) (lf 1008892086894460956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450129) (lf 134702925938750) (lf 1450129) (lf 1450129)) (lf 122610245066955) (lf 3391797)) (node (node (lf 29139004465157) (lf 126451891093558) (lf 29139004465157) (lf 29139004465157)) (node (lf 13624713411) (lf 6051207673089068548108) (lf 13624713411) (lf 13624713411)) (lf 1099008066820260004) (lf 3309935)) (node (node (lf 8117414157133615939732) (lf 1080980467258097748) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 110514274869385) (lf 909808495569223700) (lf 110514274869385) (lf 110514274869385)) (lf 16040911055) (lf 9060679732))) (node (node (node (lf 1409359877) (lf 116556286296088) (lf 1409359877) (lf 1409359877)) (node (lf 1351106279510409228) (lf 1103512760522489876) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1531272257522401300) (lf 7010555475006696325162) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293455)) (node (node (lf 647199) (lf 954857687056285740) (lf 647199) (lf 647199)) (node (lf 65425170161703) (lf 134705073340504) (lf 65425170161703) (lf 65425170161703)) (lf 14832738461) (lf 3350935)) (node (node (lf 10134634630) (lf 954873080621727816) (lf 10134634630) (lf 10134634630)) (node (lf 125908377247941) (lf 738667311682322444) (lf 125908377247941) (lf 125908377247941)) (lf 135805189808295) (lf 85770966892568)) (node (node (lf 10625473221738958618640) (lf 1008926171352268890) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 44535388921925) (lf 7453376400973216923670) (lf 44535388921925) (lf 44535388921925)) (lf 16175169712) (lf 102262634921995))) (node (node (node (lf 13221666949) (lf 1080990361923141656) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 134700912672800) (lf 4228259887) (lf 4228259887)) (node (lf 135804653068487) (lf 8191264192615101841456) (lf 135804653068487) (lf 135804653068487)) (lf 3440925)) (node (node (lf 5435957261) (lf 109959619084340) (lf 5435957261) (lf 5435957261)) (node (lf 846779546229620890) (lf 6494019600652427411464) (lf 846779546229620890) (lf 846779546229620890)) (lf 123160269340878) (lf 3293521)) (node (node (lf 32437673631771) (lf 963882478497087564) (lf 32437673631771) (lf 32437673631771)) (node (lf 98531217785703672605851654) (lf 909804095912099852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13282160193960349040712) (lf 85771235524636)) (node (node (lf 15235063971) (lf 123153759010912) (lf 15235063971) (lf 15235063971)) (node (lf 1695823) (lf 7010528444612839030810) (lf 1695823) (lf 1695823)) (lf 1859763) (lf 119854821228555))) (node (node (node (lf 9740205143287027277830) (lf 8412670146501176623132) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16040452263) (lf 1103503965637296166) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865737) (lf 111056580640842) (lf 66526426865737) (lf 66526426865737)) (lf 3162411)) (node (node (lf 1812111379) (lf 126451891093556) (lf 1812111379) (lf 1812111379)) (node (lf 1564861) (lf 5682263784414951669772) (lf 1564861) (lf 1564861)) (lf 6913040483) (lf 3318163)) (node (node (lf 15944730714125) (lf 8855401042256591503444) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933703852103) (lf 7453205263087864905748) (lf 48933703852103) (lf 48933703852103)) (lf 1941677) (lf 837764098019508268)) (node (node (lf 10847144907794593103878) (lf 1103473177297993736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714439) (lf 7453376406470775062560) (lf 16040714439) (lf 16040714439)) (lf 1941725) (lf 131950724497520)))) (node (node (node (node (lf 1597573) (lf 125351036878872) (lf 1597573) (lf 1597573)) (node (lf 10994520702001000833034) (lf 1103469879568367636) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14295916739) (lf 909817290588504100) (lf 14295916739) (lf 14295916739)) (lf 3227913)) (node (node (lf 112711552835717) (lf 1026906485403975708) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 134703328591940) (lf 3691421747) (lf 3691421747)) (lf 999920078253867162) (lf 3522869)) (node (node (lf 85771907383428) (lf 900822188511789114) (lf 85771907383428) (lf 85771907383428)) (node (lf 46734412128323) (lf 675616915825278988) (lf 46734412128323) (lf 46734412128323)) (lf 1892455) (lf 3391859)) (node (node (lf 2214846491) (lf 8412724221582542372950) (lf 2214846491) (lf 2214846491)) (node (lf 13490487432) (lf 7453178242589612261398) (lf 13490487432) (lf 13490487432)) (lf 62129856913489) (lf 9329164340))) (node (node (node (lf 2483134469) (lf 1035945568885194776) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 134700241387542) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 8781442906086034505770) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227927)) (node (node (lf 1187975) (lf 1008900882987483180) (lf 1187975) (lf 1187975)) (node (lf 11437512780695877238806) (lf 134706147213416) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 69825498701915) (lf 3227973)) (node (node (lf 13745439023113) (lf 8486529204579442917448) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412634141899923931268) (lf 6494019602851450667020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1108012517094375590) (lf 9328558104)) (node (node (lf 10805813393) (lf 1035947769116541018) (lf 10805813393) (lf 10805813393)) (node (lf 1495239061920104460) (lf 909809595080851478) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 811091) (lf 1026932871938015243))) (node (node (node (lf 319495) (lf 8456699928) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 1103490771363348516) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568553951430) (lf 7453376422963449479230) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3211553)) (node (node (lf 3288604689) (lf 1080980466318344244) (lf 3288604689) (lf 3288604689)) (node (lf 12685107357) (lf 7453376393276635529224) (lf 12685107357) (lf 12685107357)) (lf 53332690018337) (lf 3490133)) (node (node (lf 85231410240267290920763402) (lf 8855464088253328293964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 127007486189767) (lf 5682272796012252938260) (lf 127007486189767) (lf 127007486189767)) (lf 15906463915) (lf 954848892238331932)) (node (node (lf 1351717) (lf 1080989262948466788) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 7453367395972985421850) (lf 7449747535) (lf 7449747535)) (lf 2007253) (lf 1035951068926492768))) (node (node (node (lf 1138699) (lf 954848891365916700) (lf 1138699) (lf 1138699)) (node (lf 11216124826914795126800) (lf 1103492970789290026) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426767385) (lf 1071967769371279434) (lf 66526426767385) (lf 66526426767385)) (lf 3309867)) (node (node (lf 12013707411) (lf 8456699956) (lf 12013707411) (lf 12013707411)) (node (lf 12819243169) (lf 6272559594774731063308) (lf 12819243169) (lf 12819243169)) (lf 15369789603) (lf 3391845)) (node (node (lf 1279038238836817932) (lf 8486511196778003169364) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933166964745) (lf 6272640663966070390804) (lf 48933166964745) (lf 48933166964745)) (lf 15906676941) (lf 1008900880973791243)) (node (node (lf 15503581351) (lf 1103490769484300296) (lf 15503581351) (lf 15503581351)) (node (lf 53331750412361) (lf 909815092638990368) (lf 53331750412361) (lf 53331750412361)) (lf 8523735103) (lf 900805692213133336))))))
set_option maxRecDepth 524288 in
private def p22574 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37ce0a38c309bd306a4041805f04c237a456d8c3b17662d3c16181cf01f2034401a82210cf619e439387310c2618fc3378631002e04d40fd80bb1be30c2c1a984430a3e0f5c6f7cc531bdb01a41b74de984c2017c0418de91bd70b0c0e78d418442350433d4de984c206a46efcddf175d379e26280ba9bcb30ac6278bdd18822b745da8b5100be095404181cf01b6069c01a822f043a19ec33c87270e62187c318868b00e6378e05d827f080231826a1cbd317b62ca45ec805f04c202041178d429bc335541104ddf95b2036c6708147189135566aa864e9bbb020c13082b517662b2c5d78b1d01b60b0c0e7822f1bb733cc11046cb8d6e1b2a6ecc72f0c91375e04080d5046600fc04a4dd58e4e1cc4334866f0d16078c0fb8dd38a8609fa6e8c02d0685373e01783429b9b0d842314ceb99d60882667c0bb0b4a333a6e5c05f03ed372607183dd017518d631a80ba9b8f084c1234d6980be35a26e2c6091385370e0e581f49b830c1c2794dbf80ca04ea6dec28b019936ee2d284089b730ad46694db7827e01ba6dac6c10c3536ce22184d89b6313842054daf86220e9a6d6c72f0c3601da680cd01017536ae12d8cd29b53023413380cc9b4f03bc0664da580b602ec317872f0c3601cc00387329a0702ec681812e9b47019c13480cc9b4301dc69681bc9b3f016c00480729b3b136c2054d9b845609f26ccc2b519c1365e110801102bd365601a80989b2716941414d919a5619ea6bec0db07c235f26c6c3d900b60c446c64d8f80b636361bd83569b17187c6c4c7271b0f1a341414d858da6102231cc6390175360e05d862f0e5e186c0394d8180b6050c0974d7f89c632526bec3810c2b016c30a4d7b845a09f266ac62f0175333e66782828e6733540fb471f8e661c7c2e24d6f80b635ba177c2c305dd35e6695868c9aef0c541b44d75828635ce06c8d7180b601da269c44309b6134a6b7c03900dd35b60a180d904aa33826b5c05b00760e340384d0d89c6102a670c05b1a1a1bdc33981f50022001c6704d0d80b6188c3218d0c9a0334040fc4ce799ce06f26b4c0f9034e021416182b502be3564682864c9acf1bdc33f46bf8e4e1afa6b2c0fb1a691b2635b86c89ac718c405d4c958176102c64a862e9ac309b42d74d5f9a5a06da6aec60313c1356e695862a9ab303e4096493d8c1624f26abc4bb1399086e042821a8d571ccc3554d558e2a19f26a9c21d1aa302546a7c67f0dee18b26a6c08901d208fc68e46ed8e661bb26a5cd050cf5352631b80ba8dbb1ccc36e4d4785420aaa6a2c2a10591350e0e78d199a32334a6a0c7270cde334a69fc2a1055134f615182ed059134ee0738cca9a730fe426a4d3781ca185a69ac065026d349e1508d2699d702ec67586789a671cbc33b4d31828601ba697c7270cdd34b63308d2b8e4e187a690c05f1a4106ee26d81ba9a53017405d8d030269349e15481dd05911aa639a86a89a4b0874679ccf30ced348e33c8d0704fd32960248ca49a4300dc0374d1f8b420a0a314c7310c513366344828282bb18bc33b80bb02ba088237ec5c519b21bf268ec0510145346e042805f039e343c68cc21d0cda345e39886789a0334043374d1580be343a67dc0d5046609fa30bc089008e028a308c66b0ce6184430b861b0d8e33ea361c6330175185605d862f0c66184430a861b0d8633ee67d80729a271c9c3614d118cd6343e0e781f69a1b01bc002812c99fb33f405d4d0b812a09f4684c6291a0f1cc43454cff99fe02ea682c7270c7d340e31f8d018e4e18ca67fc635019204b267ec63705021a4630b869099f700241ab4ccb811206246654cf98e5e18f2666c06f0176333430d4cf78e2a193a66eccdd0cd533d63358cf38c221a2413e4cf18e5e19aa677c7310c951b0639786c099db02ec3258ceb8e6218c2674c08504a6037c0db80bb19cf333432e4ce581f604da671c6410e2a19c2670c12d00de337e31e8cdd8e5e186a66dc7310c75336639a871c99af185c3394cd58ce602ec30b863699a7073c0fa4cd184fa02ec667c689199b1cbc3174ccb809e028a664c0c105e9232e4658605118d05be045816e99870a642db46a78bbe0cbc259843a8c33186435341dd99861aa20edc1db03ba176a663c15902f51a5e3998696998b328c01846a18e6a1a82661c7350d2933062098432997f04ac15e47218e42171265ec6eb0e6a195265dc10b197304242ed4cb78e6a1baa65ac1c309e51b6e36d86e38e6a1b8a659c2ab1963195c34cc72b0d310a3614e828d019932be1388228994f12cc2bf8337079532462ba84a9075e0f2a0eac1d503a60b5a11dc1d3047608a2577c45908a60432571c31b1921259607d811e92bb25744b285430a9e259a4b2c96b0a8a25924aec96112be15244ae4ae195c22bbc1bc8ae295c3329c578837d15c10006003800104aa07dc13f866b0e5e1a22656c2dd05ad32ae1fa845909a11ace39786b299530b842fe4ca7871e0ddc5724ca580c603ac03e40c98e2a1902063c0c7019200c2651c1d503ae176a650c06907de0da264fc5af0b6e09b464ec3f90199326e25783d0993303ac0e34c97895e0f5264ac72f0da5324e136859a9923023c1f783b289d3071c27485fc991f12dc2fe46ff8e661bfa646c583191712bc2fe4c898a6a320a643c10b02d9321620f84210061320e0ec826f0401) (ReplayFast.packedGroup 6 0x73c04282570586088432f863d01e634d232fc0e502e2185c11586408cab037c13e46418cf21cc4345864101c6037c5fc464184ae09f231fc1cf010a095c032813701e6041407d82d90c7e190459480d50c9f08bc6924641839e021412b82c30c7a088433c87310d16084c18182450c82192e117822d1669190613e880f115a03540888b088c7f019409b801b01e6009c09d81cf04ae18cc0b8863d0c7e06c45f3845917c2084c5e78be9045a149c68d463f84ae073c042805f04262f3c5f4822d1a360874293867917c21cc422c863117ce37245f1463d810a06a41618de102bd18ce0758617014a0b842c18dc68377095c6138bd303520b0c0dd8bed01be0b0c12b86328c6f0214331865f0e2a1cc433e864b1b2d18ce0428213180607341168dda8503341c33c41bb810a019409b8027003603cc07d8b8103762cf406a822f007a05dc6a8821e837703ac53881bb1932185c05282e1191906ee042828080ef01dc0dd8c2b189e31043198bdc89ab135463344e5845a1392319c08307f913961098c1687fb0ff40718c6089ab149c62f43fd839e09541098c1718ce08b410e86790e62318434585ab04fd06ee0dd8bdb185230ec5d982ef810606a41618261039e0ad411086790e621ad417741bb84ae06ec26a84e517b22ebc5a2808303520ad41fe85898426302a1fec0d500be072c119803f03ea19cc33586f70e5e18dc31686890176026413f83fd188d139612b8085039e13945cf8b1d0586088433d86790e4e1cc4334866f0d1608bc06a81cf00be084c5d4803f1a1e09fc0f18543177d139615a81cf010a017c12b84e5165208bc68c44e5856a073c042805f04ae0b0c6a044d584ae309c5e98b3d010a0b0c06a822f19e6087a0ddc257037613545ec8baf056a16242728bef028a3122272c4e501c6311a272c4e50cd61cbc344863303122e1c0a08c488c6703946cd86168b130ad41a586410e2a19c412b84e580be084c6e18c0a89ab095c26a8b9f056a073c042805f19a619bc393867b043a08b41098bce89ab073c042805f04ae0b0c110867b0cf21c9c398866f0d1613540718db91771135602f825719a60ad41098d7b1751134e1708246869706a402f82b51ab106ee5e981bb01c630ba0ddcbab01f206a461382c3010a095c0dd828182e2057c32787150cfa08840e68213180506ee07282570c2e2ef41158cf282bb18340de4077850206ec6158c4f17ba310456e8bb509a60d2c07c81a701b6073c041825500be05745c7807709ca13545fa44e5809e2a5404480e7199602941158583043a162463282e109d101de0ae8b8f00be05c40c48bf500ee0ffe0d380db1abd01de06d807718c20e44631415d81f2069c06d81cf0106095402f80371a42186c397860f0c7a19ac0ae8017025e07dc1eb830b06a6110c62f806906dd0d2e07c81a701b6073c041825500be0d2c5fa814307fe05c40b98b8f09ab135410e867b0cf21c9c398861f0c621a2c6f1807689ab050c06d81cf04aa017c044822b045a305c02880a3015602fc0618c6109aa1c9c31980bb07b6317c31f836f088604bc631863d072236b21b7c05f09ca0dbc30d851f0e5e344231fc02f005a07c4653812489cb01bc03b803b06e235dc62e44d58286017c30f863f0cde01dc6c081f706e20dec221851f06da317a1ffc14301f2069c041805f02c2193432587270e62187c318865f00ee02ec0dc83ff18c10d2e1a584d3828e318a1a5c0f9034e036c0e7808304aa017c2698d1b043a147c33d86790cfe1c9c39886f70c3e18fc31886511a4201bc03b812f017605845c7803306e20d2c1eb8171023e317c010802d06d5134e07380db01060224115822d1a76305c5c780511a42028c30d81710e5e19240b041bb850206ec6148c2715aa2f4c5d58257010a0b0c02d80db035203e426a816502be121432a8bed0286139461986eb0cf619e439387310c7e197c6c084d303791bae06d805b010a095c1108007185e01bc61a861f0b563622272c085185e13946738dc88cab05c406d805b010a095c04881b301ce2ef433d87270c3e18fc68e8df3025e105c24586eb186230bc39a83910caa01c401b81809a3b19e439886310cf61c9c31f8de8977b02140448221043e07341158d1d1805162633d86790e4e1cc431f86311bce04ba26ac0db00b60b0c04282570c9a193c39387150c3e19f4110821f000e08ac26a8d3117d9135602d8d3b1b6e2e020ddc2810112017c1308d43056a2e7c5d98acb175e020c0d480db0586073c110867b0cf219fc39387310dee187c33786310cbe1a2c35a865103ee02ec28f83d71b2a12146ee8bbd1bbe2e8c14182f104fa16742c4822b045a2f045d4859b00a2030405184d502e206ea6efc0db04c209f41158d3b16ce2eec0a68d209bbb37245dc4d95810605940b180f301ee05c45b3804f023d350e130805f1a862b345ed8bd9173e036c04281cf035a35b46698ce1179219bc09f872716de19ec69d822b0439350e130805f010637ac0d482611bbe30ea140cde51a8637746148c2715aa2f4c59e8257010a0b0c02d80db035208bc10f86790cfe1cc437b86310d1618b405d8d9504ae0a041fe8c2e9bd3036c02d8257017613146f9812e9bbb0ad46ee8b9e9a8737946a18de5010606a46f48c29184e2b545d58b3d04ae0b0c02d822f043e19ec393863f1ab2)) (q (ReplayFast.packedGroup 6 0xece04783b28157022405540a78112029a26ac5dd0a2d134e0338c888403019c1004229811a08a221ec5df08790dae034836a80fb018c03e40a581120292051c089014502a604480a88273019409c44838bba1452220c5dd0a3910fe2ee85188877177428d43fd8bbe11021b6c5df08750da62ef843e843f022c643416d811605b20b5c08b02d506ee034836c832b01a41b4418d8636328209bc067190502ee0c484d280ef16ac617404380ee010c6158c4f01762fd45ee813715ba04ec0c5cd65171d04ee0cf8586826f02ec6b28065026e04ec0828bf51882313c2728bdd033e073c041825500be087468d86790e6218c40c58c6515de13520c5cdc918c102ee62081cf17ba020c62782551aca2e3c05d8b5101aa08bc01e81771aa502ee6b28b8f17ba02ec56e8c4f01ce310454a8065026e00ac00d84d3031a062c0ca814d18c5065606d8089039e020c12a8a951a42186c3978677043a08ac11680a70cbe305a05dc08318820ff4627404380ee0194021819501762f6c6148c3b169e020c0d482610586073c110867f0dee19440dd813683ef357c03740bb81762b646b28b870906309c56c80db04ae348430f87270d1a0a0c2d48c4a8177095c04280bb17a62b3459481cf01b6193a05dcd6504ae01940d482c303ee04dc12b80850586073c11086790e6218c433d87270cde187c309805f035200b4079863d043e036c05d8d0f07ae147c32a8177006e005c039835306e20dac5aa46558a3e0f5c5848035002e01cc1a9837106d62e4210fcac902ee2b1a0fbc085167a2e0411780f702ee087c6aa815e832b01dc0ca8bdb185230ec04181a9058609840e782210cfe1bdc32881f717e619246b28b8c8c93020c07b817302bd07de0328137003603cc32a4195808601dc0ca8bd9184e2b640d481f717de161c31dcd65170d18be27383911b4117ee0a78c488b0f036c0a481731abe34820fbca7f184e019409b801b03ee134a241c14d189107de032813701f62e1c0b880f3005a04ec0488c49029a00dc06d805f0352020c12b8d210c36187430f86210e5e1cc439387150c5e183c324866b0c761a3437480bb02be046c13e828303ee072c69f823508071a6c1a4c71b0d0907de1eb844300be019400b81f706a6147c622836b0c1a182462483710905065602180770bf601944b28195159a2f241a48ce516dd0d260d180db00be021412b81491a42186c30f872f0e4e18bc330868d017606f4141840317c50656032834919ca06521a4c257010a073c16182210cf21cc4318867b0e4e19bc30f86130352017c07b863d02e62b3c06d80370176343c00b807307ae147c185834906e20dac5fb419584ae02140e782c3044219e4398868b0c6219ec393866f0352017c0328ac901b602ec687828307ae147c2ce85871732166c0608195026d259612b806515aa2f4c5f680db03520b0c4b28ce517012f860a78c3092cb05240b986338c6e06da2fdc04300ee17ec31948ad81b634822fdc1cf04ae019409b813b0056006c01680f301f619545668b6f01b600dc2fd81cf00be02140d88be708b22f845f2837f00e6186c397866b0cee334c17582208bf7291c269818b031a2b3401b80db039e039c0428257011201942fd821d045608b40538bcf0cbf17f42bf81f08bf7073c02f80850cf619e439387310c26187c3378631002e01cc68780bb06920dc428f83d706d62f82269c0e70112029405185fb0b06134a32ac0e7011218f40b880a50146071c2c184af05c217f42e4856c8c67010c03b8ad517a6019409b80fb0c662e0231fc57f0bf918ce01b80f300360b0c0d480db00b629c40738085032a073460185fb02e2057c32687270c3e01bc0a68c308bf7039c04480a50146071c2c1824119150656079801b0586021412b8089044218f433c81710e62028c3458d9a808701dc0218bdb185230ec04181a9058609840e782210cfe1bdc3288195169e06ec69a4589842630520ddc08301e603ec0af81771719065661d82610106073c16182210cf21cc4318867b0e4e19bc0d4819517e6017c0328d0f18b2149c6298c5501c202ec1ee8c5708b204ea0cac04701120194319813702e203cc31e404380ee095c0dd863f17b2197c0218588832706542fd81928b1301946728b45170e00f45f78bd902ea037c0418d0b04661622021cbd90352095c0328ce50085185e023811e8087011c03282131816072c62580e500fa02245f780df17b2020c5c380f7008619541158617014e203e25b82e3032d197e0d4808304ae01940758137003603cc07d807d0cbe2d145c3803d01aa084c6058c4b039608cc32a465f80ca04dc00d80270c6606340c5865f0396162232fc065026e006c07d80f3004e095c5c380eb00fa29fc1098c0b1896010c2fe8c4701c619541158575014d195602f827d19a21a3439386130cd219bc00b81e303ee0d4c2848c45072e310a320c05f0cf6375433c463f84ae02140e7863f0c82197c5948bc9045e087433c87310d161952375c0f301f618f435ac6b502ea05cc58446b5965e05dc5bb465f839e197c117822d0ce7084c59a465f84ae021416182210cf21cc43458655165e035433981770cbe01245bb4673810a0b0c110867f0dee18b431e80050129195612b86548cbf05c4597817712ca2dda320c65f039e021412b8213179e08b4320821c8cbf) (q (ReplayFast.packedGroup 6 0x2e52399c7330e55316e02186fb188b0bf45e44c4380ee2f4a619c043186630a462a808900c603946228bdb010630ec12d81cf18b20bf45f9819f01c2310c37b4c4587ae0f7c066827918b5310e292852718b62e446294c33808630cc6138c4701c62f64041825500be011c0728063011201f410983711896302c2d58c430456029c1da82fd17de067c6228c798d3e3612622c3d707be033413c8c4c9887072c12a827f0d1a19a46978dcb0a4e31141cb8c43008a14240f14c3398f22f4c5f181cf01c6084c5f48bcf0b5630ca63cc06b0c2d1cd601581f08c2f1bec03b80430e6a185c06080e5009e359456580f9033e073c1298bf785ea0b0416d82d704860a9c0b8811e8e6309e42cd4617808601dc37d87351aca185c5658731028a2ba2398c04300ee1bec39a86170112067c0e7805f17ee1cc45734bf7809e037c12980851a921a7c6b3865d043a08ac0518171036d1cc61eb83db07be2b7c576871180d21cc230bcd650426185c3888bf6983f16ac141471181be1c445d48145183d2fde0b8821301be31e4044819f00be2fdc6744c79839e094c00280f917522efc116864104392fde03181cf04a60f5c5fb821d045a30741ef873118452fde03180df033e19ec33e8d0519ee183c5fb4c33845a2592399c22b0e651c860cf87210cf92fde0dc8161090a12f426d83d7019a09e45fb83df09ce31fa5fbcbb918f204bc22184d08e6b067c0e782530e6a0394564817301ee090c1608cc895a71a4414147358e6a2b4c564814b15d12b4e109880f16fa052c60f4735839e094c39a821d045a08ac0d98bf715a60144399c733014514162b684fd0a0a07c25fbc1b3008e34dc0538213096e308460e81970b5617e42db8c1f09e6139c424480f81be1c4239ac0df033e19f43078735159205cc0db4735839e037c0d987348e170c546f646fb80ee073c042880f01b62fdc38586fa8e57036c0e782530d9a08744b2867b0a961caa5fbc70b101e2fdc6188b771aca2fee5d1814717f530c60a68bfa97ef1c2c407807700862fdc6194bfd85820bd25fbcbe717d6014406d81cf00be094c0428d651746069c07c8bfb17ee08ac5fc839117fa35c430d8d331862088262bc443189f147c6f64bfd81f2069c1c88d710c3633e46ec869f025e05841eb8bfc97ef073c02f80850d9a087428f867b1a2e34ac6828d631ae204bc1eb837106fe110c0dd8bf697fb1314221848509b22ff2121c15f1aaa0882120c0510e4a02940938243048230d625985fc98671c2c4078be717d6014403b81cf00be094c042804316ee03dc45680370c3618746788d33002e336c0fa8d15043a088427c85e504560b145d58c31858205c466480a2985f34ac0394c15862a0daa5d5c11b175604725ffc5ad05052f9e06d8be584a608b43914b99839e017c1298085173208b45be80f7115a00dc30d861d19e234cc00b8cdb03ea345411084f9023604742f282c5175734fc20a85190d292e6606d81cf04a61c8c10e8b7d0cf634ac4564b2f96ae1c6c60e480f80ee1c2c567880f01c62fe2407c1cf04262fac5ff822d101e259237dcb2f045e1bea5c8c27904930fdc0664245849217e4122461781ca013c052807d0c2e049c54ac1010d4d25961298d230439203e2d58bf88e6b011c07280850df608ac69b8733901e029a398c27901991cbe0c781910bf91c8630781b680ef1c2c5f680770e422b52395cd2b1ae11c760cf81730e391c863908b811aca2eac618814301be067c3178c2e8e4f0c541a043ff82860ffa392c04f024e047c055802b194e07c2391c1cd007208746c8806e8e43067c0b981490e3b00dc0fb40778e1601da37cc22f04a6021437c80070df51c6e01f81cd0e3302546a7821c80ef01dc5f64711810a08b4388407781be094c1098c03186a08b40e6821d1a2e1a2c03b827e8e2f188c348827c8e2b36440394711839a1bea387c5fd0793014412183c9014d1c366188391185d1c2e17e80428e07095406a803f04661be205dc04f01751c0607b863c8c5f016c31746fb84a6349237cc0811a151bde02f87328deb017c68046f1810e35f2308c0610c2118f612e863c8dd30f7468646e784ae0a0a36fc0871b5d1b660d08d808da306846b646cf87b6363a366c25b1a3501ce02d807280df016c037407580b601d2038c05b00e1057e041815e83eb017c0fa40998102026210ec08504390586041816082cb020c0b2435780c20d5a04ac08101290e8e04383a286ab01841aa435b80c20d6a1acc06106b1058e041816283f7017c0fd41f980be07e209ac05d026904be02e812e82630174098413380ba04ca096c05d02590e9604383a4812f020404b4221810a08821d3c087074d1af639587208d771cac37346a58e561a9235cc72b0e011ade393870a8cd31c9c334469f8e5e335200bc72f002d1a1639787108cff1ae434f465b8d72196a33cc6fb0de119de37d86de8cdf1bec36746598df61962189c71b062519ae38d86cc8ccf1c6c38145198e6a1462331c6b70e31195635b870e8ca31adc37c464f8d6e1b62324c6f70e2d18c637b870c8c3f1c5437a46138e2a1ba2307c7150cc5171639886bc8b0f1cc4333451d8e4a171228dc7230b89146638e85c487db1b441f643138d760c4a00bc60f002d07de06c805b03ed145e02f8daa8a2b067c32444e5811a32ba11dc08d0475) (ReplayFast.packedGroup 6 0x2bb2290c211182d0a1e01e819104b6073c042805f050e1484320821515ba2b1c161864a8a430a1c0b8819104b6073c042805f0a422b7456382c30352192e04482210cf6345c6828d6306960f5c565863380ca0332290c19104b6073c042805f007a018c2908b51058606a41108d171ac60f5c0668743060a0b52290c28f1a6d0f260d481a717690a1e0c8803d0c5a0f2456382870c650f26136825b039e017c29083c916ad14860b885208c8306a40cf8bf48c6705c469b80a3159e013c0b98ac88a430a1c69b43c9810a2d445ae82c303520f7c6754191807a2f4c15c8ad503222cf41e4852101a219045f6819f1abe18ca320c03d05fe0f2231ec4f70a1d18ce0688589806a01ba290c17505fe2fb21e4c2b915aa064459e80d1184e2f4c615862b17a6064459e803d02ea0c1c5f64191807a03a415c8ad517a629c42908bed0b12064401c803b006e300c6168b811a9a0f24397462b8c2e186c0378005000e18f230bc2c304ba3764699815f002208822c4c0e902e205cc5c0804f051e028a290c03d0572309c5e9862b0c2e2b542c48189170203dc01b815f0a421932316c3070079057e16181a902bd18ae01e82b9184e2f4c0b885890c2f0bfc615458995aa3534601803901d209741618bbd0cf61486695870d00e9145612e83ed85860fb2200c5010ad90ffe20d86a687db067c31942c78b26033215cc21500790ace6e5801506ad09061fc87308277095429285a10b19046e189851a81a709e464e409d89fa15b203bc5710ad9010e1c884e71ae234b40dc403d8086027401e8c2917b630ec5a7808305fa2fcc0cf80d302762b6c08d803500ee2e346b28241176501de08d807682772d3c614825b17b62fcc0ba80d30b1202ee118871a80ef05dc07b803501a2073c041825b00be01bc30d861d19e234cc00b8cdb0a2e345410e82210bca13e411882c5175500f604e807704aa02ec06f813b17b22ca40e7822f043a19ec695803d16de35945cf82b3159a00d40a1806e8567037c5ec81cf04aa2ca4117821d04262f3c01f864117d100f606f8179007a0b1a09dc3ff02762d142fd803502ea06460cf81f6827709540e7813b006a0fb209dc13b161235945ac825501be067c58e80f90da20acc15c814316b618bc0c843ff81be0ffc5a28ad902ea084c200803f181511161de8096880309541098c4b1816072c11980950c5618b43348d2f0d22078c6e98dca87ff10041ff85210a2a1112290c14515d2145628a817501be1be228ac80f0ce511165638acb007a35945644401839e095420080df158e08bc0ba8721043910060e780df04aa084c3258965080205d438d8b2f0b563082200cb57166a08b44b285ab16b50ffe0e780df04aa0fb45638673039e0954116821d0c822d6a1f6c0df02ea0b1e11787188177010c62280430df60bf45f7407797a601dc613409d808630cc04e8c2917b630ec56d82fd17e6046c05d8c54848303e412d81cf00be01bc30d8cf919e21a7c00b812f1be2345208dc14902862e346b28bb2817703640cf80bb1766359438e8b8c817703e404180bb0076314408d861b1ae20e4c62c411b84b6017c67c8cf10d3e04bc68a83d707b6110c28f870b18a502ee12d81cf00be01bc30d8cf919e21a7c00b812f1a2a0f5c1ed830b0886147c6f7409d9866010c04e8c2714fe2b6406d811b170e02ec5f78c471aca2ebc0a18bd9034e18bc624411b81b62f64041825500be0b9c07b803705fa2fbc0cf8173029222b430d861d0c42376434f8cdb0c1e14540b0811b023a06e415082c7082612f435886790915027612080e7188630cc366809d159a2f8c1f68b6f1aca2e7c0a1870f17d10fb60678253029222b4311869117fd027612080e70d9a310c021809d0c2d064602f8085072a35c430d8cf919e21a7c36c8d150892112c22285250a421af41f6409d8d4a359404e818f829e050c5dd409d8d4a35945f38401013a1c3c0c781710d5a2efa0c7c22b1aca013c0cf80c1039e094c3928ba901f22fda04ecd65080208ac5f3804f019e2aac60e8bb90e4a05c404e818f03220ffc0378d7100760dc42fe8c6b0a2607c4017833e8d4b1a9463f8b970e1f033c12983930b56362c6b846cd8df62f22356c0df0d5a321c1c9839118f91ab606f8c7b18ee0ffc1ca8d708803067c06f81cf00be094c042821d0d9a100433d8d170a3e2ee46958d051ac603e46b886d907ae0d341b88443037631ba352c13b172509066218c3300860b9c62d8711148e2b343528b6f1aca2e7c0a181a117ce2f3c1208171031e06443878be88d4b073c1298149006e22b45f3861b0c3a2f3c6788d3319b601440fa8d15043a08842f2822b1a4e0a8c05182c902e21ab408d86a501ea0af2388cc5b1886010c30b87110036013c0288d350e5605240a18b668803094c042821d12ca19ec68b8d2b1ac610046b8472b97ce2e640b98b7c8e23067c06f87331aca1c445568bbf02862f9c610824102e2063c0c88c8300de00ec2fe83c918d91c466b2819f01be073c02f8253010a0224395814317720e4c2d589650456029c1da8c7907ae0f6c1ef8bb70e222f02395cd65033e037c5f3872b0456028c0538171096e063c3878c1d17520e4c643c3ff1ae11c3e06f8c831ae235ac1c98aab0e1e31aa641c0df1abd1cce3998b9782762e5a399c1b30e6631fe0a48b95829e)))) (q (q (ReplayFast.packedGroup 6 0x19ee3048603129d19e61dc83b716090ade15b83548ce72c340a38af48cd3039c585431f87b60dec18f83588cc300d41dc80968cbb015409142818a6a080204acd5b012909c60468271019909f602e8d028437094c13e82810435087612981cd045a0872325c3e90a460d5a320c10302710d161f783448c770b3c2724637896e02840ce462d895a13ca315c4f70a19189e25685fc8c3312b41b641278846127a090c12700360482241c5d50905185e20e86a68bf710741b6423b84e608ea2e2c5710bf90d1618d836a86770cec00f83448b1319fc1544415882a1fb2290c4a7083a10f228ec3af030510c636e86ff0a1616fc218451b883a0da228bc2990b61055e07781568a2b106c21e44ff83ba351a27cc4fd0ad1134627f80308383070406644bd823205fa20cc2a10595105630187f087f7104c24843ed84e20b3c17a43c980be1b1c6898cd70d8600346e54353810e0f9434f43518112039c066434d8952128a1a5c31107020cae1ab831f9b6a01ca10fc3f508a6087c24c81c109a10c4e01d80db071a01ca162c5010ad10ae6258819c856f36d403842b1808e029212ec1031a69087e24c821e83ef167c291858c831f068c0fb418388461294266849c817703f40c1816a813b15cc04e403d845a07344b24017807a005c05d821515b20c1c2fd8bee817700f405d818f01b203741838bf8831f02ec01e818f01c20854573418f807a0c1c10a8ace8177005c05d862d031d064601c8072831f06446b2818f17f508fe29585310bb506460c88149186106465ca8b76817706440e7803d0c5a0ae45668acf01762b34573823f05f62b7211fc19f039e017c08d83dd07b62bac56f82ef159603ec0c5c459027102ee05d82fb0315064600b82b915aa18b45f08bec8237021412e82c319d5005e00b811b05722b6406e8c4682c733746e5411b802e046c06e80d90c5a2fe208dc03d02c6005c01e81910235079609184b50331064610a82ff03c9055e64f84ea8237046c01e8191002e02bc10a8d6502ad079656780e115cd046e0c881cf007a046c10a818b95ba1c045644157839e2b7456582c30696352c110411b860e085405dcac902e62b3a00bc03d05f6005c0c880bb007a2f646208157168a00d4037861d19b618a40d4805f0106098430d869f19e236645d7820f1816072c0c58dcb05620adc08d863a82af31040ab8bd88317072c6b78cdd03e9055e074808904c206a46cc8baf00ca020c02f820f1816312c0e58d6f0c3633c434f8dcb07ae1494626826d019902ee00b803d042a2b6200bc03d05f6005a021c3f51bd9005e05d8191007a005c5ee804302ae07940c5861a83cb162459441578176005c01e819100862ca412d81cf069a0874118815680872f7402181a31792062c30d8d6f00de2f3c01b8d4d03122dba0c5c25b039e33c4699851705d60882021c3071792010c6af8d6f02af083c5e7404381d2096c0e781711a9a2f3c3918d6f0456187405480a30b0e17141da804f00a62dbc5ef8be9007214241c681e502320caa00bc0bb032200f400b80e901de19040ab8b5117ea31840ba804318c5058601a8387077a01c40adcd5b012d055e320825b039e0b0c1a6822082531894327840a802f02ec0c8825b039e021402f803d06a204a40b081a903162d4401a806f0c3618746788d330c52336c28b8d1504421794162815702b6359404b8017171e13e408e8415063e146c189852718cd062e0d4864104b6073c042805f047e34ec5c780f7006e01bc30d861d19e234cc00b8cdb0a2e345411084f90bca0b140ab811d082a147430c82bc82c300f40c880bb06a2096c0e7808500be05841a6822105860b145a8803500de186c30e8cf10d3e18a466d85171a2a17940c5811b9bb2046a1a6c25b010a017c33d8d171a5634bc6b1806f1ae234541eb803b006a0dc41a6851f16a630545aa4161807a064405d816106a2096c11f835317ea1c745c7804f014605c412d808500be06dc0fb86610cba00ec6958d2f0d3e31746b88d1507ae0dc41a6851f182a317a1b7c5750ad90d4e044806504b6073c042805f1a762e3c07b803700de186c678869f002e34541eb830b06a6033462f826d06de31a422c83eb18c9058612d81cf010a017c161862b044205c433d8d171a9a34ac6978d631ade01bc6b88d1507ae00ec1b8834d0a3e306460a8c1a823703dc0bb801702c2025c08e84f906a6106418f811a86a3096c0e78351176a0b0c315822102e219ec6958d6f00de2ea401a83ec86a3096c1e48ce1056a03e41a8820f182d0d4612d8ce1056a073c042805f007235bc30d8cf919e21a7c00b812f1a2a0f5c185844306a2147c6f68c5e87db353458e423f845608fc3918c16817700f417d80ba850f13f42414243804e34d205dc19104b6073c042805f007a02ec07680e901de2b3456e8acf158e190457382c302ea18dc12182210c2e06e40028d170c4e358c1fd8096817700f405d8163842a2b3205dc19104b600f40b18307050e02ec56e83ed159d02ee12d80bb0a42096c05d82110a2a2faa143c09104b6073c0b881750d6a2b3c5fa80490586088433d8d0506962e8c375811e82c7064412d81cf010a017c01e82870c5a190415c8add158e2b3c1618d69011218dc1108acb037219f468b806509b633dc6b1816307ae121425e8aeb1956033456f826d07d2) (q (ReplayFast.packedGroup 6 0x165c28085388e1f0f1c386c3170765126624c816e8e030b7c64746fb890e0592371c49b15c51b6e12d81fa8cbf015c1ce833e88ab041c22a81388b7b06b409a45bb8b7616f4402811510ed16f60888119106116ee40f8863022623722c4c7370e8a046439e45198a321d5408a875c8a33044c088878e8913019409c80270199100616d85fc86a716ec2de876a847713f404e823b0ad10aee17285830142092a14ac01b1ba1091602980aa83e7023c0468400838f1624383416382c601ca0bbc4af0575005e1218245002e071c0f9877502ee0a5425a8488852b1dcc39d82a3004e0064046808b0ef2048c23d811505561a5434e86a10cee1cc414a843282ef1dcc39d82a302ee1de41a9847b0ee105de0bb84898e4a1df43b9873b01161d4c03f811102b22d7c095877b0c1605cc3c04353811e022c207841309461df215dc57b0e390a56209877b0c161c6a0bbc1770e3107ce14782e10112023439741e58cce1a6a0e3c017048a1ddc38082e10112023414a872283070a7c08882aa82f30a7c155407f804e006408f4017848a090c00b807f0f4105de171808901161d7a09ec5e91b9901fe2f1808f004e006404687430f1a0a7c03f811f0eb6044415586950d3a1b8c33b860b0f6204f43d587250f5e05cc3d684710256105c2278b6316ce121c3d34173895a145209ec08f08f610cc20884130f5a060c3d7407f85c607940e186fa802f09141218089011a022c00b82e303ca0c1c17e81c302e61c3409e82e303ca0c1c17e8173018a023c044807f011a00a40bb81c702f207cc1198b19056a2cea0f9cbad056a30920bcc201041a05e20e3c089011a30dc1198b4082f3147c0d482e905da071c5a28b19167e2d24562805d0de2036c5a18535169616840bc41c78a3e08cc01f8bad15ae30f461d805d01a20d2c61c8535187e0d4c0bc861b0aaa01ca0bcc3e50b1e19246a4417785c6079418382fd02e603140478089011a00a40bb8c070e9e2e945988c0b180a06a41748201041a017406a8c0f0a3e2b443788c090a6a30442d0835319b105de047808d04560064014817882e708ac047808900320234014817305861e6c0bc876e82e708ac0478019011a00a40e3401784560914121808f003202340148017060e0bf4388817302ee071e3c3873302f302740f84177804e006408f808902b20b0c0bc8b03045e2e2a0b9c0bd038e0c0c17e8307004e006408f822b01120234014808b02e61e2c3a08111144a2dac57f8b8302b2024c11987a50f462dec252865e82e7009c00c811f01120234045813d02b205dc0bc8aff046605ca0bcc7470e4a1d24088879282e71b6c5c28b7b056a08145bf413d964a2e745ea8bd7056a08cc5e882051795005e0138019023e0914121808f011a022c0b987590eae1ce42f182a302f204f4161809d0ece078469f86950d420af415d860b025607cc3b28761002e060c3b184890a3213d4304870f0ad904f639c80270032047c046813d16e62d8c0a28b88827b1ce4046813d174205045f8413d827a052c5d84179811e023404e875704560064014808b03e21d9c0f08b69178604f45cd4173804e006408f822b0486023c044808d0052022c0b987a90f4e05e458a8b21027a1cfc04e81f10e96078459147a9804e006408f8173018a022416182f50df105e6117823102f22f1c1078bc28f4f02240458af7045e08c45b6820f16d105de044808d167e05dc5c1479b846208b45a6479185ce0c223c3c089011608c41168b268edf2ccc1178c128e3b023c04483d082e7023438e817302ea05dc5b941738e3a02240468aff02e62caa3afc4b1038606623a7cc07174a0ad4600473185461d3a392c08f0116129c39846db8db61c9417e8b648e8f1d7c3b7873f02321d1a3b7c11302221e423afc7390eae04543af474f8bce04ac36d82bc8e4b2d7c57a817516c11b6e5b182c316bd108e2f38cbe882310442358432848b1ee412287870ede05643ec8423094a1c92211c7b9048a1e1c3b781590fb21ea4047808b0846128425187d10972103c20e87cd0e9e179c095846b0226113c36d84328f0f1ea415182e30112009c00c808b0e9e1e6c0f281c30fc61e1c0cd81230bbe17f430685710fe51e1e25a84ab0f9a1f6420984750ee304543b5c4330e570aac390c67f0dc1079604480270032022c0f242458112009c00c808b0e561dbc171879b0e4209143c3876b060e07960f281928ed7023c046873303c202743f44733811202340458b23179608bc5e647218f361ea40ef87211a4d1cc620e84a2848b0b8c044808d0116091412683070bee0662395c72b0e6205c4044802700320234045874f023e1e6c0888af716d208c45b5473182e202240138019011a022c107874f023e1e6c0888af716da08bc5b5472b8f0e0224046872b0f0e0b84044808d041e1cbe2bb824a8e570a3c12247258fc6181c3fd47238afa092a390c2ed0ff51c76044808d01162c945e2817916d50d2e1f0834a8e37023c3be81830f011c6630587808df31be45ba817716591c4630187708e1f15c43b54423811e022c21184a28e1b182c3d347018c121ed237dc60b0f611be60b9817516051bae04282531a9103e607c827c8d9b021c1f1869e8d7b09840d886c28997137426546b5859e05aa11cc26704721ab60e982288d4b154c2a789468cfb15242a685451281) (ReplayFast.packedGroup 6 0x11ec42645b98b721432380c47b08d220ea2f3c57b0e01113e2f3844e901b203434a444f8256113a3bbc327064a24ba246c29f0eed113e227848c912b0a7c08a82aa90ef015439a440383c208d420182ae8d771a5c323444f8d76113a124c06904911dae14f84130ed5218e0cb81991053013c091481f822a1342407c0c309ad203665b848c900b014c0cd4777822a1dda3f8c5e90fe11ffe1b0839c8f270d843c947f186c214fa3f6c57919851fa608a8828867b0074017833c8fcb261423e88388fc7065429e42a7854a0a9c01847db811602240cd47d587ee0652377c5dd0afe1c0235dc6bb0ddd18ae0f2862a8f2312fc3c847d381261ee22fdc4a70bf51f4619b836c8f9b12b427547c9936e181c4e247c5898e12fc4d147c18bbe15ec25984008f7f131c4cf47b9853e0444659817e8f6b180c43447b38c1627323cdc6e90f351ec602c834088630c9c21847af82262092395c5c70b9214e2268c72b086d0a6e14d85b68673110426a833909a11e8e6b085b68f3b1e8c3ce47ad853213e23bbc72b0eed1eae02880aa8f530a7c15443c181260f02374c60b0dd11e9e30188f28f4b078404982348f47182c37d47a1853e0ab2382c9e30c0e272a2e1c7050e0e19fc33b82ad0b8610d2399c7330c0e182c4cc479d9156181c44a479b91fe181c47447958d2e05e23c9c5e90a71106620c83fa8f2313044cd40bb817613b23c7c78f0c0a180c4ca478f932e18244cc478d8f1a1e3c302860313a51e3e3c689d50c12275a3c6c6070c1a182c4f5478b895e13aa36ec02d003e048a212c425006110ce39486970dba0aac2e184328f07046408a880c8f0300c415384270bb51dd60718c788ee71a643774419997a12f20eec41903ba34fa0f7c33903de10ea3b7c6030c1223f23b4c8ff0c0a23ea3afc7590c0a182447f475991fa180c47d446d88da20b2399c9830c06261237dc603112d1ba630188ea8d731ae426e84e714a91af60d987908d73294c2718ab68d4b11cc23a8822823706a408d462f81ba18ba341c0dd0e651a063cd876e8cdf038c6c945ff80be1af2265c3dd09950c7e06e831e83ef0fa40fb45f981121d7a04cc5770eb100fe01f8098847717e411d45d983561bea2afc5450d49111606b84448abb09ac6d344f98af616da0b0c0d702c1138607086e8891f037c373428187c21b7a113c277050107562b984f882fb1dcc04180870102021435c85710aee15cc3c187e503c208d434086a90f0e1ecc0ea817d168a2ca42ae82cf16ba13845a8417d83aa15c435c85730fca1dcc3418081010e02142bb878303c208d434086a90f0e1ecc65b83b50106089c5ec8c0b02fa014425c80ab091e059c3ea422783aa15c435c85730fca1dcc0408087010a15dc3c181e1046a1a0435487870f66020c2ae82270bb2308c5e782cf182e13862ff87f483ab15c435c85730fca1dcc3418081010e02142bb878303c208d4343866f077e1a0465b80830abe075459284e10972126c24787d489c302040428781168e13843ba41d58abe15c435c85730fca1dcc0408087010a15dc3c181e1046a1a0435487870f6632dc2fc808302fa12e424787d509362f2c0ea85d980a207c20bec08701021a0c0428783046a1a1c33783bf0d021aa43c387b30cb232dc1da80830f021dd40be85d90faa1384247417d810602040428769015605f402884e318191e26294832a8bb317e42fb8167093e176416b47878106021420c47818bee13aa3bfc3f90efb09cc066477b9b1601ca3bcc1e104691dd634185f7010e020404285770ae61dfc3ed81e1046a1a043438cb70cde0f0418e83270f920db40418087081e107424887d28d73182430287f88d071a0c2bc857f0d721f02341c6830f7e15ec3f286050fd51a0e34185750ae21f02341c6830ee91ae630487c28d07020404281e1046a1a0c34c86b90b83170415446b9810a02040f082350d061ae4286854f0aea1f0a3bbc11508211dd630287890b061f123b9c5710f2a18143ce477189fa15cc26a437581b60cae19583748db7073c36d476780aa04923b2c8010ffe11dc405443d895a10f22a5c5510a9615544ed476393220c9c4b347618a8615442a789488cfb250c33e893e8eb700d43ad4499821612623afc06301ca034a099cce302650ac607282b08ebb0bd416d82d68eb7034404a806e865301141c2850906511d6611182468eaf16ac64a40a380a6028a237c46b08de11c44c147258a521c920b6c49b02d91d5610784d48ea70c0c2fe47458a4e095406f83c906b6003c00a86108da30ad4368409984660262370c6e10cfe0aba3a0c0db04aa1a7c13e861b000a01ba2e7c7410e8a173a3a7c1cf0ded1d260f285108e8b0dfc1c0837b1901173e2e787408e87096c68a45cf80d2173a3a0c06900c62b84572806900c62b84579806900c62b841bb8af08b0f161c345473f828a06840de45cf8b9e0e441c98c748b9f31c41ca8c728a8309846cc453d8a82173c29e473b801e0d6a39cc1cb0c2103e60d380f886570054003832a838f071c31547379af209fa31bc1fb19c604d22c4c2e50c6d146628c85888e431c846a344fb80d2019c27d853e8e671884362837b06aa002403847318aca159c29c461184aa1bda1bac6111b950c36186837506a91cbe0e5872584c6372a391cc2f0da91c7602380e500f91c6e1fb836a8e33))) (q (ReplayFast.packedGroup 6 0x4540a584730ea221340ab8b248297210c0a582430c1a216a121cb470b5d052e2f98cb51095050635281410f2e23a40ab876882831a9423d873d0281045e2ef814b022e1cca0a5c5df168a1f1a08bc7db02ae177c3c74075872a177c2ee85bb06ba01d4217842d022e052c08c880b0eca1ff42f1829f0486201c27b86fd0a15052e08b85df0a321f6c3528141903a208c0ab86091041045e23d81150226219a03ac5df06ba17342fa811700ea206446681410296290c52b82fd04ba0b4c54b88e305da234208bc5df100205040a585df10d617342fa8a4314ae097417e82d3152e21fc176887080eb2d442ef85dd0b760d7408882b100ea209c5038391156501d61ae85df0bba16ec5a88111022e0ac41b88a0700ea1884309860b09010ac62ef85f50be208541098a6503c2204412782b109f229c21cac5df10060e5423d88750222236a4e3ca9f00b223521c5c38b07222a6a472c1cb100b09546e544df8d72294426f84e715610f1e1e383428fd3116457047a38be617742fa85df062e1c341a1849b10090e5647285df12f20464442435d86ba17b41ca45af8be216bc3d18b450b8e172c64f80cd07ee117a1cac7e906fa0e3c1ca83890bba177c54d8a03154624d6026872691ab17742ef87268fd3177c49a87e911a90d7659f8b450bba090c3ed88ad169e0d742f887a29037177c2178732899f133c275435d968a090c3ed88ad0be6271c1ae80cd168e2d0c40d81c109e522b62ee88ad08f62d240ab8b3d109e2d4e2a48850969311ec23988470a8a2112456c5dd0bbe2d240ab897f0a8a22b44be497f92fe11f44194b518bbe238441b811110f9211e239847b108d206e2ee85df169a206c35288e8968717742ef85bb167a2d0c4058b4b90fa04544334b3d9692153c2a28b4a938f271c3edc10f0be617d42ef87db0e8d271e2e585c708be090c5a2839d00f603342678b3d16a22d244e3884988e611ec4244b518bba2d3e2ef876910362d364c589950a86264240dc5dd1036045442d854310a52d2e23d885684872d142e485c70b960d8429c853f08c6117c13b83f90486033403d839c938f17742ef85490a9e271a5a4c5dd0bbe2d244c3c5490a9e261a5a4c5dd0bbe263e4c48545131d2d1e2f8829a968b171c2e5806500d2118a5a1c5df1686150c4ca811911f52d0e2ef8991023223da5a0c8a30a86229a59fc5df0bda23944bc81151085055e2f985f10b6e055c279483d88f620f259ec5c70be2172c061835d193e117a416c11510b5206e42c811511ed200e2ef881b10060464416421b81c6086a59dc0ff00611f4625987d08f8b0fe43e24aeb81b616ac57548998a9e2262053c047014d2cd60b984ad00ae0db22f3c5010bcd035611980d519e92cce2fa85f3032d2cc64d6885908d62642597c26103f12cb62938adc8f130fa43c44b2b81a201ca594c4b307f905d65868b7102ea2de2593c60310a92c96304885c9647180c30488a896430b8c0cc4b1d87e21c320dbc1a1028606da58ac31107c20d5a579c03500e12bc6302885a85930a8c1644aed8d22123a10dc259199d07360e6822d04350bbe5818af515ee2bf41778afe95d7094c1414ae9883a1362573c4ad036613ca572c0490245271e4e3898708e6276a570c3ef063637b256fc5250e5e19d432a855695bb0f241ab8adb801e2b6600a86f68d0715cc341434d875e0d3256bc0fb02712b5608c81788e6f036c39b807295a301646e781f0948f0f6420448b580b207c240ac8b5102a11cc40848bd916e22f423a8816916b11f423d88b49027204c5234acf884e118a566c05907590dd612a83749597038c6dd4ac980b6360a563c0e304fe1024562c64f0d2529561ed844b06190be617c85fc89ab15dc27e81eb09a91a0e27e856a8ce3036c03941b781b206dc69680708cdf096433745e78ae2179a1e7c4af09e5026616e8098807f035401f4127894a049a1e6c05d19fd0ade1e785f70799004e338862100de001c6e5400582861a0c1bd80c90db2004c00282b681f3020c07c49b783fe14ea4cec1191a8d1f8e6638cb11a8d1f161368da68ba317442e9810c81cb16542da40a781ca029a0c3c2e3030d14ce29985da85730b8c0e182b88e8306740cc80fd0cb91cb602b812285131f1414489b6824f133409346ef8cfe1cb42f7432d865a107c1b445e78b2215aa27dc08b011a0b5a1d6c08f0759111652a87e28083010422243ad862e00c2179c12f00161a7a168c3f506d50aee02f8740851313044ce40ff81fe04042ed41ef8aee17f208dc1cf0235061e25885fc804b15dc0c380250bba088c27e85770ada15ac1f98ac505a2174c04781ef05760eb42f382a709f6324a0c3c5dd09561002012c22309fa15dc2b6856b07e6023c2ee83b3004a088c1728577158a0bcc16a80cd0512092c0c385fc85e70bcc06642d1811e0b9465682d102ce0bcc06680250dde0eca562c2e501360a4c1254a7f88e220d24a3c99510b611ac4d748b3804e251a409c8b308d211ec40948b3916611c44084a718c1220d252ac5e90a75291e45b88b908d6205a3a4c7490551267e69a84628bc317842f1891a91eb15142a788f4933723140f088f6930b151c4f247bb8b9e1eea4c1c7290bdd251e00c81230fb525064a88605129912e625c84ec889f105c227493f896232d246ec603139922b623e88309077) (q (ReplayFast.packedGroup 6 0x2c2c584839301ba1b9c261840a8b170fdc6f6458784062bea1c4c0ef0c650c7e1ed803907261224312864f0c361a1436080dd07122c4c2cf852308160c7c6c68b0907e22c3c260858a87130f6c01c83930912189432780dd07f22c3c2d38db083c7167c588404584162064580400f841a2c34585886b07122c440ba80eb00c6003c58383f7167a2bfc066838915fa2c441368b0101c616ac10981cf04b62c1457d8519008a08b4416858703c52d0e13688d487130e24435cb0d009a2c44075807d072e2c2c0078b0687132c4457e8b13160a21ac586838904262d0a435cb110b4221aa5a1cafb0a322b7a59fc371071a0dac18a8b04967b0fdc0758063011a1df2400c1750a4e14945838b9116251c4e0718b0a8dd709bc57f808504d22c0413b8b1300ba094407183df0b4a2002371cb130b4a0f7c071851f04a2032c22183610e262bd402e81ad167a2bf41378aff0dc61baa59ec1ad00ba0ad431b86c31a5234bc00881fa8c6f002c00686368e270d9438947758b4a1dd258dc811162506f653881bc95a7337403944d79b3a135a558c54115530bec5814a71828634d457a4a6f8886113441c4a478d82134c09b8b070a3e1f741ac49c788b22c3a4bec3dd1afd25960a78d7091eb1594476c50b09b1126603484988acf081457d4499859e126450588ed1612063424d845702de159c65c48ed87ea09c458680cf00ba0f6404386350c1e051427381bc91b7149458842f38daa1b4c68282f291ab018c07680cc832702c405b83db07b20f741ef8b0716122c3c589808f15c21f140c98b0091a30d5c466c527162122f6075866915821fcc43ac039091121c601c834a907304e457a46c787be2c4a308c44b1619122606e8072801f05d407580631072003c00a8311161221c436383f30912149c57e82770199122607587f300c60f6c1ac84430896111c57a8b0f0c8212243e280d315ee09dc5808b0303522bf40718610907320e4438cb1303ee21aa41cc0eb0fe60f6c363835706aa149c221844b088e2bf457a8b0f04ee0fe424446c782ea03ac03186c719ae20e468986d50fe60f6c1fc8b0f09ba219c435c215160121a617f8b0290cf038c2d5840a90730334128827304ee2bfc57e81cf0a4e372a416c22d04fd209e02f86390dee1b2c00a83a68e9f02143a7481d802a1c9240cc1f7162120560ba8b10827714943a186750cc604ec408c3df1615201e2d0852504aa200c0068dcb0cea198c2c6480384aa017c400cd490dc719242c64409816e2c2c0fb8b070dc6168457183b5081204ec32486d68dc72c2c0fb8b070dc62bdc0d381ab15ea2c3c3fec4591b7d1b8e24d8b0f035e097457a42ef95f203c40d180d31605058e001800d02c5064e28f83f500d214d457e8b1104aa05d417780cd161603ac56083930dce2c240c986e28dcf021c1ec8da483270d84075839f1b7e064a371c3f500d22c440ba82ef019a03ac560853515fa09540c684590ff60f1617e8b0285df2c4429a8afd0a3e09e41398b0315fe1d0c697868d161616ac37341938a6a2bd45058193078a1b8c2b2855b05f20bba1e2c1930a6a2bf40348b1102ea1f14580825514160f1458580e305f22c0c0d68b030a6a2bf4505880108b21ff2400c7fb15820134075839700f91ff609c8455020a08fa3fdcaf50ce636623fbc40b09ba2c320fbc66f04b21a2434281f68c972c0412c85a501c60dec5888ad30d8e188c6cf864a8fe70ddc586437d961a0df458847df95821f761bf8b0c8f9f09e424947c787b62c2a3d7c725160d1c4e13283df032a0dac22184590a3e2c3c58686010362163c265861f0e251e7e2cf8b0a89ff13fc6a2412987be03742d281291ae11e5e172809b03391e0e23d847d12f91da6229845703b51d9607189648ea3182c45f474d8e9a08c41168b1a8e9b2c5c1178ba68e97205445e47478afa20e21dec45d0bb50ede1db8b9307762c2a1dbc3bd076e2c22391c0dd0e46184a39ec3db09ce0ddc2054711957e2a9c2948a788dfb01641a14125809e04921e3c0530bba177c1e346a580ae04921e3c317078d184e1db8a468c1b17742ef801d1b9d179e2f385250a4e2aa22f3ca7b0a4629ba2d7c05311a915f63c187af10d1124e2eb85630eb90f0e171812083270f0c2498b1c82eb05d42be86030f3d05d630686fd0c1a1a9400c8027032605c408f85af0bce0224045811102e9179e2d7857d0dfa11f4238862d0afa023407486130a8a179c3ef46fd8afa023407486fc832716bc2be808901161cf40c987108e7b1a942d78089004e0064045811f096a2c82352c5af0afa022401380190116048c0c987110afa17b435246fd8e96179c2a2874c8d4b022c2d780890032009c09181930e8e05d2306c57d0c121832309c7dd02e61f3a306c57d0c061fda2d7c2fd05a915f627d87f30c0a1fea28ccafb0a122c12285c4d7094a128a27dc57119850b56046808b002e0b6c16a43398afe0ce227cc34507a10a46148857d0b6d03a6046808f0139026611182dd0132093407480a48297281c0a58ab289ef177c47d882d1329055e1bd838702ad12062e685f5085b13ec00b43958c0623f21aec60310b90b4e2f885b68563151442b424399be04c20abc9c7154d052e1bd8aa6828323d4476854911dd045e06e80db151501d608b87db00ea050408a814b0c06045c3ed80750282) (ReplayFast.packedGroup 6 0x97c0818af7010602bc0d4806115fa017c08281070a0618e4365831100be282c1d3848508ba176c2b1811a88bb116c26c445586b2097c0818af7010602bc0d4806115fa017c0168105020e140c31c86cb08aa33dc0798a0b161e14b458484870bb20b0c57f85630bb60e9c1888b0708ba162a296caf70a33017c2b2811b82362bfa281ca0b0a062c3c1f383e3160e2c241dec58b0ac20ef2281c4cb0f8e2c1a265c4590b1511561ac825f02062bdc0d4806115fa017c0418107020a02bc505863507d62c3c58583db07b22c1c5848459047e2b821f5c3dd16150d6612f8b1302062bdc0d4806115fa017c04180af05a20d1c31a86c30c3e344c6df844306b22c1c2948ad906b50d66221810315ee06a422c8b0f161a18042658b0a868f041408183eb07d20f945878b0716122bbc57042d185a217a46df42d1820e041450585010bb50996408874e81bf0fa40228ac106f618542918b1080c3041c082802b141608040308b0701b314bc29b85da80c3282c0838105005608040868b1302062bdc057834701b20184560825f01be06ac58783f116122c2c132864a84bf037458540df941604340308ac116260fa428f808304bd018658983e900c20d1c041800f05a22be45808b11033e037c6a48691105903665058107020a00ac100810d162603645608045161503660138021019a033c5058107020a00ac100810d16260fa428f810315ee020c05780d904bf1f7430a40d9804e0084066819f15f219a46d3864a815f00ac505825101b202bc589820104be2bd408281070219097e0138251004202bc589802b01b208042cb80cd1622147c22a8b07017202d4079825f0a06083456083810a3204ac0a1835915f21b241028625117a2bea28cc611025d140e308813489cb0834560425f84a200ac06c82011622147c22a8b07017219143648b0b06f218441ac40af88aa036405782510056161412c8b0104be2c24132cb070402080c28f82d115f62b044388b1084bf0964580825f15fe0994581858508aa2c1c06c8251004e00ac100820305a22bec5608b110e620fb42e88b0b052e0c7c319445581b2130c22a8b12898700ac1134455804e0944010845516120fbc0668259052e2c0222ac3a101b20944016801b0042009c0158a0b0402089c28082c50a6e2c4c0ea856f0aea15dc588825904522c04153879f0406082c2ed8b0b15f62b04642839300721c8c1a18b0485271764584410d8a5a14ca06ccafd04b62bfc1308b0305260b3c01680270042006c153845504c62c4c0158a0b0ac603645878499084e1e0422d810c893323d421584d881b32bf412d8aff04c62c4c2b28b0904c22c0c14982cf15ee0b0412a8b01004e094422a88d5158200842ae8af9161602e405a80f3005a138c24385d90c9a194c69586cb0ca20e9c26480090622110c58387d5161a0dc406c429395fa0954580802704a211541308b030042033412d8aff00560a4c272445595fa0984581825105ea098c58983f316120fdc583831107f22c3c585825b15fe098458180b901e60b041678af70bb2193468987f311a11116586814f03b70bf457c41c98a4a098c6e586750c9e198c26140238a061614017802b1416008c57a813908aa0d9c2f4836103b61112011c51f004607f457e4023893203740e480290046098c28c8085010e2bfc584826703a60fbc57d88d5019a2b040778af91b96050c678861b1add146613183df01ba072437b44998052008c0d781a1035a2c3c57c8b0307ea157224bcb1102ea125c14b8da2892f0fdc18f8b06891f21ac038445787be0994361430d8d922c142298b0707b629541868af5088636fa229c37109ce012c58783dd05df219c588404b86360fbc034837109ce0374588839f0b56219c20683df076a2c4c57182ef0aca156c143849715f62bfc025858b0b32114a025c04b0b56282c22b8ca3044e07c457e822b039e1d921dbc0dd16120edc1ec840685df06cc034827b162205d424782ef0931123e588817503be0dc40348397160a14642478b0300f6034a247c5ab09ce0374247868d0d1e1a4c35b860f0c9e155c39f840d0a3e2bd43f483b689332b040a7862e88a701ec066432987ee09b440a88d486172c2c58680dd15fa2c1c0e587250cea193c0078af903c61cf206cc0d9029e01c2168c20b0a790ade588831f15f504ce042822d19f901e6588807906362c2418a8b0506162c2c15b83b707b22c2c1c280dd001e2be458684e7125a101c36a86bf06522bec1088b010b5624bc59e84f280f30fd40078af905a206542218459161a2bd403c8afd0a6a2c4c588817502662c2c07cc3df01f104ce1288259026503e60d0805d01ba139c2cf838f05e6102a03ccb1100f22c2c1fa800f15f205d407c825104aa04ce46a8b0081f30b4428f83f5032a110c22c8af5034204cc58180dd0e9e03e457f849915ed01e6585800f15f20fd40ca845915ea0684229844305a2147c0318a0b07be0f645898b09047e023c0998b0301a609e417a8079054d04ce15a8133165d2d2600780e115f121ae1c88b0c81c3051458640dd81ba03844354b4799be35c25a2c67315811a161c98684967b17dc2db486b95f2003c560482d84b2347a342c3dd159111262248b0c827701a40ba80cd04e209d41358aff15fa04ec580458f87262c2a261c26307ae0fd41f7858f161e))))) (q (q (q (ReplayFast.packedGroup 6 0xeda098c0af026e2bfc0428ac8815b018457a80af01e60f5c1fa83ef161e2c2458581af010e0374056827d025b087c57a40ad80c22bd41fa8449161d01c60308af5015e03cc03883d707ea0fbc5878b09161606bc04380dd089234a2038cb0b005a02b41b5851f032a018457a80af01ba04b45878b0d04422b040fa81310ce60e445808643019204d466b862115fa01c400381fa8443003c03c814515f107d601680ad032a2c340308131019219cc1c8862103f104b606e802d015a0dac28f8195084e110c0308af5015e03cc50581af07ba34a4041863715ee2bf408480d8815b01841b880ad019218840fa8ac1025a2bf409a8b010ce607e63898d70827700ac1ef8227162504d609a8811027504b60fa8ac1015a0324310864319ae0dc405781cd025a2c04058813483eb02b4322864f06e2009c007839715f22c2c5828b0d09ce0edc1868b01026a0ca4363412d86e202bc0968072839b19c4096c00703e902b61b8806115ea00b45058221160604b405680b7035e06840d38b0f15f22bdc007810902162b040e68afd026237b40fc823f0cd2046e08d8b128263018457a80f3088619cc09841f9826a2c04057802d141637b428f823f03f22c4c33a85a50c9e135a0e6c0ad04ea0732096c06115ea03cc096422180c22bd407981ad025b04b410fcb49168904d60308af500ba02bc079802d043e09a4135826715fa2c0c57f81ad010a04d412f86c2843f018457a80af01e6008401380cd11aa033c0778b0b15822be40a181a1025a0f3406480030c42123a0e6c027004203340308af501e600b450581af0342069c5878af915ee003c10f8109158203646f6836b08860dc433982431ae104ee2618b12826b3414697813518ae1b6a083c64d1a5e073c081c2b503e9018605780f3005a282c0818105020e2bdc041806102760734589826d04f209cc13b8b0116062bfc57e87130586017c1688221160e132c58783bd161217641f18cec844301840e68b1304ee2bf4110827315fe073c05788cd1b95088603081cd162609dc57e810315ee09e4581827315fe0b0c0e780af08b9073603081cd1602099c1348aff15fa088433682d90a3e1d0a16cc2210cda01840e68b0104d22bf41338aff039e1ebc03081cd160209a457e810315ee09ac581826715fe0b0c08282d9019600b46f68aef161e2c443008525124908860818af700c20734580826b1606099c57f82c304d22bf40e780af044107361878afd039a2b0402d810315ee0184389813b010602bc0ff83471a921a44389882d162107360818af700c20c3c57e8275160609bc57f82c30e2607341038afa87131c4c294873904262bea1bec58f16210c3e408813b0e26067e4038b108277018406580c102062bdc0578021004e02b40d5819f03522c3c57c8b0301a6003c13a8b1315822bf408d8b070fba1e2208dc13b162101860818af7005a0084013806115fa0c3c06680cf074a2c4c08d8b0906fa2c1c1d18af907122c041d381ab161e11640ca837108122c421d3c02700420c3c06683a315f219a41d28b1307122c042d283df019e018457e810315ee020c1d3880287470e94589881107450e9e1d28b1300c2236c57e43a382062bdc0cf806115fa0e9458988db00c22bf402f810315ee020c057802700420c3c06680cf1a9219241d28b130b1a1e7c588437d874a2c4c0138021061e0334067806115fa040c57b80af0a520fa41d18af9033e0df21d1c0cf001e19a41acc7f30f122b0208dc3a516260f940138021061e0334067811b1606018457e805f02062bdc0418105015e03cc1d18b0706b22bbc17a8b0f058206ac67685d886b30e9458983e50742009c010830f019a033c08d8b0300c22bf40818af7020e02bc079835911da2c3a1d1c3a51626018457e852907450e9608d8b030206041c0828a0b074a124c2ed43a5861e0e9c2cd859d0206041408d8b03074a2c240138021019a033c57b80af01e61d7417a82c1051a2c04141868b19de1764587845b09310e9e5058103020a041c08d8b03074a2c2428f823f07462c1a1d2c5650eb90e8e0138021061e0334067806115fa040c57b80af07c20df40cf8af9001e19a43f9832b15810df61be8adc86b3017c0418358861f097c1874359835618d467b8bfd0bb10bfe17f8af8861f0f5c0308afd02062bdc057830f0356067c5878af907f20fd40078b13160e2c2c56085290fe60caa187c3d700c22bf402f810315ee020c0578d490d8618e466b8d130d960d64589830f07de2c1c5858529103a0f5c3f98356861f040c57b8083015e0f5c0308afd00be18e4365835902362c0c5848b1307ae020c057805f0c721b2c3618d2b1a26352432481d5061e121c58783f5160e2c2c29483110b1a0d5c20283a2861f0f5c016801b074e0e94188830f076a2c1c582833f06e20e5c56084451ae10d661eb83f707f20fcc5838b0f08aa2c2208dc06115fa017c0818af7010602bc0d4835904be046c1eb83f707f20fcc31c8b07161e2c243658455890e1b7a08dc35904be040c57b81a900c22bf40418107020a02bc505811b0a3e08fc583850315fe11542b28b0f16120f9c24388268a0702bc0e782c30e86117633682219a2e088222ac5630aca176c2f4850b08b9046e1ac825f02062bdc0308afd020e0414016850302361464584411b805a0d6422a84cb160e) (q (ReplayFast.packedGroup 6 0x34c0258b0315da1b5a064c25500be1d5a059c00f15f2068412a805f0e262c4404380b3001a2c2418d83ef161a0e3c0a288670daa0bcc6978443189e372a057c3f3168502b60078af909ce2c3201ecb010b561c4c10081d103b22bec01e8afe80f30e4c02d808704b20f5c3ba8ac90cf200cc18a80c680e301cc312864f0fed01861048b0d07220fd402d8a0b160201846f684590ed22bd433981f91a56080406e827504de09dc5818aff162606b4042845680c30c54582803b06362c2458683910e4616ac588405d800a110c2258838808b1c4c0028d2b1ae234d4339402795ea06b43fd4021800a34d200ac0670c461a440ba80cd1b4609dc5808b130e2620b2009c54115f900160098b070f8e2c2c12f80c9000a2bf40098b0700c22bd4057801515f206844668070802b004c583800515fa1fcc0138021002a2c4c0568b0f0f8a2c040078ac1119a0dd200acb0b00262c1c0028afd0a52097c064806115ea02bc03881a115f2003c1ac4005815a2c3c002826f15fe0214057826916021c4c0308af500ba09d458181ad0c721b2c00a86c31a0a032c079804515f236cc36c84e4802b005457b8013160e121424d8281161101160308af500262c1c308800f158200141348b010e26018457a8275160606b41378aff010a02bc03c4005802a2bdc08581090056282c0028b13021a0802002c0c91616097c0098b0700c22bd40228ac1000a2be40228ac100262c1c01080270c96080c15b8da68193004c58380610c222bd2022c013008a2c1a058c209160102b60568afd00c22bd40d78013160e1134057820916021c4c106820501622b0457d803900e618940988ac90d92147c39d40b1841a1f7a056c25f00262c1c0568b130a52018457a81af089a02bc03840ad815a2c040308af5035e004c583844d015e03cc12f80b11a52032415a886915f103260568b0104be018457a81af00262c1c22680af01e609f40a18215158102b60308af5035e004c583844d015a2b040078af90e8a2c42056c71300c22bd40d78013160e113405780710a522c4c05680b1810a021c57f8565161102b60308af5015e06bc0098b07089a01e6079867304f901c61e48adb06b500560388015162601e457e806115ea069c0418013160e02bc0798021004e09b412f80b1019a23540778ac115f22c2c0a183db015a0f32058c0151626018457a81a70106004c583805d015e0f5c1f983f90c722c245878b0b0d9202c2038c0151626018457a81a70106004c583805d015e2c0438980d90c721b2403883f307f22c245878b0b01630c4422687f306a901c6580806115ea01e457e8071056a2c0c0588155005a006c01080270192018457a8a0b02aa174400a8b13160202c4038807915fa0ad458180df161e1c4c0d380af0106017406c8d6319de03cc17a856505820a4a06fc027004200b400d802b0f9e0bd417b82a70f02126416b40d980c22bd403c8afd00e20ad45818b0101620054589815500262c1c016801b0042009c1f08b090aca032617a82a70eb901c60098b070f8e2c04389807081631c4c00a8b1300f22bf403081550ba22bd40d38013160e02bc07980cb04f209cc5818aff056a0b0c083807102ca0f9c2428b0f159e136200ac25f002902b615a8aa8802b004c58383e900f22bf4294806115ea069c041805d015e352431c8cd70d9202b40588b0107121c945608015000e0d6c0958ccc8163018457a807915fa004c58383e9034e02bc041805d1a92335c294820f0e5e2bea056c013160e0fa40308af5034e02bc041807915fa14a437a4079961601e4580825f00c22bd40d3808300262c1c02e80af07b635243488c1f162101e612f806115ea069c0418013160e02bc585820301be082c57d8b13092e2b02038c013160e018457a8083034e03cc05786111a51004e0308af500ba02bc50580ad00f2004c57e853516262c440388af70106069c12f8d490d2208244168b0080e3042408580d8802701c40308af5056a004c58181a103b5004e0308af500e20ad4581801305f62c02009c06115ea01c415a8b0301622b0403c80ad0a3e02bc079802d0e2604cc1fb82fd15f2050c00980c9025e110c0ca837102c63692099c71300f2067c58940b180e2018457a813b00c22bd40078af9034201e4056805d015e2c2c06e80b115fa14d4103820b16262bec58081e30266086c57f808301c30fb457b40b1815a01e40308af5001e2be40d08b0b01ba147c505821504262c0457d8b110e72201c0418b1315ee14c42958cba80f302c4560807100c22bd4070807902772c0c15a8135841a2bf203cc0b115820f5c010802700f2033413c8b1a80f301ec03c80f996160f7458740e181622b040078af900c2038457a40b180c219cc07c80b106fa35c207cc06b016e0f5c038806115ea03cc010861b19f233c409784431616064c09d8afd056a03e458182fb01e103e6056851f00e2018457a8021056a1d0c581827115fd02b6585802d015a0dac0308af50042009c07c8ac10ce604d40d081ad034e2be45818af70aba2c041f68aff158203741b88b111ae2188c3488aea826b00b40568ded00c203e4560867301ba0dac1b8844315ea03cc5a3812e81f300b40568ded161a0dac1b8844300c22bd405780f3004e003c1cb8b4915f22c4458281a109ce03e40978b130c8a0ca43278b0108a6) (ReplayFast.packedGroup 6 0x8457a801501de2be40d08b0b019e003c560805b0d3e186c011400b80422bd400a80cf001e2b0458181ad00162c040778af90286004c058800b802a033c0078ac100b6008457a8b03035a002c3618d2f1a0a1a7c30d80c3001a2c140228afd056a150437a81cd02062c2c28f806d002202bc2de8b0708861c2a022c02115ea2c0c0d6800f1582016c00a80cf00161a7c30d800d160a0114019803900972bec0e88015018202fc05e800f15820014100851f00620eb418a8b09160e1bc4588404580422bd458181ad001e2b0402d8015019e002c34f861b000a33345388af9008a19a2006c00f158200ec025400b9606008457a8015017e001404280870006003457f8b0900162bec0e98acd160a012c30d8cf10206081457e404b802a033c0078ac1000a01e4037866900e1002e00a8b0300162be4334800f1582000c0678b110b560e4c3bd400b801e2b040418af7010e2c24005800300422bd40d68015019e00140a1818f1ade05c430d862102d605b43598cf90c1e0b0458786d9037a13041784045801e2b0400a80cf10d601ca01ec0210259008e586839112c900560078ac1004600f45838b0b008a0fd41fb8b0f16260054586839109ba04a200ac015007a2c1c02283f5161e06c4581800f088a2b02022c03d160e00540228af5035a2c0c0d38af7011601a40d7804b161d011602280050271011602f8b03002a00f45838069008a2bd40d381af15ee2c3c045804b81a6046a022cb0b009600f45838023001e2b0422c8b0d161e0e4426e80450daa0bba02fc015007a2c1c0d681b100bd0056585804b007a2c1c0348023002a2bf412a800f15821c4c0568aff011a02cc582803b070e01e45648623010e1a4458483ef019a09cc3378b12816702b457f808d1616012c01e8b0700d2008c00a8afd04aa003c560871300b60c5405986c3010e2c241f78271019a2c0c1398b13016a147c371816306e2063205ac01515fa236c20a40b3815a2bfc0468b0b007a2c1c0348023016602d41b58271019a065458182730dc502d60078ac100b6008c389801515fa095401e8b0707de2c241fa8b0f0d9a1a2458583f71b262c4a056cb0b009600f45838023002a2bf412a800f15821c4c02d80850e9e1b0c28f8d2b00f22c1418a80b30e3602b2059c00f1582008c1b8804480f300ec1c3848880cf068457c404b96160fac5878023002a2bf412a8713001e2b040258027160600f4583806907be0f645898b09011e034a025c03d160e001409c845901f100f65858023002a2bf412a800f15821c4c1bd83db119a0caa00ac02304f6003c560803d04ee2c4c58580150c962c1a00ac04b007a008c585826f15fe0944389800f15822c441c9807903fe2bec1a28014809700f413b8b1300462c2c2d283df04de2bfc04282751606094406280670e26003c560800506e201e457d81d110322c1c588804b161e018428f836102722bd40d686ea8097003c560805b000a06c4342869f00661b4c0254079807208b438b8072802b0744011800f158200f41378277019603140338005002a0c4c582805900620c642b7403d9616019c011827b162205d4066803d001e2b0458880230e26001405a8b070a6a0fd41f7836716262c3c58481fd027202cc03c40b5804607dc2cb8b12816706bc57a402380462c02057c37b0911008e0118b1080e329c457c402381be008c0ba85250a4e2c4c583826d0491019601c8ad28047008c17d800f1582019c57e806504be2c0c1308026804702bc589800f1582008c57e80b51b522bfc12f874319e2186c064800f0b1e2b02011c0b3015e2c4c0ba8da300462c1c06c858680470f5c00283f506c62c2c58780710066008c0634071801e2b0458583930b3e037403840b38166037e1048afc81b3003c560831f161502ce0578b13001e2b0413180b51b522bfc12f874319e2186c06c8b0707d202ca06cc00f15822cfc0078ac1019335c40108672816b098c0078ac107ae097c0598b0707ea0fbc5858b0f1612167c1c986e7039206ac0d881cf15ee2c0c57f82cf0472072c57d40b387020caa057c175001e2b041368b0b019a03741c983d707ee0fcc1fc8b0716122c3c6c680871a261b24312834b00722bec1018afd001e2b0400285ff1ae22c0c53882fe80bf271c57a404b80620c5418d8b0516120e14309400f84be012c580820b15fa03b45888175001e2be40318005016623541eb805f016a098c130825b16162c4c5818aff065202bc1fc8801160e2c2458783790622138c1ab86c50c3e29bc264848701c1017e588817500962c0405988d507ae082c57e800f15f2017c589832907f22c2c5838b0f06f2149c0d28adc80bf2c440ba804b160202cc46a83d704162bf402f821115f6003c57c85250e5e34bc06486c3034a2c3c1fa830a81932c4457e85250b0a021c20a8b0907de14f2059c04b1602082c57e8b11001e2be4128826d04d6099c5898b0315fe14940d1826480972c2c0258134815b086c589404b962216ac0078af9000a09540258af5015a02cc58380c90d26193c586838f09c2062c58740c98e260a0a059c25507b60de429388670daa344c69782b2809709543898b11001e2be40d0804b160e0f6c1bc8b2c809702b458680b3001e2be40d0825500be2c442d5871302ea018c1c7897d161e088403d839701920f7c1ec8b131612))) (q (ReplayFast.packedGroup 6 0x11042ea80c684cf0fe42754245866e120c3e84113822620f44b940a7848a029c1cf426584ca25d4238883284cb11ec234883e84c72114239883084bf12942fe425b8c06094e30589d0849315344ee41ad835a26d2121c89f1186024c4b142118ae201da0b1c107067e058a0dac60313cd05463058892827708446a3411388e211a441840ed8c12357206fc6090399031e2fb836c80ef164428b40718c06090c1248253123e037c49e891f10e601c406380771271031e238882a80e321cc48f807100ef05cc12d810f0276195c34c817911ad01c6089891f05d60ba4439893900e224ec290882b021e03b4095864715ce0542038c873123e20ac09582a30bc6056420b844f098a01dc35186e50e520afc22885ef0a4e2b740da807111ad01de15186ab0dda031c165849109ea08641d08076822721cc48f811302e6096c08782c90d6205ee32c813b95ce05ea089c91f10e624e4151882b08461a8c076c6970306235a06fc93d126e251406f847b1055037e43989371056044c46b8ad50276005434e893b064e19dc49880df082224e206fc25b01be06cc26680ec84b705540ac81271275094e49f82518c0624f2126c2e5014212dc0cc400d83860032124c67b1281090e3018902847f180c4a242278b2e16640664221812605643dc421f853a16ca0ffc5df096a07fa108c159101905be0b78b2081e70a5c108406380c603ca01ec06300790236031808c838f018c0e340f980c603e2058c063016102b603180ac80bf018c02f421b80c62b32108c0631b79082e03188ac840f018c1d6420380c60d420e0c0630381034e03180d28403018c14640cd80c60332018c063006107fe16f85c483f710c44c141f983c204643708cc08277045409d4105820a34d2028c0ab048a014406441f7814a062408f8a95024107d6049823680c7173c0fa860300c61ef20fac0630f7501a6253851a80c701a4031839c82130ccc08440f38bbe03fc21c80f283c7180c3d941db9112220c263889683b317cc27541d18126000a0e7c6031299073630589c8807b32141b44027807a009a0e4c6030c1225b20e3c42b085200c20dfc583192d06f61ef85a50815059627e816501b906ee3b386a5087506c609b856a835f11a453f408d811a1dfa000c25501b6000439b41ad8f7e27320d5c5df1869069e03180491675068e02e8809023220820d0c8ab0c0a229a0cfc9e913d6150c4f14195933211d44eb4193918a231c2a188c0831f021412986c281470f4405183ca831b2c74275409f8842027a0c5c6ef1a8d05b601f8d0919f505ae1f983b282cf15f43a3887f0222238a06fc99d1962037a0b2c5990589058e20d861882bb06cc25c413b8e42330209ac1351696044c08888e0826b20dc4058119104502ee05d8172808b011442d413393a611d44ca409f813e047a05dc127099a02ea098c609134104be0b584a2825b0a244e2410384c2040a094c3df1595046e1c98874821b0344579410b806a2caa052c189014904262b98286820f106c59a40f98ad215b41fb877c81e7015466240f18546108a077c5df0c4d03b625784ee81c3046421b40df823205ea06ec56d0ad209cc2cd40b381661d3458c40d988c603ec4cf40cf85420ab2064c5730881031e151871e818b078437f86970b821432060c77712660c8c4a940bf817e2c8413c80c11a72059c17a40c189e602fe25584b11a7102de1508748816b15140e340b381221d345d28233175902c6015802f067a0ce41a040af81ce02a2056c10108490296073804f014901c608881510d7605e2037c60b12b501b62b6824d07e61c3a033c28913ad002e005854b00ce154c2a689d880cf152c4ef85070a962612030c57704460b74126405f8b2a0b1a00fc02d003e047a02ec05d02260454432405d90f6044446f403d88de00f423d847d12e1012e423897e808b229c08888fa807b11bc4d1846f08ea25e2013c027109620dc2328842804f009c380882e804f11cc23640238fda1e32010c41b0fa1005608c8721086d004e1978b2880230ebc1b7400f87ba06c434f400d85c60c22005c67d0abe1d844a640058b360fcc2b64003802a0a5c007800d000600540778b0104a62bfc12c8b1304aa2bf405c800f15820014583800b0c36291c02e8b0c801700540778b01000a2c1c001825515fa22f42b340058006094c57f8259162609542698afc8007008400a80cf001e2b04001800b0cd2001457e80270789002e007800b001b03c400a400b800602dc0108af5002a033c0078ac101de2c2c57c800502862ac457e40058f8e2c1c0078ac107ba0f7c5878b130a6a0182001c03d00422bd40098067002a004c0108af5034e2bdc005800315fa00440068b01019e003c560800500462bfc5f28566804706fc35a40138016000c57e8011001a2c0400a80cf001e2b0402d8ccd006600ec01c804b1609004600a800514160214043808315fe2c2457b81d9059e1ad431d816f0aee125417c8796800700840078ac10ce6002c0108af5002a033c0088b010006188431182fd0c1e1a4457c828303420572001c015019e003c560806f0046000c0094023802a008457a81a115f219a4067800f158221ac6b8401380222c040108af5002a033c061800f1582016c34f86c3199a0aec30d8d2f000e110c6b88dcb06e20d3c28f81bb160d004617d800a801b) (q (ReplayFast.packedGroup 6 0x153c03686030f5a182c4ea407180da02642ba85530a0e12bc05385df080201c41978176814f02642a2854f00da180c05380b70bda1eb447e88c9138607e44cb40b78a9e01b405a851d056e23f204cc099016e01b417081aa8133038404c40b781b21e3406c80c502a201b425985df0c0615d4200806d058e15d425981e10c1224a405b831d02ef2ca40d18c9682a31dbc06cc15101b2031403687c1002e15ec259878b079e071405183f104020c3a0a8c0c50dd2177c03684b30b8a1f0400b857b060a0f3a062c0e102a20b1c06286090e5217840fd85ee82a31dbc070c7ad00d90366301875103c2054205ac0b50af60ebc2c98595040502d60bb84af0af606f42d980a307520802036c50700d9023e260888080db023c03681c8811f0844047806d00de077c06c829f016a180c4b440d98c062412047c32900db01b42a2808f0f1a084412d408f811e0924036854f00de077c27d860312361ea434e86770bda038406c878e849301b42a2854f0c060922128c05502c71cd408f406d8c0601bc09c806d0f1a077c0a8c60b04e20a7c05a821113a101b603684fb02c501b603781df063601b4483829f016a08444c941398c1213ec1ca408f8c06023c2a78545014f229410888a8811f01bc0ef87b50c06023c0538281053e02d4305815104222242053c06f03be21bc14f82a900de12b40ef869b0cce144418e861907fa108402a811e811f01bc0ef886f053e02d43d486090d36199c288832710f2084443d4077864e10d2037c08f0ee2078c03b85ed011e1e34148808f0c0601bc04780770c0604e4305879d117e024c0f08251014e2cda09cc8eb08fa209203bc08f02721514301878d011e15c403b8252849323f410888f8827304e404782910f1904e6301808f0272182c3ce88bf109a078408880c5055e1ca434d85ef0cce16e209cc79b011f13ec3b8808f04920b8c06cc0d90592154c33d80a70272153c2f6860310ba25b44d888a9123623240958093163d036606c82788493092427d877105de0c7c30482b285df13ec04782490a9e0adc2a783948493092427d82e38ee203b213cc603033d092627d8771011e154c33d876f049214042f483610a7e08343ff42498a9e257415382e305460bc4193847b04f1036625680d8811f13ec04781638c120b241ca860302c621744b688a911921a7408880930cb22b9c0c0416390ba23f445481831235023e27d877103f6058c04741f785de154c124402d883a00b2065c5730195059602781f68197032c0b2408f8c06023c4c643298c062362191c60302cd0c4623b8310863f1824477431b8f1e01b619385110e0e19fc3d4806d055d058e30485e102c50b262ef857705910c66057862c860b0c14187408f913e0c44479408b8116023c25043138c120172135c20704d50ae625a8cb484a3182c128847f109905be0e184b1057205ba188c11906a610cc2f7430f8b6613cc16ec1c500bd026630485e10ede1e3c04c847b06b9026630185ef1152246c39481190f2901b608c886e80c30b74111806c80a70264029806083f7180c592847b0c12265a0b1c6090c061e3c0fd847b10b9036606c816283f718244cb81fb0391075634181d50452032c38642039936080c1e7430d895218fa185c3a101390bfe256832c85f322e4049895684770ebc11d426f84de085a05ec0bd00f904b6096896a85ef22dc4aa809310f902b64c584751395029605284f2806300c405680fb08c10bd61fc84ee85e7243c2a4890c835715d40d541af835e251a14dc3f909b109be026829b00f90306060826e85df252c4a88545128906d60da82ef13150bc64c7899485df0c841928960836b0c8c1928954833f06d40cf42eb8aea325a174c54310b50b8e2a782b0825f04ac4d7402d805a129c1d8812e836b06d42a4854f13b90b7e6ab89bc81ff17ac07f42d98c1620ea144c607139d06560ca885e826704cc42d412d864e2652033c28900ce04b425d89b284df09bc4c442d19182154446342cf858e232a165c02d068108fe11f89428487180c1214235846a2462164c4ad19510016002856a84e709cc11442c78c12180c46441cb8c0a25ba058c1cb0162201211ac6051239031e19980c6843f077c11a41a39a7613ca0aec5bf086904ee3f1815d027501760d1805d1069058e2f4841b02c506f62bd821e8177038c0de4029894a02ea00ec0290039055e1b8815681ab078c38240b184aa0352036c06d0ad5007600e80b082af0e4c0ab40998aee0262132c2651661082e0ba820a858b0fc43d1405780ae0d0a160c4f3004d0afe17680f08573070c25882b901fa2c8209cc13915ae108421e42bb934e15144d542b185622142153c2a70a9222620d7c1af12ee11ec42042b78c06246c4cb89b1091a2172159c90f1312214424689a6854f22842a2889a82a318240a842a3921e151448a41b5836a15144f04279853e09e214ec50915bd0a4e19a805507f906b63c881ac8097012c2a28262851b263423d885484c71e0c13140d98bd20d8420d80d90a290a1e2df850e8503182c43640e1864e038213ec4cd0f9909162bf824484f30464268416382e6058c1b280d884eb048400142718c06182c485426f8642257a136c47f08ee20c20f4c93f0f19031e30c80c7083e10840f4426b838e1272134c849130211f441a41e983da07a401840c7887e) (ReplayFast.packedGroup 6 0x2a5c52b828f02d2082410a810114f2281c04182b50292290c01080fb04ba027a0bec5dd053205ee03680ec82d3083c532405382d208fc036805282d3060c029c95109f6014a0adc15d02f6223a047c4770e6502060e281db011e221a007c081001d04be0408456824b02042ff40ff8c0a030a078c479103d03263d689588187271403689bd0fda3712056c0ad046208cc53e40ad94b608bc52e40a38bea0c2204fc8630241021e43b865c810b04bc072404b8146018c025815b0159020e42f84fb15e1015609080c3024212b42ef8055013e1f34279851301e1020604287ed010201b40418080810b020430186090fe9020e30187ea81031e640f7876d01fe1e140418081010a05f404382db0f6e1e1c35786b1069219ac32c8779097a1f9c3e581dd043e0322043c0ff0f0a04940f7876d03c6020c04380810bfa097c25687d708321f2a092c081010a177c2ee87990f961f9c0fc86870ef103fe0f7876d03c6020404282e1059215dc3e581f90d6207ec3db822303e6097c07f8a130f3205a40928119144907ce3b68083010e02043eb83fb0de6196c0f941fb8f0e1e620fcc1ef0eda020c040865903e712f43cc41ef927e078e3fc86070fc1077618e8087010202143bc87e707820cdc3e141d5945e289c2d28a36839f01b40f1410584ba04120b5c56b02d615b20e6c397159d071622181db09820712082c2db020a0b5a078c30309d1004e00980f0838b12ec44641bb895a05cc3e6843d04ce2ba206fc0df0146036c08881e90389037e05180db02220a9c06f860900da070c0e6412b8256153c0dd82a28257073c179812b1349073e2a2854905e606ee09582ba81bf028c06d8115037601b431680de838b2d0444e41bb85e2261c5a640a38146215c42781ad8a9e00520c7c09f07f902f601a80bc81af035c330408b811609aa056c7830159060e3f6867a80a71814029417b86221cca0aec6e911d103c61ff80f082b7150c00a415185f222120a0c817115e045445b413b895a07ea080c101116104ce17081ee824f0ed4037410d84e60752080c281122103fe2fa85cd05ad03f609a827481e3185c10040ef85221d7a06ec71d033100960f58024809f013c07e8185023d036e0a0815081a3036c10e80390e2902f608680d102b502d607d8ae48147028c5a9885281471514174409f8242047c080836c80c709a4099402d80b606941ee818f1a5635ca010ca350bf900560d68291013e00544ed899b122e23dc14f81cf005a248c03189670042028c4df827d0169028e0e788c5114623dc48b806312ce024c016892302b20372031c02d124600544ed899b122e23dc14f81cf1146018c05e89bf02b2028c451811110b102f6016892311ee073c48b851d016b26b4078885881470ab40bd869c80c706b447b801513b6266c0e788a3122e0a7c0e282ad0d2a1aa40168923016a27a44df81591a7900b6016896713d218143d689e4805b0b6c00a89db1336245c47b829f039e00842ef84ad03b900861da8991038a1d8c15685c30d3a143c33b815c802b23dc0e788a3118a177401080bd09fa005416d840104b612b44b38051038a024c0314015805a26fc0e788a3122e23dc462892302b2005405140dd8f72216200ac1cf004226b400a88f6817b15e40d64021805a26fc2ee88f7039e228c42c8111017a12bc2bf8021080226444918413027502f60e788a3122e23dc42c8111005a26fc462896701261ee40ac892305b627a430289e50af203bc0908051000500b647b81cf1146231448b802d024e14740aa80a392ce1f4c42c402d8bba12942b9840109fa073c01680a3075e004405e80dc805b23140e788f70bba15cc27e88a312ce0144049802d038a018e00180ff037500b60e785dd094a15cc20084fd0fde00b429085fb0bd6018c3b840f19146060c34a86a101e20bb44f441dd8b8a06b20e7c93f013d06fe2ee81f8802b228c0df831d06620cdc4c88203002906fe45180c91922077c4df8d3f02b2105c34a81dd196e08641858490835b279430289e8832b16ec0368134826f07cc113400584ee04dc002415182a223c205fc5f9017d039648c806d121d01860df88ae80a7073c4a740258b0213f40128223019201840088052817b03943b84019803202f2062c0c50329067630188d305da233a058c51f016106660ce819901fa2b92033c06700da09c40d689a881cb074c114823901c9032e0e981f0813b027406586ac819f04640ac80cf0ee60fea140c1e1119d09e60f0863c84b7177412d4271835a0b7a00dc01b0595096e2bf8c8a84a70c4c09a41a196460682124c02b003607c2103c3230269023e25f808e840725242338990840312bc3e680a309b107ee26780cc8397072c4b541f98ae6061a0e4c20707a107164c88119114506fe45b811910c105de2b88176837b05646a241ab9256181449341a38f5a1e32061c1c50c59028e2ba80c30756028a0bbc2990b660b74316415191f6150c47b409f851227a2009c32f0d4e004c04f81be814f028417284b70b12029c0cc40e18a02089c3c940d983e2074c28240c585b21f9205bc1c3079d029e07e872c813303ec431406d89f601b43c640719aca09740cb406d927e017603680990a9e154c03882910f1a0b841158575076a136c25782c90bfa048402e8a2f051e289c0718285158a1032038c0710132)))) (q (q (ReplayFast.packedGroup 6 0x70c0ca4007807e16b4000c0010eb20264020811700ae00fc00285dd0bea177c007825506120a0c07282e70d1a0a7c6958d2f032201cc0038037007620143d085e50d2a1a8415e8d751492287c52786dd0242021c05386fc801f026408b8a731496014c04c85c90bea0c24240800f00e6188c31286910c9e0a0c33784e1017229ec53b840b01a6090426d87f1101d003e2ee85df006600dc01d80350072288c5368a1114b2048c090804f010e093414a40018132010408b8057007e00142ee82fd01ca0004115800f14d6095c141868d1a56042c03980370129003e2ee825505061a346958d2f0322042c0398007006e025c5108a2904920ad469a8a1c8003026408b805b0be617d42f882850d1a1a246958d2f021601cc0038037012a09540008097145e28a415a800f0042287451987fd029d025e2ef81211aca06245068103142d02562ef8a11012e288a02cc035012a042a020c04100ae0e7c0294041940600fc02085ab140d010601f804100b202844f680ad000a27dc12a8a0301c6015c2ee85df04fe1a4c32780b103ce02ec1da83b9052a086c50040bb8bea02642f880a100ae280c01f80e3008227b402c80ad000a27dc12a827f0d26193c058824b158e04a41ec8a090aca2802058c5dd0bbe2b4446383b50c161032056c5dd045608bc06589f88143281c0508a03078e28041ec8041007e00144fb825501c6015c2ee85df0b562b1c13f83b50d1a1bf4689831513fe149c58a40a1878e010402c85dd0be208ac06c4079811a091a02bc0050132085c1b885dd0bbe015c03c89fd14061ec418a89ff06ee281203cc057027e280a02bc05700f20e2c55740978312048203cc05706e204042ee85df06760014539803f0be617c418a85af0f6213e450c80b114c1015e0ab8041800a060a01fc099151627ec01f8099151627ec08b804100ae020c546893f0189015e02b80618bbe048202bc099151627ec0028a69022e01042ef8a2700ae094c04c8a1500c218743148d2b0be617742fa85df02e2066c3ad8161017a035c1158a87076a2a2418b860d058a1bf454780ad07ba049431d8a8480af026454589fb000a29a408b8099144e01042ef80830626020c04c8a27006e018430e8cdb0c3634ac02d817100ae28ec07a811d00ca0264546406588d201d202bc099144e015c320844300ea2a3202bc1710132289c6ec8a45166603dc07382fd150a09840d4800f02be04bc5478a7d011a2a4a020c0610c3a18a404c8041144e05345464041813217742ef86dd024205c40328a15006a010404b8a87076a015a032c5df02420264414818901f629340a18a3a80c302642ee85df00f22a1c0308191021601cc52e8a15006e289c04386dd0242028402b4061813200fe1c88a8c8013001404c8a0314e62a2c530811700ca2392002c0050012281c04c80d1007e002428f85f50be22acc05d8abf0a6a2a9c0a5811b040a018205dc5c90b8e161405d853881a300fc004814701a214d45598abf017702ec1028a648177169412c85dd0bbe02ec1b88387153e0cec2d783b502da286a05dc0390b4a1d6412c85dd0e6e19c40f0862513be193c30580ba81a3051c0fe803f0012147c2ee8aa70e56052c08d88b514ca00e4338861b0d822c54556856501a22a0a0a3c009140d046e0a5839b00a501861278a65078e00e43388aad1b6a363201fc00901322a42004c205007e026400489fb15160e4c28f8a5d0236188c31881da807f026400485a71515002628f81b1001216842d58ab50a6a2a8c1c080530736026408b85dd0bea17c410281c5007206441a5861d155618a418b83c71432093c01f8dd7076a05c432f8060801306c428f814706e2072412c820503b6026408b851f0e121954360862500e6064400481c514ce1b3c29a8a5e8393147c0d8814706e2026408b81c903b71564036855683931adc6c341c5840a29820a3c5dd0bbe014c0a3838107262a8c54d87270a6a0cec2d78059156a0ed450c81c514c106c62ee85df140616ac0d88053028e0de44fe89ff067616bc3938535076a27b402c8a0913ea071612c816c8363280c2d58a050bbe1ffc0d740058b9217c400281b0835b150c0d6406180de17742e385df01a208cc03081930e6228920cbc099015a2854507822d1425060e04c821682fb179c38841698a4e00520a7ca2d0a4e288a080c1011545051e1c68385140504fe1c18a0482030dfc557401d80a617cc2ee85df0be22acc5038373153e0cec00d801d009a072204fc609010502662ee85df060e085408080990242065450f89ef029e28c204cc307042a040404f813f13e6026432081468133085409f830713e6040404f8b330132051e4f88145140904fe1838101013e05a409f80991472051c529413f8be617d450f8197027e190451c4169860e040404f85f30bea050c0a48169032e190450e4169860e04040a78143013e290404cc5f30bea177c32080988203020c2ee806d164d019e2ee8066813f082404f85c90b8e04042e685f5085a03ca080c3670a7d03162ef82690c0a031204fc29904f617742ef85f102fa005404f80db051e037c0c98169055e1a6c3338349046e0244080854304f20c740968c970f19040614c809f02fa04020b4c2990bba027c06d817d051e064c0f081018bba277c302819e813f05f42f985dd0bea177c2f882fb060e) (q (ReplayFast.packedGroup 6 0x3e2ef8009013217c42d980050bba006c031804b001d006e2e385df000e000400680b50b96006c230800b073217cc09080090be2172427984cd03120f5457185688037002c00280070bbe00341cc86dd004e010c0ec400d8002001c00480990bbe17c42d98005001a110c0d781d50fb6009c0ec807b001617741cc83f5019a006406f8abf001f2a442d28ab2801b0004003800b06e2001400480990be617d42f88075146e28ac0ea8213041a2884511829d0041002e000800700120e5c39580050be6171c2fa85df0be2172c005844308c601d405a8a37145a0084105800c801700040038009072e1cac00285df04ca08340be4007801200042e485c70016006c003400b801202642f885b300a600142ee872b00162a9c1bb8ab2800b002404c85f10b62001400480010bba17242e385df157202d4518820d0a76037a002c009000217742e485c7001e001455c800b0037083429d400f801202642f885b1148202645468009157617742e385cb157216840078aa508c61cac291801502560ac2007c001157217741cb8a9d0426298c007850901d9006600485c90b8e26da006c5230029001e0038053001202642f885b30be617742ef800b068a2afc5488ab3153e0f2c2d280c080130004109800d0032002400080990bba17d42ef85f10036007403a844300560e5c5328a9f085e23844c581e1004e22dc03d807903b100ae006801d00ea006c00c8009000202642ee85f50bbe17c4041846b11c2262c03d8a65005e078403c8140803b2ae400dc00d003602642ee85c90b8e17c42db801d0a7e037a00ec20d0001006e0068019001200041cb800f003a02642f885b70bbe10bc00d899514ba16ac530401d813217c42db8009150e2a6c2d584f6803717742ef842f0a12262a007c0990be216dc2ee8a8d0036298a006c0190012000404c85dd0be200341068a8d14c62ae400783970b6e006e5578a9d0b5614244ef400f94ea2ae42e485c7154a14fc0b4400d8032000404c85f50bbe17c4007824f003601ec00680271026065c04681d8801b006400085f30bea177c03d8ae50056048445986dd009217c404c824f0b8e00c4069808d032e00343a5401b8be202642fa800f049e006400480010be617742e485df0042006c409820d0b6e1fc40c9400f8012020c04c85dd0be200740168033001e288451385090b6e277c2d58a2e801f00040238089003217cc2e385df0dba04840b28ae50056003c01884ed004d00ce00080190be617d42ef85f10042059405a8a57028a290a00ec001003217cc2e385f50bbe17c400e802102ca2b9405a81cd058100b600080190bbe28ac0b280b5149e051451e401d8002083400c8009013217cc2ee85c90b8e177c2f883970b6e14fc025801509e605940a7401b8132288451382330005006600c80530012000404c85f30bba17d42ef85f104261c7406e824f026a018407e8a21144e08cc106801b004209bc168401980a60024000806b013217cc2ee85c90bea177c2f880eb0426329403e80190e3a0134127801b0282065c2b280f907a6017c09b81b50016007454c401b8be202642fa824f0be617740108a21144e28ac001850904662302004c0090366006c30185df000201ac2ee806d005a263442a88f3122604540a986470d2e2252016c5f30bba177c03684eb04c5006e30185df0bba006c036828c803702642fa85f10002002410980eb011a091c2ee8a8d14c62a04116806d118500262ef80090036180c00781668037006c0298001013217cc2fa85df0be21c7410980dd024e01845138003144208340108a230aaa09540b6401b8be617d42f8801b00c228c40168021000205d4105807b01c236fa016c01b00c228c42ee85df0b9600b4105806d027a044a016c01b00c217cc2fa85f10041006e004800f8002026405f80a280130024007801b0bbe00042f985c70bea172c0cc802d030a02d424f8461004e019c55b401b801e177c00085f30bea03741b8800f021e05c400485df0132177400d881b151a294c55b8aaf01c606941ee86b90e66057408a81b90cca193c203832711b900be55e8ab9154e111c03a400f80c2003c00485df003600bc40d8aaf0d721ccc0ae81190df500be030802d946217742ef806d04c5006e2ef801b09be1ccc0168065145500b62ef873308d2000404c85c70be2172c1cb85b708be04c200dc0990bba17c45468aaf0d7216dc55c85ab00da2722007c0090bbe00042f985dd0b8e172c029808f156e2abc00786b9153a1ccc0ae804d00360d0439386a5005e117c518808b02320202007c5df011e177455786b9070a1ccc192815a801317cc2764007800217742ef893480030004002c09905a500060008041007e001c00285ad14a2052404f4005800e000404c8041022e015c01f80050012003c2d48ab2801f17cc2ee85f50bbe17c42d585a514ae008453c8abf0242197404388b30e8203ec11e809b14862a0c3688143005a2a5c0698abc8013001c000804100ae00fc2d685f30bea177c5288a2f14c2048401c817100e206dc51f40078082015c01f80050bbe001c5398009145e04840198171031229843818a188013002400385dd01be2aca004c005000e010402b80530b92177c28f87f1001200cc517800f004e2aba019c099022e17742ef8121010e05c40c4822b00b22862007c5dd0bbe) (ReplayFast.packedGroup 5 0x16601581e504f1009e00a8027000d0016251800480af13340024055894a0012019c3a1077d00b6150829f0065001e003802c80a7001c0c9404f800e0bda026c0070105012e00380848093001c0a84047800e03f200ac0070029011600381ca8087001c0d54041800e04b201fc007008900f600389ae8077001c4b54039800e27aa01bc007136500d6003891c8067001c4804031800e23fa017c007123100a600388aa804f151c0294023800e123411a400b883a0012003c00b00460424003402380da0354011800b02f61f0400381ff00de0a6414884ad0b6a0924149811f0375008e013893f004e008c3e6800a8047002c00380270052008c00b80c7095a00bc037829302c614840c7818d03e2075c065829b0add00a60058007002e009c06384ad005e008c0b98029020e02940b7816300dd009e00580070212073a011c00b00da135416480d48017002c26a800b00da0a44076400b8062008c301800b006600c43f681390ae6009c304803500360464252891b0ed6001201ac7ed0c1206fc4544027806200cc3f6847b1649002e30480310fda24a4464877103da077c01981390ae602741d081bf1152046406780050016009c4b680ab07860742019c0310fda1e3a018c1cf127e01b42dd8121006201bc3d58243000500c603687ad01d900be0088006805b278c30284fb13bd00762c184af003900ae0f082ae800300043a940278002097a010c001034d00760008ca8803700042004019800217f2008c0110345004e00081328023004c05b81a28017000427e80e9061a004411d82cd03a6071c1a64007803a006c005801900aa0004005801b00420064256801d005607ac2b9840103da13f407480270a4215cc27e80068057007c17f4027807a01a40e9816a80430914005401980321e3200ec01903d1006e3b8800a80331fb4005c05300da002c00c826d0c0603544898855131a0a7c246811501e226a43b58321000a14744b1401980da014c00c847f164d00660368603003215c40764019800201b448985e310aa073c256800b08022484076800f113e04440c5821103ed003e0008186801701b43d3400782d6043411286ac800b00143e4893f000d00262028052800f03fc0048007138201744dc40078012001c00580051376242414f888b12f6046414888bb03c20ab434d869d0cce19dc064800d864e0a1c03b400b800a1f243ec8176801300143f689c0800f239c002c60301850006003800b000a00242f985c90bea177c006812111660e64000879306be006416081c1004d00060008009013217c42d9800b000a17740078a9315422ad455f85ab0416084c4ef850914cd))) (q (ReplayFast.packedGroup 4 0xb5c00185d30bae0a9403f801f04a200840598143158500560038001005224fc0178015033a00c200ac0150d361a7402282cf0342010c1a4865901261e94161817e805f003c000893f002e001c014875f002a00bc34d869d008a0b3c0d080430cce0d2432c867701261e940f08159030200340fa8057006a06cc3c783190df209443404035859e06840228093009a332405480d3000635941288b171672168c025402f89fe010a016c4130f1d00062ba800080331a8415f8605007900062578001079d005601682aa80230b3c0498044801f004410482fb060e0b5400785f701e60bd429e83f509dd003e01a829906020a3c0178297009a003c00c80a9095a005402380490046013a01ac2fb05aa00442f480f306ce1c62017c4af1b810046008857309fa1d52013c02f0c0a00d200ac2990ebd004600a828b052e0a3c14c827b000e00443af828f053200a401f40118082001c00a802902ea014c06d819f004e06b40f0802b00b2004409d869b0d2a0c7401d8619007a0d2465b840f001608dc26383bb0915010600380150052016c02980db035a0784015805900821a6c18e8349046e0244175405b80521d7c003803f859e0784315802a805300a449f82068053016c49f803f0052013202dc10f0c5a06ec18385b48053181401881110051) (q (ReplayFast.packedGroup 3 0xb434e867700ee1e3a002c1bd0d7a331a001c00301de000c000800505220112002c003000a0a4401482c9002601540bc869d0cee1e3c209807709aa001a002c291004d000e27d875f000224fc02281a1000624fc0268001004e001416780930ae6014400d84ad008d001601481790d3619ac34a8017008a0b3c0d08043012608843dc805500ae055400c8039006e008c3c780c700160024019800480071d7c00380010052000c02282cf03c200ac34d869d0cce19dc00682b90f1d000e00a82db000e0004007804d0052011416781a103c200ac049869b0d3a100c33386590cee0864006818102fe04143c781550632) (ReplayFast.packedGroup 2 0x13ec3c6800100061f34002893f0006001c27880af008e13ec008400789f60682002c005127e0a440d04005800a000c3e64005800a0a4400e8044800b03bc1488029000a1a540034005801e03bc1488029000e001402a8012800f05e401340058d520b84148869d0cb200140218025000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22574 : (runProg 6 (evenMask 217) (s22574,get4 s22574 0) p22574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h64 h79 h84 h92 h96 h104 h108 h116 h117 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u90 := (R u96 (R u92 (R u84 Z1431 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s22574 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4741 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z969 u91 91),Z6006,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2036,Z7489,Z2036,Z2036⟩,Z3231⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z5021,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1206 u32 32),(R Z6478 u108 108),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2264,(R (R (R Z7844 u104 104) u108 108) u116 116),Z2264,Z2264⟩,Z3527⟩,⟨⟨(R u65 Z422 65),(R (R Z5429 u91 91) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u92 Z1643 92) 96),Z6890,(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,(R u121 (R u117 Z2544 117) 121),Z3778⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5771,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1828,Z7101,Z1828,Z1828⟩,(R u126 Z2816 126),Z4228⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4796 u76 76) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1049 u53 53),Z6114,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2119 121),(R Z7555 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3355⟩,⟨⟨Z293,Z5048,Z293,Z293⟩,⟨(R u57 Z1242 57),Z6626,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2345 u125 125),Z3572⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5576 u127 127),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1723,Z6917,Z1723,Z1723⟩,Z2617,Z3837⟩,⟨⟨(R u7 Z710 7),Z5799,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1871,Z7190,Z1871,Z1871⟩,Z2885,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4873 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,(R Z6218 u108 108),Z1119,Z1119⟩,⟨(R Z2188 u108 108),Z7654,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3427⟩,⟨⟨(R u71 Z321 71),(R Z5301 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1447,Z6713,Z1447,Z1447⟩,Z2407,Z3642⟩,⟨⟨Z550,Z5695,Z550,Z550⟩,⟨Z1762,Z6973,Z1762,Z1762⟩,(R Z2664 u116 116),(R (R Z3992 u76 76) u91 91)⟩,⟨⟨Z799,(R Z5835 u124 124),Z799,Z799⟩,⟨(R (R Z1949 u46 46) u54 54),Z7282,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2946 57),Z4543⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4935 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R Z6382 u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2238 u108 108),(R Z7782 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3471⟩,⟨⟨(R u7 Z343 7),(R (R Z5380 u90 90) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z6864 u104 104),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R u64 Z2462 64),Z3715⟩,⟨⟨Z621,(R Z5741 u124 124),Z621,Z621⟩,⟨Z1799,Z7038,Z1799,Z1799⟩,(R u117 Z2757 117),Z4088⟩,⟨⟨Z882,(R Z5861 u127 127),Z882,Z882⟩,⟨(R u7 Z1990 7),Z7377,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3019 57),(R Z4667 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4748 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z6026,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z2053,Z7505,Z2053,Z2053⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5029,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 Z1210 96),Z6510,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2313,Z3545⟩,⟨⟨(R u65 Z430 65),(R (R Z5486 u91 91) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6895,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,Z2576,Z3793⟩,⟨⟨Z689,Z5776,Z689,Z689⟩,⟨Z1832,(R Z7114 u108 108),Z1832,Z1832⟩,Z2833,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4847 u76 76) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1070,Z6134,Z1070,Z1070⟩,⟨(R u121 Z2126 121),Z7582,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3373⟩,⟨⟨Z297,(R Z5055 u127 127),Z297,Z297⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6650,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u126 Z2382 126),Z3589⟩,⟨⟨Z493,(R Z5585 u127 127),Z493,Z493⟩,⟨Z1735,Z6926,Z1735,Z1735⟩,Z2632,Z3859⟩,⟨⟨(R u7 Z719 7),(R Z5806 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1899,Z7209,Z1899,Z1899⟩,(R u64 Z2896 64),(R (R Z4364 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4886 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1125,Z6294,Z1125,Z1125⟩,⟨Z2196,(R Z7674 u108 108),Z2196,Z2196⟩,Z3441⟩,⟨⟨(R u71 Z329 71),(R Z5311 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6742,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2423,Z3651⟩,⟨⟨Z557,(R Z5700 u124 124),Z557,Z557⟩,⟨Z1768,(R Z6980 u116 116),Z1768,Z1768⟩,Z2671,(R Z4020 u76 76)⟩,⟨⟨Z811,Z5840,Z811,Z811⟩,⟨Z1969,Z7301,Z1969,Z1969⟩,(R u121 Z2951 121),Z4563⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4951 u90 90) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1161 71),Z6406,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,Z7786,Z2245,Z2245⟩,Z3491⟩,⟨⟨(R u71 Z363 71),(R (R Z5401 u90 90) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1564,(R Z6870 u108 108),Z1564,Z1564⟩,Z2484,Z3729⟩,⟨⟨Z644,(R Z5746 u127 127),Z644,Z644⟩,⟨Z1813,Z7054,Z1813,Z1813⟩,(R (R u117 Z2766 117) u125 125),Z4111⟩,⟨⟨(R u84 Z894 84),(R (R Z5868 u124 124) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1996 7),(R Z7386 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3058 121),(R Z4688 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4774 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1008 84),Z6050,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2086 57),Z7511,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3318⟩,⟨⟨Z247,Z5037,Z247,Z247⟩,⟨(R u84 Z1221 84),(R Z6526 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R Z2320 u46 46) u61 61),Z3550⟩,⟨⟨Z452,(R (R Z5497 u91 91) u124 124),Z452,Z452⟩,⟨(R u1 Z1672 1),(R Z6899 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2586 u54 54) u58 58),Z3818⟩,⟨⟨Z696,(R Z5781 u124 124),Z696,Z696⟩,⟨Z1836,Z7152,Z1836,Z1836⟩,(R u117 Z2852 117),(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4862 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R Z6154 u108 108),Z1082,Z1082⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7619 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3384⟩,⟨⟨(R u7 Z306 7),(R (R Z5220 u91 91) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1352,(R Z6678 u104 104),Z1352,Z1352⟩,(R u126 Z2390 126),Z3595⟩,⟨⟨Z517,(R Z5662 u127 127),Z517,Z517⟩,⟨Z1750,Z6947,Z1750,Z1750⟩,Z2656,Z3868⟩,⟨⟨(R u7 Z725 7),(R Z5815 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u117 Z1914 117),(R Z7234 u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R Z2926 u116 116) u128 128),Z4396⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4891 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,(R Z6330 u104 104),Z1129,Z1129⟩,⟨Z2213,Z7706,Z2213,Z2213⟩,Z3447⟩,⟨⟨(R u7 Z335 7),(R Z5330 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1495 u125 125),Z6794,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2449 u79 79),Z3683⟩,⟨⟨(R Z569 u28 28),(R (R Z5707 u124 124) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1776,Z7003,Z1776,Z1776⟩,Z2678,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z5846 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1974 u104 104),Z7320,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 Z2956 121),(R Z4616 u124 124)⟩⟩,⟨⟨⟨Z163,Z4969,Z163,Z163⟩,⟨(R u71 Z1169 71),Z6426,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2252,(R (R Z7823 u104 104) u108 108),Z2252,Z2252⟩,Z3503⟩,⟨⟨(R Z386 u104 104),(R (R Z5406 u90 90) u124 124),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1577 u32 32),(R (R Z6876 u104 104) u116 116),(R Z1577 u32 32),(R Z1577 u32 32)⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3739⟩,⟨⟨Z652,Z5754,Z652,Z652⟩,⟨Z1818,(R Z7064 u108 108),Z1818,Z1818⟩,(R u126 (R u117 Z2800 117) 126),(R Z4120 u127 127)⟩,⟨⟨(R Z915 u90 90),Z5962,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2018 71),(R Z7430 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3204 126),(R Z4707 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4789 u76 76) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z6082 u104 104),Z1023,Z1023⟩,⟨(R u57 Z2100 57),Z7540,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3339⟩,⟨⟨Z270,Z5042,Z270,Z270⟩,⟨(R u96 (R u84 Z1226 84) 96),Z6602,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,Z2334,Z3566⟩,⟨⟨Z459,(R (R Z5506 u91 91) u124 124),Z459,Z459⟩,⟨(R u65 Z1695 65),Z6905,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2610 u116 116),Z3825⟩,⟨⟨Z702,(R (R Z5788 u124 124) u127 127),Z702,Z702⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z7162,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R u117 Z2864 117),(R (R Z4307 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4867 u76 76) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,Z6174,Z1103,Z1103⟩,⟨Z2171,Z7636,Z2171,Z2171⟩,Z3390⟩,⟨⟨(R u7 Z316 7),(R Z5283 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1361,(R (R Z6694 u108 108) u116 116),Z1361,Z1361⟩,Z2401,Z3620⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5679 u127 127),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1757,Z6958,Z1757,Z1757⟩,(R Z2660 u116 116),(R Z3976 u76 76)⟩,⟨⟨Z780,Z5825,Z780,Z780⟩,⟨Z1928,(R Z7278 u104 104),Z1928,Z1928⟩,(R u57 Z2939 57),(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4896 u76 76) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),Z6350,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2233,(R Z7721 u116 116),Z2233,Z2233⟩,Z3456⟩,⟨⟨(R u7 Z339 7),(R (R Z5372 u90 90) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1499 u125 125),Z6823,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2453 u79 79) u127 127),Z3696⟩,⟨⟨Z609,(R Z5730 u124 124),Z609,Z609⟩,⟨Z1790,(R Z7023 u108 108),Z1790,Z1790⟩,(R Z2691 u20 20),(R Z4064 u91 91)⟩,⟨⟨(R u65 Z849 65),Z5854,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1981 7),Z7337,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2963 121),(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5016,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1175 71),(R Z6442 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2257,(R Z7834 u104 104),Z2257,Z2257⟩,Z3519⟩,⟨⟨(R u1 Z398 1),(R (R Z5411 u90 90) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1635 96),Z6886,(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R u57 Z2521 57),Z3757⟩,⟨⟨Z663,(R Z5759 u124 124),Z663,Z663⟩,⟨Z1824,(R Z7078 u108 108),Z1824,Z1824⟩,(R u126 Z2809 126),Z4216⟩,⟨⟨(R Z942 u20 20),Z5982,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2023 71),(R Z7474 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3208 126),(R (R Z4731 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4742 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z997 84),(R Z6010 u104 104),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2038,Z7495,Z2038,Z2038⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5022,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z6486 u116 116),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2267,Z3530⟩,⟨⟨(R u65 Z424 65),(R (R Z5453 u91 91) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u92 Z1644 92) 96),Z6892,(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,(R u121 Z2548 121),Z3780⟩,⟨⟨Z679,(R Z5772 u124 124),Z679,Z679⟩,⟨Z1829,Z7107,Z1829,Z1829⟩,(R u126 Z2818 126),Z4243⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4797 u76 76) u90 90) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1058 117),Z6118,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2121 121),Z7556,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3357⟩,⟨⟨Z294,(R Z5049 u124 124),Z294,Z294⟩,⟨(R u57 Z1248 57),(R Z6634 u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2346 u125 125),Z3574⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5579 u124 124),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1724,Z6918,Z1724,Z1724⟩,Z2619,Z3839⟩,⟨⟨(R u7 Z713 7),(R Z5800 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1894 u53 53),Z7196,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u64 Z2887 64),(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4874 u76 76) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1121,(R Z6226 u116 116),Z1121,Z1121⟩,⟨Z2189,Z7661,Z2189,Z2189⟩,Z3428⟩,⟨⟨(R u71 Z322 71),(R Z5302 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1461,Z6717,Z1461,Z1461⟩,Z2411,Z3645⟩,⟨⟨Z551,(R Z5696 u124 124),Z551,Z551⟩,⟨Z1763,Z6975,Z1763,Z1763⟩,Z2667,(R Z3996 u76 76)⟩,⟨⟨(R u96 Z800 96),(R Z5836 u127 127),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1955,Z7293,Z1955,Z1955⟩,(R u57 Z2947 57),(R Z4547 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4946 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),(R Z6386 u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2239 u108 108),(R Z7783 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3472⟩,⟨⟨(R u7 Z344 7),(R (R Z5381 u90 90) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z6865 u108 108),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,Z2463,Z3716⟩,⟨⟨Z623,(R Z5742 u127 127),Z623,Z623⟩,⟨Z1803,Z7041,Z1803,Z1803⟩,(R u117 Z2758 117),Z4092⟩,⟨⟨(R Z887 u20 20),(R (R Z5862 u124 124) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1992 7),(R Z7383 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3022 57),(R Z4668 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4749 u76 76) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1002 84),Z6030,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2055,Z7506,Z2055,Z2055⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5034 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z6514 u104 104),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,(R (R Z2316 u46 46) u61 61),Z3546⟩,⟨⟨(R u65 Z431 65),(R (R Z5493 u91 91) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1659,(R Z6896 u104 104),Z1659,Z1659⟩,(R (R Z2581 u54 54) u58 58),Z3795⟩,⟨⟨Z692,(R Z5777 u124 124),Z692,Z692⟩,⟨Z1833,Z7119,Z1833,Z1833⟩,(R Z2846 u53 53),(R (R Z4256 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4848 u76 76) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z6138,Z1076,Z1076⟩,⟨(R u121 Z2128 121),Z7599,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3375⟩,⟨⟨Z298,(R (R Z5056 u124 124) u127 127),Z298,Z298⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6654 u104 104),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u126 Z2384 126),Z3591⟩,⟨⟨Z503,(R (R Z5586 u124 124) u127 127),Z503,Z503⟩,⟨Z1738,Z6934,Z1738,Z1738⟩,Z2651,Z3861⟩,⟨⟨(R u7 Z720 7),Z5808,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u117 Z1900 117),Z7221,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2897,Z4384⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4887 u76 76) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1126,Z6298,Z1126,Z1126⟩,⟨Z2198,(R Z7676 u116 116),Z2198,Z2198⟩,Z3443⟩,⟨⟨(R u71 Z332 71),(R (R Z5312 u124 124) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6758,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2426,Z3670⟩,⟨⟨Z559,(R Z5701 u127 127),Z559,Z559⟩,⟨Z1770,Z6981,Z1770,Z1770⟩,Z2672,(R Z4028 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5841 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1971 u104 104),Z7308,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z2952 121),(R Z4583 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4956 u91 91),Z141,Z141⟩,⟨(R u71 Z1163 71),Z6414,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2246,(R Z7803 u104 104),Z2246,Z2246⟩,Z3498⟩,⟨⟨(R u71 Z365 71),(R (R Z5402 u90 90) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1565,Z6871,Z1565,Z1565⟩,(R (R (R Z2501 u104 104) u108 108) u128 128),Z3733⟩,⟨⟨(R Z646 u79 79),(R Z5750 u124 124),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1814,Z7056,Z1814,Z1814⟩,(R (R u117 Z2767 117) u125 125),Z4112⟩,⟨⟨(R u84 Z903 84),(R (R Z5872 u124 124) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1997 7),Z7405,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3069 u91 91) u124 124) u127 127),(R Z4691 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4775 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z6054,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u57 Z2089 57),Z7513,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3321⟩,⟨⟨Z267,Z5039,Z267,Z267⟩,⟨(R u96 Z1222 96),Z6530,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2323,Z3551⟩,⟨⟨Z453,(R (R Z5498 u91 91) u127 127),Z453,Z453⟩,⟨Z1680,Z6900,Z1680,Z1680⟩,Z2605,Z3822⟩,⟨⟨Z699,(R Z5782 u127 127),Z699,Z699⟩,⟨Z1837,(R Z7158 u104 104),Z1837,Z1837⟩,(R u117 Z2854 117),(R Z4284 u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4863 u76 76),Z35,Z35⟩,⟨Z1088,Z6158,Z1088,Z1088⟩,⟨(R (R Z2159 u46 46) u58 58),Z7620,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3385⟩,⟨⟨(R u7 Z310 7),Z5268,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1355,(R (R Z6682 u104 104) u116 116),Z1355,Z1355⟩,(R u126 Z2391 126),Z3606⟩,⟨⟨Z518,Z5669,Z518,Z518⟩,⟨Z1752,Z6950,Z1752,Z1752⟩,Z2657,Z3875⟩,⟨⟨Z758,(R (R Z5816 u124 124) u127 127),Z758,Z758⟩,⟨Z1919,Z7242,Z1919,Z1919⟩,(R (R Z2928 u104 104) u128 128),Z4411⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4892 u76 76) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R Z6334 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2226,Z7712,Z2226,Z2226⟩,Z3449⟩,⟨⟨(R u7 Z336 7),(R (R Z5338 u90 90) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1496 u125 125),Z6800,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R Z2450 u79 79) u127 127),Z3689⟩,⟨⟨(R Z572 u28 28),Z5714,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1777,Z7010,Z1777,Z1777⟩,Z2680,Z4056⟩,⟨⟨(R u65 Z843 65),(R Z5850 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1975,Z7326,Z1975,Z1975⟩,(R u121 Z2957 121),Z4623⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5001 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1171 71),(R Z6430 u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,(R (R Z7825 u104 104) u116 116),Z2254,Z2254⟩,Z3505⟩,⟨⟨Z387,(R (R Z5407 u90 90) u127 127),Z387,Z387⟩,⟨(R u96 Z1581 96),(R (R Z6879 u108 108) u116 116),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R (R (R Z2506 u104 104) u108 108) u128 128),Z3741⟩,⟨⟨Z653,Z5755,Z653,Z653⟩,⟨Z1819,Z7070,Z1819,Z1819⟩,(R u126 (R u117 Z2803 117) 126),(R Z4192 u90 90)⟩,⟨⟨Z917,Z5970,Z917,Z917⟩,⟨(R u71 Z2019 71),Z7438,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3205 126),(R Z4724 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4790 u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,(R Z6094 u116 116),Z1044,Z1044⟩,⟨(R u121 Z2112 121),Z7546,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3351⟩,⟨⟨Z287,Z5044,Z287,Z287⟩,⟨(R u84 Z1227 84),(R Z6610 u104 104),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2336,Z3568⟩,⟨⟨Z461,(R (R Z5507 u91 91) u127 127),Z461,Z461⟩,⟨(R u65 Z1698 65),Z6906,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2611,Z3830⟩,⟨⟨Z703,Z5790,Z703,Z703⟩,⟨(R (R Z1867 u104 104) u116 116),Z7174,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R Z2876 u127 127),(R (R Z4308 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4869 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,Z6190,Z1107,Z1107⟩,⟨(R Z2183 u108 108),Z7637,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3413⟩,⟨⟨(R u7 Z317 7),(R Z5290 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),(R Z6698 u108 108),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2402,Z3627⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z5686 u127 127),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨Z1759,Z6959,Z1759,Z1759⟩,(R Z2661 u116 116),(R Z3984 u76 76)⟩,⟨⟨(R Z782 u32 32),(R Z5826 u124 124),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1931,(R Z7279 u108 108),Z1931,Z1931⟩,(R u57 Z2940 57),(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4901 u76 76) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),Z6354,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2234,Z7722,Z2234,Z2234⟩,Z3458⟩,⟨⟨(R u7 Z340 7),(R Z5373 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6833,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,Z2454,Z3707⟩,⟨⟨Z611,(R Z5737 u127 127),Z611,Z611⟩,⟨Z1791,(R Z7025 u116 116),Z1791,Z1791⟩,(R u117 Z2748 117),Z4068⟩,⟨⟨(R u65 Z851 65),(R Z5855 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1984 7),Z7347,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u121 Z2964 121) u125 125),Z4651⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5018,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1182,Z6446,Z1182,Z1182⟩,⟨Z2258,(R (R Z7835 u104 104) u116 116),Z2258,Z2258⟩,Z3521⟩,⟨⟨(R u65 Z415 65),(R (R Z5415 u90 90) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z6887,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,(R u121 Z2535 121),Z3763⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5766 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1825,Z7083,Z1825,Z1825⟩,(R u126 Z2812 126),Z4220⟩,⟨⟨Z943,Z5986,Z943,Z943⟩,⟨Z2032,(R Z7475 u108 108),Z2032,Z2032⟩,(R u126 Z3209 126),(R (R Z4732 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4745 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z6014 u108 108),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z2042,Z7501,Z2042,Z2042⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5027 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1208 u20 20) u32 32),Z6498,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,Z2295,Z3531⟩,⟨⟨(R u65 Z427 65),(R (R Z5463 u91 91) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1646 96),Z6893,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3782⟩,⟨⟨Z683,(R Z5773 u127 127),Z683,Z683⟩,⟨Z1830,Z7109,Z1830,Z1830⟩,Z2825,(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1062 117),Z6122,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2123 121),Z7567,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3359⟩,⟨⟨Z295,(R Z5050 u127 127),Z295,Z295⟩,⟨(R u121 Z1279 121),(R Z6638 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 Z2377 126),Z3575⟩,⟨⟨(R Z491 u90 90),(R Z5580 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1726,Z6920,Z1726,Z1726⟩,Z2620,Z3841⟩,⟨⟨(R u7 Z714 7),Z5802,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1895 u53 53),Z7203,(R Z1895 u53 53),(R Z1895 u53 53)⟩,Z2888,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4883 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1123,Z6250,Z1123,Z1123⟩,⟨Z2193,Z7667,Z2193,Z2193⟩,Z3430⟩,⟨⟨(R u71 Z325 71),(R Z5305 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1464,Z6719,Z1464,Z1464⟩,Z2412,Z3647⟩,⟨⟨Z553,(R Z5697 u127 127),Z553,Z553⟩,⟨Z1764,Z6976,Z1764,Z1764⟩,Z2668,(R Z4010 u76 76)⟩,⟨⟨(R u96 Z804 96),(R (R Z5837 u124 124) u127 127),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1956,Z7295,Z1956,Z1956⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4949 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),(R Z6394 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,Z7784,Z2243,Z2243⟩,Z3475⟩,⟨⟨(R u71 Z361 71),(R (R Z5388 u90 90) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1546 126),(R Z6867 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u64 Z2464 64),Z3718⟩,⟨⟨Z625,Z5744,Z625,Z625⟩,⟨Z1805,Z7044,Z1805,Z1805⟩,(R u117 Z2761 117),Z4096⟩,⟨⟨(R Z888 u20 20),(R Z5866 u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1993 7),(R Z7384 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3033 57),Z4683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4750 u76 76) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z6034,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z2056,Z7509,Z2056,Z2056⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5035 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u96 Z1217 96),(R Z6518 u108 108),(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R (R Z2318 u46 46) u61 61),Z3547⟩,⟨⟨Z436,(R Z5494 u91 91),Z436,Z436⟩,⟨(R u1 Z1663 1),(R Z6897 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2582 u54 54) u58 58),Z3799⟩,⟨⟨Z693,(R Z5778 u127 127),Z693,Z693⟩,⟨Z1834,Z7122,Z1834,Z1834⟩,(R Z2848 u53 53),(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4859 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,Z6142,Z1077,Z1077⟩,⟨Z2140,Z7606,Z2140,Z2140⟩,Z3378⟩,⟨⟨(R u7 Z304 7),(R Z5194 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6666 u116 116),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u126 Z2386 126),Z3593⟩,⟨⟨Z514,Z5656,Z514,Z514⟩,⟨Z1746,Z6937,Z1746,Z1746⟩,Z2652,Z3864⟩,⟨⟨(R u7 Z722 7),(R Z5809 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u117 Z1903 117),Z7227,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u64 Z2898 64),Z4388⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4888 u76 76) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,Z6306,Z1127,Z1127⟩,⟨Z2207,Z7677,Z2207,Z2207⟩,Z3445⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5317 u90 90) u91 91),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1481,Z6773,Z1481,Z1481⟩,Z2428,Z3675⟩,⟨⟨Z561,(R Z5705 u124 124),Z561,Z561⟩,⟨Z1771,Z6983,Z1771,Z1771⟩,Z2674,(R Z4032 u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5842 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1972 u104 104),Z7309,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 Z2953 121),(R Z4584 u124 124)⟩⟩,⟨⟨⟨Z156,(R Z4959 u91 91),Z156,Z156⟩,⟨(R u71 Z1165 71),Z6418,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,(R Z7806 u116 116),Z2248,Z2248⟩,Z3500⟩,⟨⟨(R u71 Z366 71),(R Z5403 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1566,Z6873,Z1566,Z1566⟩,(R (R Z2503 u108 108) u128 128),Z3735⟩,⟨⟨(R Z647 u79 79),(R Z5751 u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1816,Z7057,Z1816,Z1816⟩,(R (R u117 Z2770 117) u125 125),(R Z4115 u124 124)⟩,⟨⟨(R u84 Z906 84),Z5954,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1998,Z7417,Z1998,Z1998⟩,(R u64 Z3088 64),(R Z4703 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4777 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z6058,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u57 Z2091 57),Z7516,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3322⟩,⟨⟨Z268,(R Z5040 u124 124),Z268,Z268⟩,⟨(R u96 Z1223 96),Z6578,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2330,Z3563⟩,⟨⟨Z456,(R Z5500 u91 91),Z456,Z456⟩,⟨(R u65 Z1689 65),Z6901,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2607 u116 116),Z3823⟩,⟨⟨Z700,(R Z5786 u124 124),Z700,Z700⟩,⟨Z1838,(R Z7159 u108 108),Z1838,Z1838⟩,(R u117 Z2855 117),(R Z4303 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4865 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6162 u116 116),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7621 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3386⟩,⟨⟨(R u7 Z314 7),Z5270,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,(R Z6686 u104 104),Z1358,Z1358⟩,(R u126 Z2393 126),Z3608⟩,⟨⟨Z519,(R Z5670 u124 124),Z519,Z519⟩,⟨Z1753,Z6953,Z1753,Z1753⟩,Z2658,Z3881⟩,⟨⟨Z769,Z5817,Z769,Z769⟩,⟨Z1924,Z7259,Z1924,Z1924⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),Z4412⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4893 u76 76) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),Z6338,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2230,(R Z7718 u104 104),Z2230,Z2230⟩,Z3451⟩,⟨⟨(R u7 Z337 7),(R (R Z5361 u90 90) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1497 u125 125),Z6812,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R Z2451 u79 79) u127 127),Z3691⟩,⟨⟨Z599,(R Z5715 u124 124),Z599,Z599⟩,⟨Z1787,Z7016,Z1787,Z1787⟩,Z2683,(R Z4058 u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5851 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1976 u104 104),Z7332,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 Z2961 121),Z4639⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5012,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1172 71),(R Z6434 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2255,(R (R Z7828 u108 108) u116 116),Z2255,Z2255⟩,Z3506⟩,⟨⟨(R u1 Z389 1),(R Z5409 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z6884,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,Z2507,Z3754⟩,⟨⟨Z654,Z5756,Z654,Z654⟩,⟨Z1820,Z7073,Z1820,Z1820⟩,(R u126 (R u117 Z2806 117) 126),(R Z4196 u91 91)⟩,⟨⟨(R Z938 u20 20),Z5974,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2021 71),Z7455,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3206 126),(R Z4727 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4792 u76 76) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1046 u53 53),Z6102,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2115 121),(R Z7552 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3352⟩,⟨⟨Z288,(R Z5045 u124 124),Z288,Z288⟩,⟨(R u96 Z1228 96),(R Z6614 u108 108),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R Z2342 u125 125),Z3569⟩,⟨⟨Z462,(R (R (R Z5508 u91 91) u124 124) u127 127),Z462,Z462⟩,⟨Z1712,Z6911,Z1712,Z1712⟩,(R Z2612 u116 116),Z3833⟩,⟨⟨Z704,(R Z5794 u124 124),Z704,Z704⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z7176,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,Z2878,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4870 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,Z6202,Z1108,Z1108⟩,⟨(R Z2185 u108 108),(R Z7641 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3422⟩,⟨⟨(R u71 Z318 71),(R Z5296 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1364 u28 28),(R Z6702 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2403,Z3633⟩,⟨⟨Z547,(R Z5692 u127 127),Z547,Z547⟩,⟨Z1760,Z6965,Z1760,Z1760⟩,(R Z2662 u116 116),(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R Z783 u32 32),(R Z5827 u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1937,Z7280,Z1937,Z1937⟩,(R u57 Z2941 57),(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4902 u76 76) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),Z6358,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2235,Z7770,Z2235,Z2235⟩,Z3469⟩,⟨⟨(R u7 Z341 7),(R Z5376 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1535 126),Z6850,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2459,Z3708⟩,⟨⟨Z615,Z5738,Z615,Z615⟩,⟨Z1796,Z7026,Z1796,Z1796⟩,(R u117 Z2749 117),Z4082⟩,⟨⟨(R u65 Z853 65),(R Z5856 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1986 7),Z7364,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2996 121) 126),Z4652⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5019 u124 124),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6450,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2261,(R (R Z7838 u108 108) u116 116),Z2261,Z2261⟩,Z3522⟩,⟨⟨(R u65 Z418 65),(R (R Z5416 u90 90) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u92 Z1638 92) 96),Z6888,(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,(R u121 (R u117 Z2538 117) 121),Z3775⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5768,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1826,Z7089,Z1826,Z1826⟩,(R u126 Z2813 126),Z4224⟩,⟨⟨(R u84 Z947 84),Z5998,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2033,Z7476,Z2033,Z2033⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z4736 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4746 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z999 84),(R Z6022 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2052,Z7503,Z2052,Z2052⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5028 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1209 84),Z6502,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2310,Z3533⟩,⟨⟨(R u65 Z428 65),(R (R Z5472 u91 91) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u92 Z1649 92) 96),Z6894,(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,Z2560,Z3783⟩,⟨⟨Z687,Z5774,Z687,Z687⟩,⟨Z1831,Z7112,Z1831,Z1831⟩,Z2831,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4839 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),Z6126,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2125 121),Z7572,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3372⟩,⟨⟨Z296,(R Z5054 u124 124),Z296,Z296⟩,⟨(R u121 Z1280 121),(R Z6646 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2380 126),Z3579⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5584 u124 124),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1729,Z6921,Z1729,Z1729⟩,Z2623,Z3854⟩,⟨⟨(R u7 Z716 7),Z5804,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1897 u53 53),Z7204,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u64 Z2895 64),(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4884 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1124,Z6270,Z1124,Z1124⟩,⟨Z2194,(R Z7673 u104 104),Z2194,Z2194⟩,Z3433⟩,⟨⟨(R u71 Z326 71),(R Z5310 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6725,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2413,Z3649⟩,⟨⟨Z555,Z5699,Z555,Z555⟩,⟨Z1765,Z6979,Z1765,Z1765⟩,Z2669,(R Z4012 u76 76)⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5838,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1957,Z7296,Z1957,Z1957⟩,(R u121 Z2949 121),Z4554⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4950 u90 90) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),Z6398,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2244,(R Z7785 u116 116),Z2244,Z2244⟩,Z3489⟩,⟨⟨(R u71 Z362 71),(R (R Z5395 u90 90) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1553,(R Z6869 u104 104),Z1553,Z1553⟩,Z2472,Z3719⟩,⟨⟨Z635,(R Z5745 u124 124),Z635,Z635⟩,⟨Z1808,Z7047,Z1808,Z1808⟩,(R u117 Z2764 117),Z4100⟩,⟨⟨(R u84 Z891 84),(R Z5867 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1995 7),Z7385,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3034 57),(R Z4687 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4770 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z6046,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z2083,(R Z7510 u116 116),Z2083,Z2083⟩,Z3317⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5036,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z6522,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,(R (R Z2319 u46 46) u61 61),Z3548⟩,⟨⟨Z440,(R Z5496 u91 91),Z440,Z440⟩,⟨(R u1 Z1666 1),Z6898,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2585 u54 54) u58 58),Z3800⟩,⟨⟨Z695,Z5780,Z695,Z695⟩,⟨Z1835,Z7139,Z1835,Z1835⟩,Z2850,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4861 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R Z6150 u104 104),Z1079,Z1079⟩,⟨Z2151,(R Z7618 u104 104),Z2151,Z2151⟩,Z3382⟩,⟨⟨(R u7 Z305 7),(R (R Z5206 u90 90) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z6674 u104 104) u108 108),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u126 Z2388 126),Z3594⟩,⟨⟨Z515,Z5660,Z515,Z515⟩,⟨Z1749,Z6940,Z1749,Z1749⟩,Z2655,Z3866⟩,⟨⟨(R u7 Z723 7),(R Z5814 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u117 Z1905 117),Z7232,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),Z4392⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4889 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,Z6318,Z1128,Z1128⟩,⟨Z2212,Z7699,Z2212,Z2212⟩,Z3446⟩,⟨⟨Z334,(R (R (R Z5325 u90 90) u91 91) u124 124),Z334,Z334⟩,⟨Z1487,Z6787,Z1487,Z1487⟩,Z2432,Z3677⟩,⟨⟨Z564,(R Z5706 u127 127),Z564,Z564⟩,⟨Z1773,Z6986,Z1773,Z1773⟩,Z2677,(R (R Z4044 u76 76) u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z5845 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1973 u104 104),Z7314,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z2955 121),Z4600⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4965 u91 91) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1167 71),Z6422,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2249,(R Z7818 u104 104),Z2249,Z2249⟩,Z3501⟩,⟨⟨(R u71 Z368 71),(R Z5405 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1574 u32 32),(R (R Z6874 u104 104) u108 108),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R Z2504 u104 104) u128 128),Z3737⟩,⟨⟨(R Z651 u79 79),(R (R Z5752 u124 124) u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1817,Z7062,Z1817,Z1817⟩,(R (R u117 Z2771 117) u125 125),(R Z4116 u124 124)⟩,⟨⟨Z909,Z5958,Z909,Z909⟩,⟨(R u71 Z2016 71),Z7428,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3095 u28 28) u58 58),(R Z4704 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4782 u76 76) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6066,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u57 Z2095 57),Z7533,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3326⟩,⟨⟨Z269,(R Z5041 u127 127),Z269,Z269⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z6594 u116 116),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,Z2332,Z3564⟩,⟨⟨Z457,(R (R Z5501 u91 91) u124 124),Z457,Z457⟩,⟨(R u65 Z1692 65),Z6903,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2608 u116 116),Z3824⟩,⟨⟨Z701,(R Z5787 u127 127),Z701,Z701⟩,⟨Z1848,(R Z7161 u116 116),Z1848,Z1848⟩,(R u117 Z2863 117),(R (R Z4306 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4866 u76 76) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6166,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7634,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3388⟩,⟨⟨(R u7 Z315 7),(R Z5275 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1359,(R Z6690 u108 108),Z1359,Z1359⟩,(R u126 Z2394 126),Z3613⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z5671 u127 127),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1755,(R Z6957 u116 116),Z1755,Z1755⟩,Z2659,(R Z3974 u76 76)⟩,⟨⟨(R Z779 u32 32),(R Z5821 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1925,Z7272,Z1925,Z1925⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z4415 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4895 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R Z6342 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2232,Z7720,Z2232,Z2232⟩,Z3454⟩,⟨⟨(R u7 Z338 7),(R (R Z5362 u90 90) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1498 u125 125),Z6818,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R Z2452 u79 79) u127 127),Z3694⟩,⟨⟨Z602,(R Z5723 u124 124),Z602,Z602⟩,⟨Z1788,(R Z7022 u104 104),Z1788,Z1788⟩,(R Z2689 u20 20),(R Z4060 u90 90)⟩,⟨⟨(R u65 Z847 65),(R (R Z5852 u124 124) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1977,Z7334,Z1977,Z1977⟩,(R u121 Z2962 121),(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5015,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1174 71),Z6438,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2256,(R (R Z7833 u104 104) u108 108),Z2256,Z2256⟩,Z3517⟩,⟨⟨(R u1 Z392 1),(R (R Z5410 u90 90) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u92 Z1633 92) 96),Z6885,(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,(R u57 Z2509 57),Z3756⟩,⟨⟨Z657,Z5758,Z657,Z657⟩,⟨Z1823,Z7076,Z1823,Z1823⟩,(R u126 (R u117 Z2807 117) 126),Z4200⟩,⟨⟨(R Z940 u20 20),Z5978,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2022 71),Z7468,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3207 126),(R Z4728 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4793 u76 76) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1047 u53 53),Z6110,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u121 Z2117 121),(R Z7553 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3353⟩,⟨⟨Z292,(R Z5046 u127 127),Z292,Z292⟩,⟨(R u57 Z1239 57),(R Z6622 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2344 u125 125),Z3570⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5531 u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1717,(R Z6913 u108 108),Z1717,Z1717⟩,Z2613,Z3835⟩,⟨⟨(R u7 Z707 7),Z5796,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z7182,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,Z2884,(R (R Z4312 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4871 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R Z6214 u104 104),Z1114,Z1114⟩,⟨Z2187,Z7642,Z2187,Z2187⟩,Z3425⟩,⟨⟨(R u71 Z319 71),(R Z5297 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1365 u28 28),(R Z6710 u116 116),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2404,Z3635⟩,⟨⟨Z548,Z5693,Z548,Z548⟩,⟨Z1761,Z6971,Z1761,Z1761⟩,(R Z2663 u116 116),(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u96 Z798 96),(R Z5830 u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7281 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2945 57),Z4531⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4903 u76 76) u124 124) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z6374,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2236 u108 108),Z7776,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3470⟩,⟨⟨(R u7 Z342 7),(R Z5379 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1536 126),Z6863,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2461,Z3713⟩,⟨⟨Z620,Z5740,Z620,Z620⟩,⟨Z1797,Z7037,Z1797,Z1797⟩,(R u117 Z2755 117),Z4084⟩,⟨⟨Z864,(R Z5860 u124 124),Z864,Z864⟩,⟨(R u7 Z1987 7),Z7371,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2997 121) 126),Z4656⟩⟩,⟨⟨⟨Z194,(R Z5020 u127 127),Z194,Z194⟩,⟨(R Z1205 u20 20),Z6470,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2262,(R Z7839 u108 108),Z2262,Z2262⟩,Z3524⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1640 96),Z6889,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u121 Z2542 121),Z3776⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5769,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1827,Z7095,Z1827,Z1827⟩,(R u126 Z2815 126),Z4227⟩,⟨⟨(R u84 Z950 84),Z6002,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2035,(R Z7477 u116 116),Z2035,Z2035⟩,(R u64 Z3220 64),(R Z4739 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22574 ok22574)
