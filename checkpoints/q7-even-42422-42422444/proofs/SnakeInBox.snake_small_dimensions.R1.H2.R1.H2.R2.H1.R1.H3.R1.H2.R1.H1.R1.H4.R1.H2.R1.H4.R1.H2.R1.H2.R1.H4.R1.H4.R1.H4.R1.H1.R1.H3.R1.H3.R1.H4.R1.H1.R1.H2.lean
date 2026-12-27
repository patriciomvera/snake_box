import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s31576 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178809) (lf 8191183122324250886182) (lf 90117)) (node (lf 125906229436579) (lf 918820094346887196) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 1117009263874179136) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074083391570215076) (lf 6493992579054663139336) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017453136398098442) (lf 3342697) (lf 7969903271426765963326) (lf 81000834017453136398098442)) (node (lf 12685025453) (lf 116556688949288) (lf 12685025453) (lf 12685025453)) (node (lf 13893198023) (lf 8486511197877514797142) (lf 13893198023) (lf 13893198023)) (node (lf 15906676909) (lf 7453178237092054122508) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147925125) (lf 918833285130780683) (lf 12147925125) (lf 12147925125)) (node (lf 9002839869819446395028) (lf 8855256909476329340980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068487) (lf 1130507969201946632) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 8191246162823429537812) (lf 2023543) (lf 2023543))) (node (node (lf 121506840682645) (lf 1026943867054456843) (lf 121506840682645) (lf 121506840682645)) (node (lf 69823216672799) (lf 9150539923744552026166) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832804045) (lf 1130534359360454692) (lf 14832804045) (lf 14832804045)) (node (lf 3260681) (lf 7969885237237047148570) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3211591) (lf 8560262118987189125158) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1026906485403975708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15637979273) (lf 1026943867054456896) (lf 15637979273) (lf 15637979273)) (node (lf 9076870068535266394278) (lf 8781397851398063046664) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647199) (lf 3252619) (lf 8560262138778398425162) (lf 647199)) (node (lf 7449485359) (lf 125352782102568) (lf 7449485359) (lf 7449485359)) (node (lf 1843345) (lf 1008926171754922074) (lf 1843345) (lf 1843345)) (node (lf 110621361578709332299202606) (lf 7969741114352389636108) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12416458889) (lf 1080963975187660854) (lf 12416458889) (lf 12416458889)) (node (lf 135802505322663) (lf 8265096207105371308084) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549304248956297302) (lf 1130525561656688652) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66527500640313) (lf 882796790993436694) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2080595991) (lf 126452293746699) (lf 2080595991) (lf 2080595991)) (node (lf 4362477601) (lf 9150639002936354357302) (lf 4362477601) (lf 4362477601)) (node (lf 123710025162959) (lf 1130534360165761072) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162391) (lf 7969849211738563002400) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 7305793455477668479024) (lf 10000343173)) (node (lf 57728185999399) (lf 1008905279020367912) (lf 57728185999399) (lf 57728185999399)) (node (lf 129206509461699) (lf 128651317035072) (lf 129206509461699) (lf 129206509461699)) (node (lf 13282196222757368004648) (lf 8560145008904202862600) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 3288604689) (lf 94567060045864) (lf 3288604689) (lf 3288604689)) (node (lf 91882494649641645491159056) (lf 837764097147093036) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430134467) (lf 1035951068054077536) (lf 14430134467) (lf 14430134467)) (node (lf 132507192107185) (lf 8560199054298754662412) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87421711769747) (lf 125351036977163) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524279119913) (lf 1008905281033994292) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885013) (lf 138001997414422) (lf 16711885013) (lf 16711885013)) (node (lf 1941725) (lf 999903577189629974) (lf 1941725) (lf 1941725))) (node (node (lf 10625612834976808796176) (lf 6641602571436743295004) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 9150503897146556252218) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179297) (lf 1130534361642156102) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211553) (lf 8781397866791225835556) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122313) (lf 3342687) (lf 8781505964177399201848) (lf 1122313)) (node (lf 15772000419) (lf 117653516058664) (lf 15772000419) (lf 15772000419)) (node (lf 112713566560397) (lf 8265123246295321624660) (lf 112713566560397) (lf 112713566560397)) (node (lf 199018987479114) (lf 7010429357724455305228) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 12013707411) (lf 126452897726504) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 963864886713696300) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 9150666050922397696102) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007219) (lf 6125057704176870785044) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236565) (lf 1080980467862077524) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227824150620029082) (lf 8855274924974350483510) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066955) (lf 1130525562596212762) (lf 122610245066955) (lf 122610245066955)) (node (lf 925761) (lf 8560009910810986151962) (lf 925761) (lf 925761))) (node (node (lf 12013838499) (lf 819740902544556060) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 9150639005135377612858) (lf 15369543813) (lf 15369543813)) (node (lf 15504007331) (lf 8559955857719852957704) (lf 15504007331) (lf 15504007331)) (node (lf 3522861) (lf 8560199067492894195748) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155659) (lf 3473723) (lf 7305766428382346068006) (lf 155659)) (node (lf 125906229436549) (lf 8043744272225569259548) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564253893) (lf 1026938369496236096) (lf 14564253893) (lf 14564253893)) (node (lf 61029942616103) (lf 7969732104954111623176) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 918820095555379332) (lf 3506539) (lf 8781623061066245931070) (lf 918820095555379332)) (node (lf 11611185293) (lf 1117010363385823272) (lf 11611185293) (lf 11611185293)) (node (lf 16040714439) (lf 1008923972731666518) (lf 16040714439) (lf 16040714439)) (node (lf 62129856929895) (lf 7010483400919983849484) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7822230220957683957892) (lf 1053941275965161483) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638441930791) (lf 837768495193604148) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108004270019068102) (lf 1130534357481406472) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7986798679) (lf 972862187813158934) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506572181645) (lf 1080987063388209163) (lf 121506572181645) (lf 121506572181645)) (node (lf 105015844192414) (lf 8634040096878999814198) (lf 105015844192414) (lf 105015844192414)) (node (lf 1826911) (lf 1130507971215212582) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 8560262112390119358490) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3342663) (lf 7010591507102250238000) (lf 1597603)) (node (lf 100066766635142) (lf 1080949680932519964) (lf 100066766635142) (lf 100066766635142)) (node (lf 1044953874094915720) (lf 1117015860944044096) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9076870067985174806694) (lf 7453277314084833198088) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 1117021358502264872) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 8855473103149164445786) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994831) (lf 7453277316283856453644) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 101165808386184) (lf 102258876825611) (lf 101165808386184) (lf 101165808386184)) (node (lf 1107986675685277862) (lf 8412679166894570913844) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 136903762043093) (lf 1130491477332590612) (lf 136903762043093) (lf 136903762043093)) (node (lf 1121531563521933528) (lf 828759092217905174) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6375596055) (lf 1117024657037197323) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 1116992771602710582) (lf 5033730115) (lf 5033730115)) (node (lf 8265145767599913156766) (lf 1130531062167699512) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293463) (lf 8191246169420499304480) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221601413) (lf 3227993) (lf 8781541988576371720240) (lf 13221601413)) (node (lf 57727649128485) (lf 100059853537320) (lf 57727649128485) (lf 57727649128485)) (node (lf 1053962173263995074) (lf 954875279644983372) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 136904835916005) (lf 8560199052099731406856) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187981) (lf 100064618266664) (lf 1187981) (lf 1187981)) (node (lf 131953275011216) (lf 1008900880973955116) (lf 131953275011216) (lf 131953275011216)) (node (lf 1744981) (lf 1080987064327864416) (lf 1744981) (lf 1744981)) (node (lf 16175177961) (lf 8781623033578455236620) (lf 16175177961) (lf 16175177961))) (node (node (lf 120407060603027) (lf 136348502523968) (lf 120407060603027) (lf 120407060603027)) (node (lf 136901614297269) (lf 1053941277307781172) (lf 136901614297269) (lf 136901614297269)) (node (lf 2040025) (lf 138004279394326) (lf 2040025) (lf 2040025)) (node (lf 8523735135) (lf 1044942872669356054) (lf 8523735135) (lf 8523735135))) (node (node (lf 10805829789) (lf 774704906270769180) (lf 10805829789) (lf 10805829789)) (node (lf 55531042021381) (lf 8412679170193105797178) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101272225) (lf 1130534361910591562) (lf 15101272225) (lf 15101272225)) (node (lf 3162407) (lf 7453277329477995986980) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188972292462395396) (lf 3391845) (lf 8781541992974418231352) (lf 1188972292462395396)) (node (lf 15704883362) (lf 128649974513704) (lf 15704883362) (lf 15704883362)) (node (lf 8707854107422429315212) (lf 9150593983432754987092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943843) (lf 7969660049559096819724) (lf 16040943843) (lf 16040943843))) (node (node (lf 945853788618653843) (lf 9060728872) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1482805) (lf 8855464070661142249516) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 1080992561886003306) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023603) (lf 7010510426915794632724) (lf 2023603) (lf 2023603))) (node (node (lf 1279039888305635348) (lf 116556688949259) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685058221) (lf 954863182198341686) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675210) (lf 1130494776672829472) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 7010510430214329516058) (lf 3195139) (lf 3195139))) (node (node (lf 15235080355) (lf 837755301054070812) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 963882476215304256) (lf 56630687883331) (lf 56630687883331)) (node (lf 1876069) (lf 828737101985136648) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 6789194543922755797030) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3309887) (lf 8560145025396877279270) (lf 548883)) (node (lf 1026919682161262724) (lf 8265123215508996046876) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1908935) (lf 1117010363385823296) (lf 1908935) (lf 1908935)) (node (lf 108203214755541699262988326) (lf 6494001586253917896712) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 139275) (lf 3285391) (lf 8560181070686570725444) (lf 139275)) (node (lf 103915728511141) (lf 119855223881768) (lf 103915728511141) (lf 103915728511141)) (node (lf 1843407) (lf 1035945570495938646) (lf 1843407) (lf 1843407)) (node (lf 69826572574823) (lf 6493992581253686394892) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10256777044239291965446) (lf 100064618348598) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 1008905279020466228) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 1130488178260787212) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 972865486348091414) (lf 16712130775) (lf 16712130775))) (node (node (lf 8117414157133615939724) (lf 1053967664244621323) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105015844192414) (lf 8634058111277509328950) (lf 105015844192414) (lf 105015844192414)) (node (lf 69825498701911) (lf 1130525563401519142) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162383) (lf 8560027928508030550048) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3440973) (lf 8781478938181588418608) (lf 1409359877)) (node (lf 26940786663461) (lf 1008900880973791272) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 1080989262411497536) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731273498665) (lf 7010591485112017682440) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695903) (lf 837755296490422283) (lf 1695903) (lf 1695903)) (node (lf 62125695672361) (lf 136347898544168) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107619411) (lf 1080983765792981082) (lf 6107619411) (lf 6107619411)) (node (lf 131957436268750) (lf 8560117989505461846028) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 118759605141640) (lf 112155286831115) (lf 118759605141640) (lf 118759605141640)) (node (lf 35737953558581) (lf 8265123228703135580212) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711885015) (lf 1130514567077117972) (lf 16711885015) (lf 16711885015)) (node (lf 1121530463204868280) (lf 999895880608120854) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14966595743) (lf 136347898544139) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 981886979388473402) (lf 13356277955) (lf 13356277955)) (node (lf 1004422578034032798) (lf 1130522266477199422) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244315) (lf 8781695102167609573408) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3440987) (lf 8781623053369664536624) (lf 1105927)) (node (lf 31339370061833) (lf 1008906378532012072) (lf 31339370061833) (lf 31339370061833)) (node (lf 182524098199620) (lf 1035940072937799756) (lf 182524098199620) (lf 182524098199620)) (node (lf 16712016103) (lf 8781695088973470040072) (lf 16712016103) (lf 16712016103))) (node (node (lf 11879587985) (lf 112159246352424) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 1116987273641459756) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522516036) (lf 1035953267077333092) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1085498367919587504) (lf 972858889278242836) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 120409073901723) (lf 1026932871938015243) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 7527109351664846848054) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275482) (lf 1130494776270176282) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1040505) (lf 1071965570347876374) (lf 1040505) (lf 1040505))) (node (node (lf 123705863938193) (lf 810733703289798684) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953940565911115702276) (lf 9150566947541339553850) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7181475939) (lf 5460866824533992112136) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 8781442902787499622436) (lf 3326247) (lf 3326247)))) (node (node (node (lf 106507) (lf 3539301) (lf 8781695115361749106744) (lf 106507)) (node (lf 1417261) (lf 1008918473160097832) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 9150621005030519259220) (lf 7449731147) (lf 7449731147)) (node (lf 16175177963) (lf 972854491231731724) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537312403) (lf 918828887084204043) (lf 10537312403) (lf 10537312403)) (node (lf 11363446580124630417428) (lf 1053936879261270060) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 52232775721031) (lf 1130484879457419272) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 7305703368091958116372) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397517) (lf 1117010364392734806) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244535) (lf 1026920777310011446) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956382669815962) (lf 1130525562998865952) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260675) (lf 7969786158045244817434) (lf 3260675) (lf 3260675))) (node (node (lf 29139809902627) (lf 1008892084880932892) (lf 29139809902627) (lf 29139809902627)) (node (lf 12027736550504384708614) (lf 1080976068271767616) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13134550210374361710628) (lf 7969687068957837836296) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3473717) (lf 7969786164642314584102) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 8191246172719034187814) (lf 1204357)) (node (lf 56627600613411) (lf 8855446047466539712540) (lf 56627600613411) (lf 56627600613411)) (node (lf 1777861) (lf 1035947767908483136) (lf 1777861) (lf 1777861)) (node (lf 127008828350631) (lf 7453232278088559411208) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253963) (lf 3359091) (lf 8781623065464292442182) (lf 253963)) (node (lf 103915460010125) (lf 123153758814248) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679505) (lf 1117010363788755030) (lf 1679505) (lf 1679505)) (node (lf 69826438324303) (lf 6494001588452941152268) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14563942549) (lf 963870384875814966) (lf 14563942549) (lf 14563942549)) (node (lf 101717107957927) (lf 1080962874132135988) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987498068) (lf 1130500272888872972) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577650871) (lf 999889283538255894) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214846491) (lf 1080990363466727526) (lf 2214846491) (lf 2214846491)) (node (lf 4362592305) (lf 1008906380545622070) (lf 4362592305) (lf 4362592305)) (node (lf 105784551419033653416149022) (lf 1130512369932877872) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 7453232291282698944544) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 7969849220534656024624) (lf 2483134469)) (node (lf 31339370061863) (lf 819754091852234792) (lf 31339370061863) (lf 31339370061863)) (node (lf 120410282221763) (lf 1080990361923141696) (lf 120410282221763) (lf 120410282221763)) (node (lf 66528037642341) (lf 8560117987306438590472) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214731789) (lf 1053928081825431563) (lf 2214731789) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 6863008545114027376684) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698586323) (lf 9150612004428334268512) (lf 14698586323) (lf 14698586323)) (node (lf 62129856913457) (lf 7453376395475658784780) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 50031738724379) (lf 117653516058631) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524816023607) (lf 8412724202890844700724) (lf 66524816023607) (lf 66524816023607)) (node (lf 136904298930389) (lf 137999849668630) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056429) (lf 999900278654697494) (lf 2056429) (lf 2056429))) (node (node (lf 999903581619609754) (lf 963856087935942684) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 13624729795) (lf 1053944574500143162) (lf 13624729795) (lf 13624729795)) (node (lf 6510288929) (lf 1130514570298343492) (lf 6510288929) (lf 6510288929)) (node (lf 3473693) (lf 7453232293481722200100) (lf 3473693) (lf 3473693)))) (node (node (node (lf 581639) (lf 3162463) (lf 7453340390867895566392) (lf 581639)) (node (lf 89462576903014139050622984) (lf 102258876825640) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14832738507) (lf 1117004866230616140) (lf 14832738507) (lf 14832738507)) (node (lf 16712081641) (lf 6051198665889813790732) (lf 16712081641) (lf 16712081641))) (node (node (lf 1543675923) (lf 123154362794024) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 8855392013067104190508) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530437) (lf 1080989263351119972) (lf 119311307530437) (lf 119311307530437)) (node (lf 1666396739890462770) (lf 8559982885914686996500) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 981886983952629915) (lf 1026937272333533268) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 172627285393434) (lf 8264979114614571089974) (lf 172627285393434) (lf 172627285393434)) (node (lf 122610379350219) (lf 1130511268944838682) (lf 122610379350219) (lf 122610379350219)) (node (lf 991345) (lf 1071975465952673814) (lf 991345) (lf 991345))) (node (node (lf 2617548835) (lf 8264961085922410414108) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 1008908579568877626) (lf 14295867589) (lf 14295867589)) (node (lf 15369789635) (lf 7969624018563054534664) (lf 15369789635) (lf 15369789635)) (node (lf 3375405) (lf 8781505953182282924068) (lf 3375405) (lf 3375405)))) (node (node (node (lf 42334217805837) (lf 3539303) (lf 7969885257028256448574) (lf 42334217805837)) (node (lf 164929965760524) (lf 1008922871206674472) (lf 164929965760524) (lf 164929965760524)) (node (lf 1695947) (lf 8412697199984778100822) (lf 1695947) (lf 1695947)) (node (lf 16175177957) (lf 6493947545257412608012) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108525670547) (lf 1080958476085461003) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 7822239241346715402292) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 1130493675550572552) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040053) (lf 8560117993903508357140) (lf 2040053) (lf 2040053))) (node (node (lf 103914386186381) (lf 1053962166686400523) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823350956087) (lf 1116992771199598646) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853149) (lf 1130507971080994852) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 7305766421785276301338) (lf 3547567) (lf 3547567))) (node (node (lf 55528894308389) (lf 1080949679992602652) (lf 55528894308389) (lf 55528894308389)) (node (lf 14430036163) (lf 981901273039798336) (lf 14430036163) (lf 14430036163)) (node (lf 130307497435301) (lf 6493974564656153624584) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408183) (lf 7231952430489609371686) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 8560118003799113007142) (lf 155653)) (node (lf 99517413499013) (lf 7896161312436369653788) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023109831) (lf 116556688949312) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041038983332) (lf 6789140484234552836104) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293082253) (lf 3359083) (lf 8560199081786545356862) (lf 95118293082253)) (node (lf 11879686285) (lf 1008923970718318632) (lf 11879686285) (lf 11879686285)) (node (lf 14966972619) (lf 8634085150467459645526) (lf 14966972619) (lf 14966972619)) (node (lf 15906480301) (lf 7969687071156861091852) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295408773) (lf 954862086109429812) (lf 14295408773) (lf 14295408773)) (node (lf 9002857884217955877012) (lf 9150404814656219037748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 1130512367248523272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 8560181044298291658772) (lf 8523800679) (lf 8523800679))) (node (node (lf 103914654638221) (lf 1035951068658057312) (lf 103914654638221) (lf 103914654638221)) (node (lf 96111964126363120197550110) (lf 954863185017077814) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832803997) (lf 1130500274633703462) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 8191246166121964421146) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3227975) (lf 8560289140584953397286) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 1035913684658733084) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1908953) (lf 1035951066443415616) (lf 1908953) (lf 1908953)) (node (lf 8781695141208057757862) (lf 6789194527430081380360) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647215) (lf 3449251) (lf 8560289168072744091736) (lf 647215)) (node (lf 4228243495) (lf 1080990361923141672) (lf 4228243495) (lf 4228243495)) (node (lf 1974417) (lf 9150612001129799385178) (lf 1974417) (lf 1974417)) (node (lf 132507192090855) (lf 8191102043237306908684) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14563942537) (lf 1080963973643681803) (lf 14563942537) (lf 14563942537)) (node (lf 855785096552530086) (lf 9150539922645040398388) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1549304248956297300) (lf 1130534357749841932) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 136905775456473) (lf 891803990382395414) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4228112411) (lf 1080992560946429963) (lf 4228112411) (lf 4228112411)) (node (lf 11806208975238511067168) (lf 1053942376819408950) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 123710025162911) (lf 1130507972423172152) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211543) (lf 8191210140623480274976) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074084997) (lf 3408215) (lf 7969885249331675054128) (lf 11074084997)) (node (lf 57727112241161) (lf 1116991671687872552) (lf 57727112241161) (lf 57727112241161)) (node (lf 981897982156300482) (lf 1117024657037197376) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13282196226605860044840) (lf 8191246156226359771144) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 9731940489) (lf 94560953106443) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 918828887084367916) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 9150639026026098540640) (lf 14430134419) (lf 14430134419)) (node (lf 16175194345) (lf 8781559983183671934988) (lf 16175194345) (lf 16175194345))) (node (node (lf 102815008792731) (lf 128649974513675) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524816023593) (lf 1026919679543509044) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711950553) (lf 138002265882646) (lf 16711950553) (lf 16711950553)) (node (lf 1941693) (lf 1044939574134423574) (lf 1941693) (lf 1941693))) (node (node (lf 10625756950164884652048) (lf 6715389547731715719196) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 918836587021303866) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321377) (lf 1130522267282505802) (lf 15101321377) (lf 15101321377)) (node (lf 3244321) (lf 6789194542823244169252) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740061023700435124228) (lf 3490145) (lf 8560172056890246201400) (lf 9740061023700435124228)) (node (lf 15772115117) (lf 119852807749672) (lf 15772115117) (lf 15772115117)) (node (lf 13758931085) (lf 981901275455766612) (lf 13758931085) (lf 13758931085)) (node (lf 199018786078794) (lf 7231790286609372577804) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 14161191059) (lf 131950455947304) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 981879285223211052) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406036) (lf 1080990362862747750) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056439) (lf 8560027921910960783380) (lf 2056439) (lf 2056439))) (node (node (lf 18143888236557) (lf 1080980466318344203) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107381) (lf 9150422830154240180278) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 1130531060154433562) (lf 122610245066907) (lf 122610245066907)) (node (lf 794689) (lf 7453223280784909303834) (lf 794689) (lf 794689))) (node (node (lf 15235063971) (lf 837755296893321244) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 1053944575842664506) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442819) (lf 738665108095549448) (lf 15772442819) (lf 15772442819)) (node (lf 3178801) (lf 8560262117887677497380) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3506491) (lf 7453340380972290916390) (lf 286731)) (node (lf 810742502000967812) (lf 8265105201110486532124) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15637995717) (lf 1035945568885194816) (lf 15637995717) (lf 15637995717)) (node (lf 57731273252903) (lf 8191093033839028895752) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828891648401540) (lf 3539307) (lf 8560289153779092930622) (lf 918828891648401540)) (node (lf 15906218149) (lf 117656200593448) (lf 15906218149) (lf 15906218149)) (node (lf 16040845519) (lf 9150611998930776129622) (lf 16040845519) (lf 16040845519)) (node (lf 69826572574827) (lf 7453205258689818394636) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10256632915856606773254) (lf 1080962875676033076) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638441930775) (lf 954862082686713908) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108007568621101254) (lf 1103463281961631756) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 7986798647) (lf 999883785980035094) (lf 7986798647) (lf 7986798647))) (node (node (lf 6936696433977169445004) (lf 1117015861950873696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819316918) (lf 963870384271835190) (lf 12819316918) (lf 12819316918)) (node (lf 53332690034775) (lf 1130512369261789222) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 8781623041275036631066) (lf 3244301) (lf 3244301)))) (node (node (node (lf 873787397950718084) (lf 3162443) (lf 7305739412282139934768) (lf 873787397950718084)) (node (lf 126455045701766) (lf 1116978477951549468) (lf 126455045701766) (lf 126455045701766)) (node (lf 1663051) (lf 123153758814272) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 7969786148149640167432) (lf 1908841) (lf 1908841))) (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (node (lf 35737416622121) (lf 128651317035048) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107603027) (lf 1035947769519194202) (lf 6107603027) (lf 6107603027)) (node (lf 1080995317913796814) (lf 7969786150348663422988) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 118757994430600) (lf 1026922976333217803) (lf 118757994430600) (lf 118757994430600)) (node (lf 1107989974287311014) (lf 8634040095779488186420) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384981) (lf 1130494775867523092) (lf 14564384981) (lf 14564384981)) (node (lf 1121531563521933496) (lf 855780690384781334) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375858207) (lf 131950456062064) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 918836583665762362) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708973726) (lf 1130511271360757822) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326231) (lf 8560181050895361425440) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3277145) (lf 7969903263730184568880) (lf 11074183301)) (node (lf 31338833158153) (lf 918834384642424872) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053962173398212802) (lf 1008918475173527628) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15638257893) (lf 8191327221019652587528) (lf 15638257893) (lf 15638257893))) (node (node (lf 10805715081) (lf 100059182333963) (lf 10805715081) (lf 10805715081)) (node (lf 16107577488) (lf 1026915279751872556) (lf 16107577488) (lf 16107577488)) (node (lf 48933972369429) (lf 1117015861346893920) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057856689) (lf 8781695091172493295628) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120409073885339) (lf 136347495432203) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622839) (lf 1080962875072053300) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 138004682096662) (lf 1794139) (lf 1794139)) (node (lf 8523735103) (lf 972886377069330454) (lf 8523735103) (lf 8523735103))) (node (node (lf 123705863954589) (lf 810733699129049116) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953868503918561476612) (lf 963872583295090746) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1013431976714764448) (lf 1130531064717836382) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227943) (lf 7969786163542802956324) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1188972292932182022) (lf 3424613) (lf 7969903268128231079992) (lf 1188972292932182022)) (node (lf 15704998060) (lf 131948912050216) (lf 15704998060) (lf 15704998060)) (node (lf 1695823) (lf 1008922873220038740) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 8191020978444014092300) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 8456044555) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 1026915281496997932) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1117021358905032810) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 7453232284685629177876) (lf 2056419) (lf 2056419))) (node (node (lf 1279039888305635340) (lf 1008923973335646294) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685058205) (lf 963870381587300406) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675162) (lf 1130500274231050272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 7453232287984164061210) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 918820090991345692) (lf 1466531) (lf 1466531)) (node (lf 56630687948871) (lf 1008918473160097856) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 972852292208476168) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375413) (lf 7010555472807673069606) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 8781505954281794551846) (lf 548899)) (node (lf 1026919682631049348) (lf 981870489130188828) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630345) (lf 117656200593472) (lf 1630345) (lf 1630345)) (node (lf 131407277777063) (lf 6789149491433807593480) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 253969) (lf 3309935) (lf 8560262135479863541828) (lf 253969)) (node (lf 97318390243469) (lf 1026943867054456872) (lf 97318390243469) (lf 97318390243469)) (node (lf 1974479) (lf 1053959969005453398) (lf 1974479) (lf 1974479)) (node (lf 69826438324327) (lf 7453223273088327909388) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 84023517546408279781031942) (lf 100059853537291) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65424633159703) (lf 1026919677798383668) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 1130491476795719692) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130743) (lf 747687700647411734) (lf 16712130743) (lf 16712130743))) (node (node (lf 8117414155484147122316) (lf 1080989263955099748) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738356228145) (lf 9150566945342316298294) (lf 35738356228145) (lf 35738356228145)) (node (lf 69825364451415) (lf 1130531060959739942) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211535) (lf 6494001599448057430048) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 7231979457584931782704) (lf 2483101701)) (node (lf 31338833174565) (lf 1026915279751708712) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979639883) (lf 1117018059967332416) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642343) (lf 7305739390291907379208) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113260302041222) (lf 85766202163211) (lf 113260302041222) (lf 113260302041222)) (node (lf 62126769446957) (lf 810742495222071340) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107586627) (lf 1117012562812010586) (lf 6107586627) (lf 6107586627)) (node (lf 131957436235982) (lf 7453340366678639755276) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 972878685320413320) (lf 116553870213127) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 31339772813353) (lf 8634058110177997701172) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777879) (lf 137999044263958) (lf 1777879) (lf 1777879)) (node (lf 2056427) (lf 1071953475719790614) (lf 2056427) (lf 2056427))) (node (node (lf 12819095707) (lf 774704900767809564) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 1008908577555349562) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1130525565012131902) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 6494001601647080685604) (lf 3293467) (lf 3293467)))) (node (node (node (lf 73735) (lf 3473755) (lf 8560289146082511536176) (lf 73735)) (node (lf 57728186064937) (lf 1080963973643681832) (lf 57728186064937) (lf 57728186064937)) (node (lf 182524098199564) (lf 9150639015030982262860) (lf 182524098199564) (lf 182524098199564)) (node (lf 136905372803301) (lf 666609712141336588) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1319057) (lf 112155286634507) (lf 1319057) (lf 1319057)) (node (lf 3959873587) (lf 94566456229932) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522515988) (lf 9150639028225121796196) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 811091) (lf 1044916484389912596) (lf 811091) (lf 811091))) (node (node (lf 120409073868947) (lf 1053954470104891403) (lf 120409073868947) (lf 120409073868947)) (node (lf 172627486793778) (lf 7822257256844736544822) (lf 172627486793778) (lf 172627486793778)) (node (lf 1558297154224209946) (lf 1130500273828397082) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1040497) (lf 972888576092618774) (lf 1040497) (lf 1040497))) (node (node (lf 15100813457) (lf 6863008536317934354460) (lf 15100813457) (lf 15100813457)) (node (lf 14295802051) (lf 981886981804605498) (lf 14295802051) (lf 14295802051)) (node (lf 7181492323) (lf 6124949611188743929864) (lf 7181492323) (lf 7181492323)) (node (lf 3408169) (lf 7010591500505180471332) (lf 3408169) (lf 3408169)))) (node (node (node (lf 221195) (lf 3359079) (lf 7305793463174249873470) (lf 221195)) (node (lf 26941055082509) (lf 1117004865827602472) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1035944470984310868) (lf 6375989319) (lf 6375989319)) (node (lf 15906726117) (lf 1044912086343401484) (lf 15906726117) (lf 15906726117))) (node (node (lf 12147925139) (lf 954857688062918700) (lf 12147925139) (lf 12147925139)) (node (lf 1387137825643986964) (lf 1080958477025542188) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775720983) (lf 137997836271624) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 7969786154746709934100) (lf 1859763) (lf 1859763))) (node (node (lf 86322065875085) (lf 117656804900950) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244527) (lf 1035927976698970166) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305051) (lf 1130534359092019232) (lf 15101305051) (lf 15101305051)) (node (lf 3285391) (lf 7969822186842263846938) (lf 3285391) (lf 3285391))) (node (node (lf 29140078370853) (lf 1026906483658850332) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736550504854511622) (lf 1117004865827602496) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1603336999258325028) (lf 8559982879317617229832) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506485) (lf 8560081975002093977638) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 8560181054193896308774) (lf 1335429)) (node (lf 56628540153895) (lf 9150593952646429409308) (lf 56628540153895) (lf 56628540153895)) (node (lf 1908933) (lf 1080983764853276736) (lf 1908933) (lf 1908933)) (node (lf 135805726941351) (lf 7969741112153366380552) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385035) (lf 3391859) (lf 8560289158177139441734) (lf 385035)) (node (lf 8707709976289488437388) (lf 1035953265466703912) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16175079629) (lf 8412724223781565628506) (lf 16175079629) (lf 16175079629)) (node (lf 69826438291535) (lf 6789149493632830849036) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12416360585) (lf 1008906381149601846) (lf 12416360585) (lf 12416360585)) (node (lf 105015777091751) (lf 1116991671687970868) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549291054346977364) (lf 1130507969470382092) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1117028512710705334) (lf 792724797103849494) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 2214846487) (lf 1080990361923141643) (lf 2214846487) (lf 2214846487)) (node (lf 4362592289) (lf 8855464076158700388406) (lf 4362592289) (lf 4362592289)) (node (lf 105785658228184424395685918) (lf 1130514568956166192) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178773) (lf 8560036935707285307424) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 8191210149419573297200) (lf 4630618117)) (node (lf 26940786663433) (lf 98960341893160) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206375243971) (lf 126452293746752) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454227497) (lf 8781478916191355863048) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288473613) (lf 1080949681536499740) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491191848) (lf 819749694476828716) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14295916739) (lf 1026943868799320160) (lf 14295916739) (lf 14295916739)) (node (lf 7584210993) (lf 8560181039900245147660) (lf 7584210993) (lf 7584210993))) (node (node (lf 85231410240267290920763402) (lf 117656804573248) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66524279136297) (lf 8634085131775761973300) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272277) (lf 138000520839190) (lf 15101272277) (lf 15101272277)) (node (lf 2056413) (lf 1044936275599491094) (lf 2056413) (lf 2056413))) (node (node (lf 1318945) (lf 1008892084880736284) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1080966172667019322) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315872) (lf 1130514570432561222) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490077) (lf 7969741127546529169444) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122439) (lf 3211615) (lf 7969849224932702535736) (lf 1122439)) (node (lf 89464347826477860678582308) (lf 1008908577555300392) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15906480331) (lf 8412679184486756958292) (lf 15906480331) (lf 15906480331)) (node (lf 1117024664621465828) (lf 6124985642184786214924) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1812111379) (lf 123151745089547) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 954857687458938924) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 1117018060370149476) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023669) (lf 7010483405318030360596) (lf 2023669) (lf 2023669))) (node (node (lf 981886983818403986) (lf 1026937269984591883) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819341499) (lf 8412553067204515938358) (lf 12819341499) (lf 12819341499)) (node (lf 122610379350171) (lf 1130512368456482842) (lf 122610379350171) (lf 122610379350171)) (node (lf 991329) (lf 1044957166320730134) (lf 991329) (lf 991329))) (node (node (lf 10699552943005363372067) (lf 8486322014807327686684) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 15369609413) (lf 1026922978078392378) (lf 15369609413) (lf 15369609413)) (node (lf 15369789603) (lf 8559919828922833928200) (lf 15369789603) (lf 15369789603)) (node (lf 3440941) (lf 7969876235535350530084) (lf 3440941) (lf 3440941)))) (node (node (node (lf 80999653353768227677749252) (lf 3178857) (lf 8191246185913173721150) (lf 80999653353768227677749252)) (node (lf 164929764360204) (lf 1026937269984591912) (lf 164929764360204) (lf 164929764360204)) (node (lf 1695943) (lf 8634058128869695373398) (lf 1695943) (lf 1695943)) (node (lf 16175177933) (lf 7010456379322219577356) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136283283) (lf 94566456066059) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 8043600170231632674868) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151174) (lf 1130494775062216712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007269) (lf 7305766418486741418004) (lf 2007269) (lf 2007269))) (node (node (lf 121506572230797) (lf 1080983764853276683) (lf 121506572230797) (lf 121506572230797)) (node (lf 69823350956063) (lf 100064014368822) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 1130512369127571492) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 7969849208440028119066) (lf 3178761) (lf 3178761))) (node (node (lf 55528894341157) (lf 1116978477548437532) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503777987) (lf 1008922871206674496) (lf 15503777987) (lf 15503777987)) (node (lf 9003074085041039229124) (lf 7969714090555602108424) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424567) (lf 7305739406784581795878) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 8781478932684030279718) (lf 286725)) (node (lf 125906229502117) (lf 8265096193911231774748) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 981902372551442496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 7305649318299359805448) (lf 1892455) (lf 1892455))) (node (node (lf 112711552966797) (lf 3441003) (lf 8191327250706466537534) (lf 112711552966797)) (node (lf 15906250925) (lf 1026938369496236072) (lf 15906250925) (lf 15906250925)) (node (lf 16040714443) (lf 8855446079352376918102) (lf 16040714443) (lf 16040714443)) (node (lf 8855504637150434525356) (lf 8559982881516640485388) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295670933) (lf 1026919677798285323) (lf 14295670933) (lf 14295670933)) (node (lf 9002857885867424645268) (lf 819754096684089396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999917878962176198) (lf 1130514566271811592) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8523800663) (lf 8560262109091584475156) (lf 8523800663) (lf 8523800663))) (node (node (lf 121506840682637) (lf 1035951066443415563) (lf 121506840682637) (lf 121506840682637)) (node (lf 96114251527134608588390430) (lf 8043744286519220420662) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832738461) (lf 1103483074916057126) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 7969903251635556663322) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3260743) (lf 8781650069469870669862) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 9150638988642703196188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1777801) (lf 1053965465221333056) (lf 1777801) (lf 1777801)) (node (lf 9076843046387410583718) (lf 7010555456314998652936) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723245044590002182) (lf 3187075) (lf 8781695136252470034526) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 1117019159478976552) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069697327248) (lf 1026940570264436826) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 132507192090831) (lf 8560036924712169029644) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14564139169) (lf 100064618856502) (lf 14564139169) (lf 14564139169)) (node (lf 9076653869361651925158) (lf 8043744285419708792884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 137998641578004) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905775456441) (lf 972868784883023894) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375596059) (lf 128651317035019) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 9150666024534118629430) (lf 1597507) (lf 1597507)) (node (lf 122610245099679) (lf 1130514569493037112) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227927) (lf 8560145022098342395936) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000375941) (lf 3178841) (lf 8191246178216592326704) (lf 10000375941)) (node (lf 31339370061861) (lf 98964502642728) (lf 31339370061861) (lf 31339370061861)) (node (lf 1053955576194228418) (lf 131949851967552) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 13282196226605860028456) (lf 8560181037701221892104) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 10805715085) (lf 98965106622504) (lf 10805715085) (lf 10805715085)) (node (lf 11879678096) (lf 954857684640202796) (lf 11879678096) (lf 11879678096)) (node (lf 14698569923) (lf 1053965466563592288) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074417) (lf 8191327223218675843084) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120407194837147) (lf 131950455947328) (lf 120407194837147) (lf 120407194837147)) (node (lf 11511056563710617616424) (lf 1035926878798266420) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1843417) (lf 138003205521430) (lf 1843417) (lf 1843417)) (node (lf 1810621) (lf 1071961172301299734) (lf 1810621) (lf 1810621))) (node (node (lf 87046201075363972919820304) (lf 8412490002516081475612) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 8265096210403906191418) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 1130525565817438282) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277089) (lf 7231916400593078714404) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1188959098322862084) (lf 3514795) (lf 8191246182614638837816) (lf 1188959098322862084)) (node (lf 15772115107) (lf 123151745286184) (lf 15772115107) (lf 15772115107)) (node (lf 14832738445) (lf 8486511196778003169364) (lf 14832738445) (lf 14832738445)) (node (lf 1630363545429098570) (lf 7305577262904345001996) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013756563) (lf 131948911853579) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 8412724198492798189612) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 1117019159881777254) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023651) (lf 6494001592850987663380) (lf 2023651) (lf 2023651))) (node (node (lf 15944730714125) (lf 1117009264881107028) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 837769594705231926) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 1130534358689366042) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 7969732114849716273178) (lf 3162371) (lf 3162371))) (node (node (lf 1368227) (lf 8264979100320919928860) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 1080966173606936634) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442787) (lf 747672307484508168) (lf 15772442787) (lf 15772442787)) (node (lf 3244337) (lf 8560289139485441769508) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548875) (lf 3522875) (lf 7969849215037097885734) (lf 548875)) (node (lf 1026919682631049378) (lf 8412679153700431380508) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13356277897) (lf 1053959967663112256) (lf 13356277897) (lf 13356277897)) (node (lf 61029808136231) (lf 8560027915313891016712) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918828892453732493) (lf 3162479) (lf 8781695118660283990078) (lf 918828892453732493)) (node (lf 12684992653) (lf 1008926169741606952) (lf 12684992653) (lf 12684992653)) (node (lf 1695949) (lf 1026938371241181270) (lf 1695949) (lf 1695949)) (node (lf 62129856929871) (lf 7969714092754625363980) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10256777031044682629126) (lf 1080962874132037643) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 31339772698647) (lf 963869282075672628) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951430) (lf 1130484879725854732) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986667575) (lf 855771894291628054) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117288054694580748428) (lf 123154363039840) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819316894) (lf 8265123229802647207990) (lf 12819316894) (lf 12819316894)) (node (lf 69825498701915) (lf 1130514568285077542) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260685) (lf 6125057710773940551712) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3195211) (lf 7969822198936891752496) (lf 1089541)) (node (lf 1035927981061849222) (lf 94562295316520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50032947060803) (lf 1035953265466703936) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129454243941) (lf 8560081958509419560968) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1302663) (lf 85770966990876) (lf 1302663) (lf 1302663)) (node (lf 62126769446959) (lf 1117024657037197352) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933443) (lf 8855491117547673960538) (lf 5704933443) (lf 5704933443)) (node (lf 131957436268774) (lf 8560081960708442816524) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 118759605141652) (lf 1080966172666970123) (lf 118759605141652) (lf 118759605141652)) (node (lf 1107989974220161190) (lf 9150548929844295155764) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136904298930391) (lf 1130507970007253012) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521802424) (lf 891809487940616214) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805829787) (lf 131949851967499) (lf 10805829787) (lf 10805829787)) (node (lf 5570650179) (lf 954865381221597242) (lf 5570650179) (lf 5570650179)) (node (lf 1008928926708908190) (lf 1130512370872401982) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162395) (lf 8560262115688654241824) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221666949) (lf 3342681) (lf 8191327243009885143088) (lf 13221666949)) (node (lf 57728185999397) (lf 963870381587218472) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679437) (lf 9150611993433217990732) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 8560262102494514708488) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11879456905) (lf 9060220968) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 1053936877918748716) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 8855473108646722584676) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177905) (lf 747678904554274836) (lf 16175177905) (lf 16175177905))) (node (node (lf 102815008776339) (lf 9060728896) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622837) (lf 1116991672091082804) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 1130491477735243802) (lf 52232909840411) (lf 52232909840411)) (node (lf 8523604031) (lf 999907975236206614) (lf 8523604031) (lf 8523604031))) (node (node (lf 15100813471) (lf 8412526031313100505116) (lf 15100813471) (lf 15100813471)) (node (lf 11953940561512599404548) (lf 8265123232001670463546) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1859683) (lf 1130534363252768862) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 8191147092427720228900) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122437) (lf 3457381) (lf 8560199078488010473528) (lf 1122437)) (node (lf 128655344107682) (lf 136347495432232) (lf 128655344107682) (lf 128655344107682)) (node (lf 5302214727) (lf 8486529211176512684116) (lf 5302214727) (lf 5302214727)) (node (lf 15772442827) (lf 8559955859918876213260) (lf 15772442827) (lf 15772442827))) (node (node (lf 46732801187861) (lf 810742494416699403) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387139475112869924) (lf 9150620983040286703660) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48934106587207) (lf 1117024657439916144) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056403) (lf 8560036929110215540756) (lf 2056403) (lf 2056403))) (node (node (lf 1279038238836817932) (lf 1035945571099918422) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12684992669) (lf 981884780365217846) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029609626) (lf 1130507970812559392) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 7969741122048971030554) (lf 3227907) (lf 3227907))) (node (node (lf 1859747) (lf 963856087936139292) (lf 1859747) (lf 1859747)) (node (lf 12027664488512300269574) (lf 1035940071326974016) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1603338648727339076) (lf 999873890375352328) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391797) (lf 7305703377987562766374) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 7305793449980110340134) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8412724189696705167388) (lf 1368103) (lf 1368103)) (node (lf 15638143175) (lf 1008926169741606976) (lf 15638143175) (lf 15638143175)) (node (lf 128108608413863) (lf 7010510420318724866056) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385041) (lf 3342703) (lf 8191327255104513048646) (lf 385041)) (node (lf 130304007577765) (lf 1035951066443415592) (lf 130304007577765) (lf 130304007577765)) (node (lf 1843405) (lf 9150666042126304673878) (lf 1843405) (lf 1843405)) (node (lf 61030076833871) (lf 7969732107153134878732) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10805747849) (lf 954863185621057590) (lf 10805747849) (lf 10805747849)) (node (lf 93696104730989123407855654) (lf 1035926877187342388) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 1130493675819008012) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 792723697592205334) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414157133615890572) (lf 1080989262411497483) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738356228129) (lf 981884782781349942) (lf 35738356228129) (lf 35738356228129)) (node (lf 69825364451407) (lf 1130534359494672422) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244303) (lf 6789149504627947126816) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3539277) (lf 7305766433879904206896) (lf 4630585349)) (node (lf 22542605918217) (lf 1035922479140667432) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 125352782102592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454243881) (lf 7969822176946659196936) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1187857) (lf 1026906483658555403) (lf 1187857) (lf 1187857)) (node (lf 62126769446953) (lf 8264952087519248678956) (lf 62126769446953) (lf 62126769446953)) (node (lf 6107586579) (lf 8486529217773582450784) (lf 6107586579) (lf 6107586579)) (node (lf 131407344877774) (lf 7969849200743446724620) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1269787) (lf 116557292929088) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 9150566944242804670516) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885015) (lf 137999446966294) (lf 16711885015) (lf 16711885015)) (node (lf 2056411) (lf 855785088431357974) (lf 2056411) (lf 2056411))) (node (node (lf 14966579355) (lf 810733698323644444) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 1026922976333267002) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 1130531062570352702) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375389) (lf 6789149506826970382372) (lf 3375389) (lf 3375389)))) (node (node (node (lf 188423) (lf 3490139) (lf 8781695110963702595632) (lf 188423)) (node (lf 57727649128457) (lf 1116992771199516712) (lf 57727649128457) (lf 57727649128457)) (node (lf 1495237412451287052) (lf 1053954471447314508) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175145189) (lf 5682263784414951669772) (lf 16175145189) (lf 16175145189))) (node (node (lf 1450129) (lf 116557292929064) (lf 1450129) (lf 1450129)) (node (lf 12282405043) (lf 8265060173910305767468) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 1053967665586847844) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 811059) (lf 7010456383720266088468) (lf 811059) (lf 811059))) (node (node (lf 837756402579759250) (lf 1080976068271767563) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1414164371814629402) (lf 7896044233139708969014) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558295504352788506) (lf 1130504671874973722) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1040481) (lf 999917870841004054) (lf 1040481) (lf 1040481))) (node (node (lf 1008894837821505680) (lf 819740898383806492) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15369543875) (lf 8486511182484352008250) (lf 15369543875) (lf 15369543875)) (node (lf 15504023779) (lf 6493884492663606050824) (lf 15504023779) (lf 15504023779)) (node (lf 3457321) (lf 8560118002699601379364) (lf 3457321) (lf 3457321)))) (node (node (node (lf 614411) (lf 3408231) (lf 8191237178713918963774) (lf 614411)) (node (lf 1351106279510409228) (lf 112158642372648) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 1080980467258097748) (lf 7449731143) (lf 7449731143)) (node (lf 15906726093) (lf 6051225687487578062860) (lf 15906726093) (lf 15906726093))) (node (node (lf 14295408787) (lf 1026915279751708683) (lf 14295408787) (lf 14295408787)) (node (lf 1387139475112755220) (lf 1116987274044571692) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48934106488855) (lf 1130488177992351752) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 8560081965106489327636) (lf 1728691) (lf 1728691))) (node (node (lf 103914386186389) (lf 117656200593419) (lf 103914386186389) (lf 103914386186389)) (node (lf 69823350956091) (lf 1053942375476887606) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853205) (lf 1130494776941264932) (lf 14832853205) (lf 14832853205)) (node (lf 3293443) (lf 8560117997202043240474) (lf 3293443) (lf 3293443))) (node (node (lf 55528357437477) (lf 1035913683047809052) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 112158642372672) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603338648727093284) (lf 6051252706886319079432) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3522869) (lf 8781442903887011250214) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 7969903258232626429990) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 1008892086894460956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613961) (lf 1117012562409111616) (lf 1613961) (lf 1613961)) (node (lf 131407143297191) (lf 8191102041038283653128) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647179) (lf 3424627) (lf 8781650087062056714310) (lf 647179)) (node (lf 3288719399) (lf 1080989262411497512) (lf 3288719399) (lf 3288719399)) (node (lf 15101173905) (lf 8486511200076538052698) (lf 15101173905) (lf 15101173905)) (node (lf 110621361578709332567834670) (lf 7010510422517748121612) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14563844233) (lf 1008906378532012043) (lf 14563844233) (lf 14563844233)) (node (lf 135802102669479) (lf 98964502741044) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900407449987498068) (lf 1130512367516958732) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2039929) (lf 828753594659684374) (lf 2039929) (lf 2039929))) (node (node (lf 4228128799) (lf 1117019160485757030) (lf 4228128799) (lf 4228128799)) (node (lf 35737953509409) (lf 1026920779055136822) (lf 35737953509409) (lf 35737953509409)) (node (lf 105785658223678075989245982) (lf 1130525564072607792) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195157) (lf 7010555469509138186272) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 8560145030894435418160) (lf 4630683653)) (node (lf 57727649128487) (lf 954862082686615592) (lf 57727649128487) (lf 57727649128487)) (node (lf 129207314784459) (lf 1080992560946430016) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500738601) (lf 7969849198544423469064) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731785) (lf 1080949679992307723) (lf 2214731785) (lf 2214731785)) (node (lf 91882494582086001678942224) (lf 819749698637578284) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916691) (lf 8855473106447699329120) (lf 14295916691) (lf 14295916691)) (node (lf 7584161841) (lf 7969903243938975268876) (lf 7584161841) (lf 7584161841))) (node (node (lf 85232590831888008332066826) (lf 123154362794048) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35737953542185) (lf 8855446060660679245876) (lf 35737953542185) (lf 35737953542185)) (node (lf 16711885013) (lf 138001057775638) (lf 16711885013) (lf 16711885013)) (node (lf 2056381) (lf 891817184522125334) (lf 2056381) (lf 2056381))) (node (node (lf 35736342749213) (lf 1026906483658653724) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235342531) (lf 1116994970222854202) (lf 15235342531) (lf 15235342531)) (node (lf 15101321437) (lf 1130525565549002822) (lf 15101321437) (lf 15101321437)) (node (lf 3522845) (lf 8191102056431446442020) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1368199) (lf 3277151) (lf 8191210153817619808312) (lf 1368199)) (node (lf 89464347826474012186542088) (lf 102263037575208) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 13758980237) (lf 8486466160781729382484) (lf 13758980237) (lf 13758980237)) (node (lf 1925227) (lf 6493920523659648335884) (lf 1925227) (lf 1925227))) (node (node (lf 1812127763) (lf 125353386082344) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 8265105209906579554348) (lf 12550856883) (lf 12550856883)) (node (lf 119311307415701) (lf 9150639029324633423974) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056437) (lf 7969714097152671875092) (lf 2056437) (lf 2056437))) (node (node (lf 981886983952621714) (lf 1035944471588290644) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685107355) (lf 8486340043499488362550) (lf 12685107355) (lf 12685107355)) (node (lf 121510733439179) (lf 1130514567479771162) (lf 121510733439179) (lf 121510733439179)) (node (lf 991297) (lf 7010483408616565243930) (lf 991297) (lf 991297))) (node (node (lf 11208532131) (lf 8633895967397272535068) (lf 11208532131) (lf 11208532131)) (node (lf 15369674949) (lf 8855473085556978401338) (lf 15369674949) (lf 15369674949)) (node (lf 15772475619) (lf 6124985639985762959368) (lf 15772475619) (lf 15772475619)) (node (lf 3457325) (lf 8560181053094384680996) (lf 3457325) (lf 3457325)))) (node (node (node (lf 81000833945388945089052676) (lf 3211625) (lf 8560181067388035842110) (lf 81000833945388945089052676)) (node (lf 1351106279510409228) (lf 1035944469373550632) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1827023) (lf 9150566962934502342742) (lf 1827023) (lf 1827023)) (node (lf 16175177901) (lf 7231817308207136849932) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147990677) (lf 837768490630152203) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424759972) (lf 8264961099116549947444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 1130500272620437512) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007253) (lf 8560145015501272629268) (lf 2007253) (lf 2007253))) (node (node (lf 88521223348365) (lf 119855828156506) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576148527) (lf 918834387998048310) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 1130514568150859812) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 8191210137324945391642) (lf 3211529) (lf 3211529))) (node (node (lf 99517413499043) (lf 85770363207708) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430101703) (lf 1053958868151468096) (lf 14430101703) (lf 14430101703)) (node (lf 9003074085041039229092) (lf 8560009900915381501960) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473719) (lf 7453313359374526644262) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 7231979452087373643814) (lf 548869)) (node (lf 125905692565637) (lf 954848891365916700) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630405) (lf 1008923970718318656) (lf 1630405) (lf 1630405)) (node (lf 61029942616135) (lf 7453223270889304653832) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 774704907479523460) (lf 3457387) (lf 8560262132181328658494) (lf 774704907479523460)) (node (lf 12684992677) (lf 1080981565829988392) (lf 12684992677) (lf 12684992677)) (node (lf 14966972615) (lf 9150593984532266614870) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 8781343810401557757964) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626117) (lf 1035926879402246196) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 837768491032854580) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101266) (lf 1130525561388253192) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 8523800631) (lf 855768595756695574) (lf 8523800631) (lf 8523800631))) (node (node (lf 103914386137229) (lf 1080987064931844192) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911309471) (lf 8412679167994082541622) (lf 105015911309471) (lf 105015911309471)) (node (lf 8265136760400524181660) (lf 1130504672680280102) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3178765) (lf 8191327230915257237530) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3293511) (lf 8781695105466144456742) (lf 1597587)) (node (lf 127005875298467) (lf 1053928083168247836) (lf 127005875298467) (lf 127005875298467)) (node (lf 1908873) (lf 1080987063388209216) (lf 1908873) (lf 1908873)) (node (lf 9076870068535266164902) (lf 7305703361494888349704) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187975) (lf 3219847) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 126452293746728) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 8634112174264247173210) (lf 1728595) (lf 1728595)) (node (lf 132507192058063) (lf 8781397853597086302220) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14564139145) (lf 100064014286859) (lf 14564139145) (lf 14564139145)) (node (lf 1107989974287311026) (lf 8265105214304626065460) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14564384981) (lf 1130488178797658132) (lf 14564384981) (lf 14564384981)) (node (lf 136904835801273) (lf 999890383049900054) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228112407) (lf 1117024658043895920) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 1080963974583681078) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708973774) (lf 1130525564609478712) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277079) (lf 7969885240535582031904) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3211609) (lf 8560181059691454447664) (lf 11074117765)) (node (lf 26940786647049) (lf 837769590141796392) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053962173398221003) (lf 136347898544192) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 132506789404901) (lf 7969903241739952013320) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11879456909) (lf 98959536488459) (lf 11879456909) (lf 11879456909)) (node (lf 16107577516) (lf 963864884029161516) (lf 16107577516) (lf 16107577516)) (node (lf 14698569875) (lf 9150666047623862812768) (lf 14698569875) (lf 14698569875)) (node (lf 16175194289) (lf 8560262104693537964044) (lf 16175194289) (lf 16175194289))) (node (node (lf 102814874558611) (lf 131948912050187) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639157) (lf 9150639001836842729524) (lf 12416639157) (lf 12416639157)) (node (lf 16711950553) (lf 138003608223766) (lf 16711950553) (lf 16711950553)) (node (lf 1126034063100707004) (lf 999906875724562454) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10625756967207516225552) (lf 8486276978811053899804) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 954865384040333370) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101304993) (lf 1130531063375659082) (lf 15101304993) (lf 15101304993)) (node (lf 3359011) (lf 7305703376888051138596) (lf 3359011) (lf 3359011)))) (node (node (node (lf 9740061023700435124228) (lf 3375461) (lf 8560181064089500958776) (lf 9740061023700435124228)) (node (lf 12483657890) (lf 125351036977192) (lf 12483657890) (lf 12483657890)) (node (lf 15906480269) (lf 8855446078252865290324) (lf 15906480269) (lf 15906480269)) (node (lf 15906726091) (lf 7453151215494289850380) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161240211) (lf 136348502523944) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 1008900882987483180) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002017000365523092) (lf 9150666053121420951658) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023635) (lf 6789149498030877360148) (lf 2023635) (lf 2023635))) (node (node (lf 18143888187405) (lf 116557293273172) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107357) (lf 918834384642506806) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 1130493677161185312) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 6789149501329412243482) (lf 3187075) (lf 3187075))) (node (node (lf 12013854883) (lf 8633913981795782049820) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1116994970625966138) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 792708304429301768) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260721) (lf 8781695104366632828964) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286739) (lf 3244351) (lf 8191210143922015158310) (lf 286739)) (node (lf 1026915284114751620) (lf 963856090620674076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1777863) (lf 1080981565829988416) (lf 1777863) (lf 1777863)) (node (lf 108203214782563847118798886) (lf 8781388844198808289288) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918828892453707908) (lf 3244399) (lf 8191246189211708604484) (lf 918828892453707908)) (node (lf 15906218125) (lf 1117012562409111592) (lf 15906218125) (lf 15906218125)) (node (lf 15101190349) (lf 9150621006130030886998) (lf 15101190349) (lf 15101190349)) (node (lf 62129856929839) (lf 8560009903114404757516) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10256777044238822162438) (lf 98964502642699) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 30239992635415) (lf 981883680853590068) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 137998104707084) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 891800691847462934) (lf 16712130791) (lf 16712130791))) (node (node (lf 8117414157133615939732) (lf 123153758814219) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819284126) (lf 8486484158687564480566) (lf 12819284126) (lf 12819284126)) (node (lf 53332690001999) (lf 1130522264866586662) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293453) (lf 6493992592248802672672) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3375437) (lf 8560118009296671146032) (lf 872488965)) (node (lf 1035927981061849222) (lf 963864884028997672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829040083011) (lf 1053967664244621376) (lf 58829040083011) (lf 58829040083011)) (node (lf 66527500755045) (lf 8781442887394336833544) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695879) (lf 810733698323546123) (lf 1695879) (lf 1695879)) (node (lf 35737416605737) (lf 131949851967528) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704933395) (lf 1053962168028708954) (lf 5704933395) (lf 5704933395)) (node (lf 1080995317913796814) (lf 7969822179145682452492) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 118759605043336) (lf 102263037575179) (lf 118759605043336) (lf 118759605043336)) (node (lf 1515577) (lf 963869284760207412) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 1103489670777962516) (lf 15101272279) (lf 15101272279)) (node (lf 9187586568371679461560) (lf 972874282441244694) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12819112095) (lf 136348502573176) (lf 12819112095) (lf 12819112095)) (node (lf 6644392003) (lf 963872580610555962) (lf 6644392003) (lf 6644392003)) (node (lf 1008928926440472734) (lf 1130514569895690302) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195163) (lf 8560289137286418513952) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 8560262124484747264048) (lf 13221798021)) (node (lf 57727112224777) (lf 981884780365135912) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 1026932873683042380) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145191) (lf 8560289124092278980616) (lf 16175145191) (lf 16175145191))) (node (node (lf 1187977) (lf 4295294987) (lf 1187977) (lf 1187977)) (node (lf 3691421747) (lf 1080958476085624876) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 9150621013826612281444) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175145137) (lf 792714901499068436) (lf 16175145137) (lf 16175145137))) (node (node (lf 120407194820755) (lf 8456241163) (lf 120407194820755) (lf 120407194820755)) (node (lf 136351858475188) (lf 837769590544482358) (lf 136351858475188) (lf 136351858475188)) (node (lf 1558297154224275530) (lf 1130493676758532122) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 69826438225983) (lf 1044943972181000214) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15100813469) (lf 8633886960198017777692) (lf 15100813469) (lf 15100813469)) (node (lf 11953940565910645915652) (lf 8486484160886587736122) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6913040483) (lf 1130534363923857512) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 8560081973902582349860) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187977) (lf 3506533) (lf 8191327247407931654200) (lf 1187977)) (node (lf 15704998050) (lf 8456241192) (lf 15704998050) (lf 15704998050)) (node (lf 6375989323) (lf 1026937271729553492) (lf 6375989323) (lf 6375989323)) (node (lf 9224444023324234498250) (lf 8781316788803793485836) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 10182981046450943836164) (lf 94562295316491) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387139475112869908) (lf 1035922480751755308) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48934106587159) (lf 1130480481410842632) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056371) (lf 7010555462912068419604) (lf 2056371) (lf 2056371))) (node (node (lf 88521223397525) (lf 1080981567373705302) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 1008906378532094006) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 1130514567882424352) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3252619) (lf 7010555466210603302938) (lf 3252619) (lf 3252619))) (node (node (lf 1351717) (lf 981870486714056732) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 1053954470104891456) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603338648727339044) (lf 7010456377123196321800) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424565) (lf 7453277330577507614758) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 7969885243834116915238) (lf 1106053)) (node (lf 30239321546787) (lf 8486511165991677591580) (lf 30239321546787) (lf 30239321546787)) (node (lf 15637995657) (lf 1026940568519524416) (lf 15637995657) (lf 15637995657)) (node (lf 131407143526567) (lf 7305658325498614562824) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647185) (lf 3482023) (lf 8560262136579375169606) (lf 647185)) (node (lf 103915728511117) (lf 1117015860944044072) (lf 103915728511117) (lf 103915728511117)) (node (lf 1974477) (lf 1080981566769725526) (lf 1974477) (lf 1974477)) (node (lf 61030076833839) (lf 8560027917512914272268) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12416458901) (lf 954863182198259723) (lf 12416458901) (lf 12416458901)) (node (lf 93696104703966975552176150) (lf 1053941275965259828) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526963769429) (lf 1130494775330652172) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781943) (lf 891802890870751254) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302559) (lf 125352782102539) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 9150593966940080570422) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364418639) (lf 1130507971886301232) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260687) (lf 7010510433512864399392) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 7453340386469849055280) (lf 1409392645)) (node (lf 57727112241189) (lf 94566456066088) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291179273090748661770) (lf 1053968763756265536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500754985) (lf 8191183105831576469512) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1140957193) (lf 1035913685262712860) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446929) (lf 810742499382820908) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430150867) (lf 8634103170363527299168) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 8560145011103226118156) (lf 1974385) (lf 1974385))) (node (node (lf 50029725442067) (lf 116553870213131) (lf 50029725442067) (lf 50029725442067)) (node (lf 35737953558569) (lf 981883683269722164) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272277) (lf 137999715434518) (lf 15101272277) (lf 15101272277)) (node (lf 2056379) (lf 972878680487821334) (lf 2056379) (lf 2056379))) (node (node (lf 14966841503) (lf 85766202261532) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 1035930175722225722) (lf 15235326147) (lf 15235326147)) (node (lf 6510338081) (lf 1130534361105285182) (lf 6510338081) (lf 6510338081)) (node (lf 3440925) (lf 7305658340891777351716) (lf 3440925) (lf 3440925)))) (node (node (node (lf 319495) (lf 3539291) (lf 7305766438277950718008) (lf 319495)) (node (lf 57728185999369) (lf 100064014286888) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980293) (lf 1080976069211586636) (lf 13758980293) (lf 13758980293)) (node (lf 16712016101) (lf 5903624713299868942348) (lf 16712016101) (lf 16712016101))) (node (node (lf 1204243) (lf 117656804573224) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 918828890439909420) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522401300) (lf 9150666049822886068324) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 679987) (lf 7969687075554907602964) (lf 679987) (lf 679987))) (node (node (lf 981871590655615122) (lf 112158642372619) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 172627486793754) (lf 8043618185729653817398) (lf 172627486793754) (lf 172627486793754)) (node (lf 122610379350227) (lf 1130507970409906202) (lf 122610379350227) (lf 122610379350227)) (node (lf 1040449) (lf 1044953867785797654) (lf 1040449) (lf 1040449))) (node (node (lf 1335331) (lf 8043600157037493141532) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 9150593969139103825978) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772459235) (lf 7453115184498247565320) (lf 15772459235) (lf 15772459235)) (node (lf 3522857) (lf 8560145024297365651492) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1155085) (lf 3457383) (lf 8560172060188781084734) (lf 1155085)) (node (lf 1351106279510409228) (lf 963886874261880872) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449862223) (lf 1117009264277127252) (lf 7449862223) (lf 7449862223)) (node (lf 15906726061) (lf 6125012663782550487052) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516339626131) (lf 1053936877918584843) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 819754092523339828) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 1130491476527284232) (lf 47834326425623) (lf 47834326425623)) (node (lf 9224480056518695862450) (lf 8191183112428646236180) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506572230805) (lf 1035947770123173978) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356211759) (lf 1080963973643763766) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853197) (lf 1130500274499485732) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 7231979445490303877146) (lf 3318163) (lf 3318163))) (node (node (lf 29139809902597) (lf 1053928081825726492) (lf 29139809902597) (lf 29139809902597)) (node (lf 13893165251) (lf 963886874261880896) (lf 13893165251) (lf 13893165251)) (node (lf 128108474179749) (lf 6125039683181291503624) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359031) (lf 7010591501604692099110) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 8191327237512327004198) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 9150611967044938924060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564237449) (lf 119855223881792) (lf 14564237449) (lf 14564237449)) (node (lf 9076870068535266394310) (lf 8560036922513145774088) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385055) (lf 3539315) (lf 8191327257303536304202) (lf 385055)) (node (lf 4228259887) (lf 1117018059967332392) (lf 4228259887) (lf 4228259887)) (node (lf 1974497) (lf 9150593986731289870426) (lf 1974497) (lf 1974497)) (node (lf 110620845065368920025317422) (lf 7453232280287582666764) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14564139157) (lf 1035927978913873974) (lf 14564139157) (lf 14564139157)) (node (lf 105015642841255) (lf 7896161325630509187124) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549304248486510676) (lf 1130514566540247052) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8121032793) (lf 855775192826560534) (lf 8121032793) (lf 8121032793))) (node (node (lf 6375612447) (lf 126452897923174) (lf 6375612447) (lf 6375612447)) (node (lf 4362543137) (lf 1035927978309894198) (lf 4362543137) (lf 4362543137)) (node (lf 123710025195735) (lf 1130531061630828592) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227925) (lf 8560081971703559094304) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 8781505959779352690736) (lf 9463472261)) (node (lf 31338833174537) (lf 963869282075574312) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410416439491) (lf 1117021358502264896) (lf 120410416439491) (lf 120410416439491)) (node (lf 66528037642281) (lf 8191210127429340741640) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473609) (lf 85770362912779) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491191824) (lf 837764092986343468) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698602707) (lf 9150621011627589025888) (lf 14698602707) (lf 14698602707)) (node (lf 16175194349) (lf 8191264172823892541452) (lf 16175194349) (lf 16175194349))) (node (node (lf 85232590957989897410068490) (lf 123151745286155) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 66524816023605) (lf 9150593965840568942644) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777877) (lf 138001460477974) (lf 1777877) (lf 1777877)) (node (lf 2007277) (lf 972881979022753814) (lf 2007277) (lf 2007277))) (node (node (lf 53330676293661) (lf 85770363011100) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 102263037624378) (lf 14161633475) (lf 14161633475)) (node (lf 15101321433) (lf 1130531063107223622) (lf 15101321433) (lf 15101321433)) (node (lf 3178785) (lf 8560036937906308562980) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1630343) (lf 3318163) (lf 8560145035292481929272) (lf 1630343)) (node (lf 12550774947) (lf 116553870213160) (lf 12550774947) (lf 12550774947)) (node (lf 121509793849541) (lf 8855401042256591503444) (lf 121509793849541) (lf 121509793849541)) (node (lf 1630363545429098570) (lf 6789068428839538032652) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10403094675) (lf 125351036780555) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 8855401020266358947884) (lf 12282388643) (lf 12282388643)) (node (lf 121510330671253) (lf 1053968765098475622) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007251) (lf 8560009907512451268628) (lf 2007251) (lf 2007251))) (node (node (lf 1286173) (lf 1053958868151468043) (lf 1286173) (lf 1286173)) (node (lf 12819325083) (lf 8633913996089433210934) (lf 12819325083) (lf 12819325083)) (node (lf 121510733373595) (lf 1130522264061280282) (lf 121510733373595) (lf 121510733373595)) (node (lf 925793) (lf 7969714100451206758426) (lf 925793) (lf 925793))) (node (node (lf 1351843) (lf 9150404801462079504412) (lf 1351843) (lf 1351843)) (node (lf 14295801989) (lf 1035930177333149754) (lf 14295801989) (lf 14295801989)) (node (lf 15504007363) (lf 6493920521460625080328) (lf 15504007363) (lf 15504007363)) (node (lf 3506477) (lf 8191264186018032074788) (lf 3506477) (lf 3506477)))) (node (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 8781541996272953114686) (lf 81000834017446539126980612)) (node (lf 11879686309) (lf 1117009263874179112) (lf 11879686309) (lf 11879686309)) (node (lf 1958095) (lf 8412724221582542372950) (lf 1958095) (lf 1958095)) (node (lf 15906676941) (lf 7305604284502109274124) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295474325) (lf 98960341893131) (lf 14295474325) (lf 14295474325)) (node (lf 9002857885867424759956) (lf 8486322028001467220020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631495) (lf 1130504670667014152) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007221) (lf 7969885233938512265236) (lf 2007221) (lf 2007221))) (node (node (lf 103914654638229) (lf 119855223881739) (lf 103914654638229) (lf 103914654638229)) (node (lf 69823216705591) (lf 8265096208204882935862) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101304989) (lf 1130531060825522212) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 8560145018799807512602) (lf 3227913) (lf 3227913))) (node (node (lf 125905692565667) (lf 7896125283639350624284) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503909063) (lf 1080980466318344256) (lf 15503909063) (lf 15503909063)) (node (lf 9003056068993060733092) (lf 6125057697579801018376) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522871) (lf 7969822193439333613606) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p31576 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x59c0b18d269a5334a46a681651a2547ae39b834b071547a623c844aa3cf0b448e551bfa37e34cc0cc8d34a3cb042c06e80d91a4d478e02b87970f9a029434d8224a2e31cdc8b851c3a38600bc03151e18e6a1ccc22391c3089a00bc03e51df91421f2a8eec0bf017633ba8edc231047633e28e8c7c3232f22843bf516780ae08ec8b3516da2e6465c8e687351a7245b40cd81a923a235a28cbc7370e6601cc6a881b3232d473606091cd1ad145b68b98d39238e015489991d505421cdc8b651d9884e364a8ebc15f0381475639a873308e211d48e9cd8d21d2362a8e8d0c11b21473e02a80a522fe044a8e6c0bf024233ea8e3c0d701ba471a8e5c2ed22160d528e4c8ab100536fe304860d1b7d471e8a68d50a38b02c41c851c38e6a1ccc874844708ba34728e0c0c1017e33da61bc733186e46043488c40a37f066c0d08d4c8fdb1fb417651bd9b1a18346dd51bb914e1e22897d12f057946e639a87331aa2357430690e91ab546de2f7913f8db244fc43351b5808e021a8d9c307072145f68be87caa36306640b180a500fa46be3c888a50f0d46b605d82730579467601f80868eef11e48ce476788e211d46dd43458f921f3c3b387770ef6209c1a251ab8f2a02923b7c0a50f221e543b3876f0ef6208c1a2c34500cd46a605283ef0f2a469e4508822a34b0a2413551a38f9e217c41351a180ae01646c5519f83ae09ba8cec7350e6644f28cdc7370dde1b8c194838aa3330eac27c83f4a32f447c8cac02504dd464e8b48d6aa3231cd4399847108ea463e6cd90e91b3146368ae91368ee701543b9518b80c6000c085517ba2f602928c4c0550215461e23c80b2a30b45fc05247738ee602928c1c8a10f4946063998c45187a1a4c61c517f8f4a45f645087948ee71dcc3cb517b8f320afc3f4c7770fd120066aa825119e90d1600383ee85d701541758345021620048bcc8a50f411dae02a876aa2ef015401980bd225b018c052912d0ef545b605287950ede1e948b6838aa2eb017418d8228a2e71cdc399915ea2671cdc399913322bf07941375133a2e636046ca9133046a08dc68484271b9d44ce39b9133032e0e32899d1372266457c1418da08ee71dcc3d3810aa2bf45cc6c08d9503b21cdc399826f004a45346b2807322be45d4060914f1ae5457e39b873304de00848af846b225202cc0db8dcca2eb0a7402b8737014a1e543b7838b0f960c1c10e5173a2660a2489b5171860e0e2a8b7c22922db0c1c0855145a28a1f228b5c1a1021545a60b89154a2cf00c40315165914a1f228b1c8a70f5d44ce691913722ba453c6b980b9226601c413887370e6a1ccc13f826f1b0200940148039229a35940b1807b0f0e1d9c3d6838d016206dc2258dcd1a9637248b0c0dd0a9a04f28aec73d0e721cdc399915ca2bf1cdc054838ca2bb0a6c8adc1df04dd207e452881ea2b3229c3c951578f7e070a8aac7370e6a05628a9c0a9058945463b3877b00c5453e39b81af07191dae06e80a50f221e4c3ca87670ed61dbc3df87af0f4a070c09e858b021945360d9911ea2971e9c44887cca293042c03191478f424516452877aa287229c3ce51418d9e0b2289fc8ab113144f622e8446a2771ddc3e751398f9e02943bb8798a26f1cdc399826a8427073c2d6420d841a006c10951358e6e0e32899c19b1a9544c615c912f814a1f8c896c8a50f2144ae0228086a2531cd4399847308de37048748dc8a24f1cdc0548390a24b01740ee8228a24701740ee822aa2430074014820aa23f1cdc39a815ca23b121c2d847ff8dfa0f642c084e08ef31de43ff510ba216200a0f4c6fd0a521cb20f3c1e703d21bda88dc6f90a7a19443945119827205a288bc8a90fd9445637f82d505fd444e0f0802a95d30ad4574511186ce03f488747f791561fda887c6f905ae0d3417f510d8dfa12dc295858301fe138a885c8ab0fd5442625584d2a20f0b3c10d8314913b227436c483b914620ea427c84f11561ed287cd0f915d61d4c24f8ae8a20b2154432880aa20722ac42751018df2193439450ff81a20b1287ec6f90cb21ca287dc73706c20b8c13450f995ca1d5457550f78f6e1fbe45187eea1eb009401385e6a1e71bec2fd874109c143c63838379062943be25484d0a1db077c13450eb83be0a1c133450b8772142a874c4810772112a873c2bd21cb1f2445287e2a1c702a405585aca1c3209486fc8910f4d43761b182d705f9078e057802a83c307840f186f6a1b7017c394870f0e22101286cc48b0165435e37286f10a0d435623e81b10b51434e387872e90b3229442c50d1814e02b40ea50cf95a20d945de47318a861cc2866c6f90e61432e399873717c5432606882caa18f03cc0fe802a8a17120422145058a161b9c28245c78b8e1d1a862c5bd0e8d430e682854d1a0d42fe20385048b570ecc85f45a78b5602c42d350c18362170c23e85aca17f115c85ec479088508261048201005542ee2c2836d0e8d42e62c28746a16f07941334869915221a285ac57d0e8d42ce30e822ea163124425080b2a15f039c0ab4c678de21b9c114862498bf317c63385131909317e28a851718bd1a3e25d84bd00551a36346868f014942b6169837106a508be0f2822ea157162c258854ea15342a419c834314a2145452650a9a1520cec5b5851516dd42a6530851514c9429e10d833704b5) (ReplayFast.packedGroup 6 0x351c92081b31a7e0a8c0d68d35017a065c0299245014a1e4c45387690f2222943bd8787026a2cac05487350e6e018c10b842f02b6057c03d8271058910be0d68d3501621cd4399802701ae037c22580151a4a350c217816700f92cee0da8d47248206cc69f82a3035a34d405e819700a649140528791114a1dec8ff8d250062018c11a8d37167646d2922c071248748e468752418e6a1ccc23784731a8643a46a051e1835a06cc02987350e661cdc18892011ada02f4031877b0efa229445387910f421e248f0809b053a365c89b923904de09c468d802500f6057c0ad51e1836606b46b680bd036a36cc0cb80530e6a1ccc8f08d2d01b2043427c8dad21d236bc03a846f014947860d981ad1ada02f40da8db3032e02c402987350e6e47fc06f8d1b02b601c40af80a508de11cc8f08daea47f365c1888d3a96772cec69b515ba3061ec28acc015014a45643b44d778e661cdc8ad8d76a45f077c917523d8d8a4322414c813105148ee36282caa4731ccc39b828304d548de399846b23aa365436286b0a35f46bc0525235808e0a24919c1df0415481e05e80b71ad2481c68b523181b234e28f2c7350e6e479408580d702b548be399873704fe09b28e8d1d1038145d60ee9174a45b014c05b807b00ca48ae8cb878aa407037408551f98962162c2a851ef8b1632ea8e5c73703660e323f6c8a90fd92ee613891369657200459591cb17712cae3a888011656472e0d6911f15e300946934acd95e21d5c5664d278e662ff639b826e962f2d243ab8b1696572ee4401880100c22cac1a587330eae30fa5dcc80310020184595834b0e66480a595c6ef0dc604a48f78326900b22a44024a6980a602f40cd81c10216273e8c187c290032cac6a989cf1a4e29a45dc8117022a20025dccb2b1aa6273c693880314d21ccc6a68bb917fa33d408d811d1aaa34cc129839d1ac6472c6064bfd94d2200c4e78d2716562ee46a68d530e66094412a823b1aaa358c6a8811f063634cc6ab91cb072e30325dccd53060e13ac69991bf00aa04443d088a50ef62ee467a8251048e095411d8d551a9e358c6a88347009607741088bfd0bee00d46ac4bb99aa6046c8b991f89657273c69388030dde1b8c595811b023a2ee419352298b4e12442d84b2b965633d25dccd5f0e761b8c39987370dda453c6a6838d036e34cc6b085070b962ee2595cb2b1ac6489e06a92258d9e0b2a90acd4f018e0a4c16251cb9abe13d42088d5a9657273c6938a6904ae093c1218d551a9e354417c804b03ba09fc10549cf90060c1c53480eb1656273c0908d3319ea0154018914f1aae069c8f287a1114a1dec5fe8d5301a20b2c1628065016e344414986cf1a9e093c6b14bfd817e01924e7c9cf1aa61cf439d80eb031e2cac401834b17fa34a4063828305892ff639989e793ee1d7451249cf8e7a1cec075818f1a9a200c5958347065e29a4399873717fa273c4fb89e7072e479c6ab8231063635425fecd4d0e7603ac4018b2b068e29a436e87330dda472c2718bfd072e355c18d8d510256481611e84271ac52ff65fe8b16a39703ac6948d4d0182200c5958347060e29a439981271a6646fc67a805523ca091c11d87a11a9e35444528047063607743f18d5704160a7c1cb8271057e2cce3a98c40965703ac4018a690e7a1cec3998d5516560cf41a08b332396063c61f89f70a822ff60768bfca36b031c14991b4a3971bbc371914f064d2cce36e86e30e661cb461f4b2b81d61bbc39e86dd05fe1ccc5958b470ea22d22595c7350e662ccc5a486dd0dc61cb429a85471656169c2c98d60a1971fc43eac8970fa9320e00c803f032a056a5dcc4f30b6a320a401c8032422487a5d0cd4b17131b1c3584b75883a04aa59dc73d0e7602a40d692250589200e39987371006432c3ab8bb890071ccc59d880316e92cee40187330e6e0b4c5c48ba103de0e2c59d832f240a472c58b520596761ccc1a692049677355c39e86dd0e6a1bbc39b8da31676485417f5225852606525d0c73d0dba1bbc5d083030e6a1cdc1c58d57242b03cc07e815a97432e244018a690dba1bac39c87330e6e2cec1c58b171b4635e41a781f9185e17f4329875318792cee53486dd0dc61ccc197833b06662d1c39685470eaa2cea5c4c8030e663102401ca690dba1bac39c87330e6e0e2c5c48da317420b4c1aa880311561fac3ae9215069a1d5c5a482ed03de07e466a85fd0ca6484a90ac7330eae33aa5d1c76319892e86399921497131cdc1c586dd0e6a1b8c399832f06860cdc5d08ba317221cb429a85471712169c2c98db294d31ccc5348aaaa4471e640524a698eae29a241cc8a91071488616882eea42f0b441aa52118e661cdc90b92112195487e3998737242e2ee290ec05724371ccc39b9219a33e087290bc733242e0dc41bf8c40a42f1ccc5d1837516e948563ab8ba2a4271d84674521186f22d7a907c2d105d948366d784711b6d482e0d98390a41300d40335207835a45a2902c751187d480e620875d19d547fe39a873723fd480639a8737005e00c468d8d2d23ff037c0b9815aa3fb0b4c1bf8354a3f71ccc23f86c30d611e763ce88a70ef947e66a882391aa9430e8618cf4a3ef11fc35a51f588fe02ca8f9c48b0b59474e239846f23a547c61238d74a3df037c8a651ed815244aa694cd2923da34340b08d10a3db)) (q (ReplayFast.packedGroup 6 0x954035877b0efe229445087a10f8604343d781c69a57014c03547af8e6a162c2c88a90844345c410b81971afe1ebc1104be39aee354a3b2c053046a00cc031437d823e02f410b819700a60df43b28d7f17c6355c6cb80dd240629a43d0815f02c6229468d877b00ca46d40198d7897c7065c1be87651afe047c05e82a32292090c5f187af042e02a46a991411ac52f8e3b2819706fa02f41519149046a35fc08f81bb042e1cf439d87af1aa6353c149819117c51ebe06e8a6902be2f8a3b2c37d042e047c05e8d511b1203743d78a691a56345a1bec1bb042e06e408f80bd0eca35446c487af1a2e0df4695c15f02c234ac8f6827100a648e41448d831aea0a7c12380330572018c3bbd1970fc90df63d78d17042e354408f80bd032e014c399873703821ddc3e2837d11221f9c137826b2472077c1388d831aea091c15c47af842e3544039811f017a065c399873702c607043e288910f1a09ac138802f00f51dde06e80730f5e04ea08fc7370eee0c1c1c5811f0ecb0c448e99231042e355c06e8073037606e405e81970162014c39a873323c601943bd88a50eca1e8400a810d074a13ac22585a71b5e16cc91b51e3815200b401780351a36478c6d55237842e355c03980bd032e014c032877b0efe229445087650f8600540e183a91b5602a40b081631a5a346c02291e388c602228e9c0bd032e057c8f181c30f8622843bf91d2a3c706ec10b8737060e0e2c1888d5701ba06e40cb80530e6a16cc2d384eb021a1e84452877b23a71cf439d81bb042e064439b8307071602f4029806b047648e491f47af8e6a1ec43d788a1114e1e943e0810d038613ac2d985a6823f1cdc3bb8307071602f40dd8217032e014c39e873b1aa2362403980dd06160dc41bc8d8723a6057c0c7813b01fe047c3d887af178e363c45088a70f4a1f0408685110385474e10b8d5101521cdc4f4816102c606fc6958d1717b2011424a80888eef02f410b81970152014c3bb8be31aa201cc90187a10f4e229444887870ef61e5c8e980a5246e35d40198063048e360c162923904e2478c68b5237817a02a4029923700c600b40178d170512021a91bc2171aa201cc05e80a90556360c8da82c51a2e09c4903c02f23c5474e05887350dde1bac371873323aa474c6ca8d910d6a06dc1968d8924960e5c90884331b06363491b90e90c492f8e10b81971afe2f8c110cd53044235de9178d4e844302f410b81970162014c399823503b245248c582a510be35943e7822097c7065c6bf9207017a014c90187a1114a1dec5f18d191aee00bc11a80629aff02f411d829d22912f8e029819724061e9c44887cd0f4222943bd80bd01621ccc5f1914900c60a940028033242a088611086050d692f8e05e80a900a608d412182cb24622f8c15292150d8a48bc6bf52318e661cdc8cf51e382c601ea5f1c79700e6065c05287cd01621cd43998737044a181435a92150d2a478c6578be30272289a90ad22f1b011dde3bb873d0e7606ec10b8191240f014c0cb920724061e84452877b246208d411d9214a46302f40cb80532292018c14e8033242b48e46bb5207817a085c0cb920722920a7491c8d52a40f085c11d8235242a354a8f0c05300c91dde39e873b0376085c0c8815f017a065c0298d5100e6037490187a70f4a224445087970f6204ec09e91e10eee36328f0c073032e1bbc371854d1b2206dc1968d8924220dcc21980a4842f065c05887350dde1b8c3998737036606d40d6821723c2493c8b9832d240e36246c88d69249a44dc1378271004a00a40ad844b02be363403a9231072e492c6c192492472224468b878d00f548c69269207038229a43e29231112234ac3c691ff00f6345a92acb891b6d494e3b181c2a49f085c0da924f22e63642928c61d0d69493e10b81ad0366065c05880530e6a1ccc39b9173240e36246b491d3249a44dc1378271004a00a40ef815b089635d40af8d8d00ea493c453878900f6345c91c8d83072e0a7c1239130a49f1e4c3e080a506ee0702926c02f0062345c8ff8d2aa48b014c01a8064a3a71cd439991d2a4330e5c16051e1842e45cc69c442f81521d3c35086b70595085e0d681b50366065c029821723c234d469f8d47017a0a8c920842f248a02943ca88a10f96486c11a9201a45e34da217c1b323c234fc15181ad1a6a02f410b86ef0dc6085419680531a7608ec1cb8913085d47860d6806123c2480405e91c11ad548068f09201047608d46bb5201842e065c90082a32293014c8c5885f0f9e087400780052291478610b819700a61ccc39b91e124020a8c926918b10be1f3c90c518b80a61e0c3d4918aa49b06b405e80b71a2748e4689512988ee44a28bed17d0445491e5c48d72a403085c0d986ef0dc6085419681ad036a065c02987350e6e48046b68db3017a018c3bd877f0f02229445088910f421f0c924810b02222e5406b8591248d2cee59d8db4a3c302a4165823504864782925c7350e6e2e541ba8b56a4931f143d3819700a61cd439b810b0222035c2c5924782b6057c0e151e1a45e1b3c6bf4d25a45e359a10bc1b3042e0c448f0823b046a365c9178d78967702a49124217835a06cc02987371a6a34fc05e82a3042e48fc11d8397085e24a41bf894e885f06b469a81b31a7e0e5c0da8d472482065c5dc9130842f2cec687802f036a) (ReplayFast.packedGroup 6 0x126405951c781560b2a899c7350e6644ca89cc7330e6a047c899c47901aa44e42254db7a26636da8e1c11f0e661cdc05a826f0042461a10bc7330e6a085c39b826f005247a268fc02f00fd085e6e5854d1b9244a40d28073042e02fc05b8d9b2472347a10bc0530e661cdc8b9826f1b1a077c1528d7d014a08d40198216a283047c39991408f3302fc2368798a2a31f8c8a84d19817e02dc68c516d817e11cc3058798a2a30e6416051418d621b1c6b8c7330e6e09bc010873d0e721ccc39b826b04de02cc0ef8d709b971ccc39b90e51b9544e601180b2a1cb00841374dcb823e1cf439c87330e6e09ac13781df08fe1ac405986c71ae3032414d4d258e6e1ccc13780290e6a12142254d1b88fe1bac371873322e630de35886b50d8618925f1cd4b01ba014c275810c9743373427c8d4a97131d8c60f4b3b9a8e15346a148a99a9611c46a1476d91421db2407c05302191f3e05880a90e6a1ccc22380891a3e153469047c989d6037408643a3874636cc0d78d708f671ccc928411fa2e6047a3ccc2550edf014c3b7478f8066091c031477fa1d237123b3c7671b8211b46e446958f220292346c00500cd10568748dac875b0eb415282a71b110eb66ca82a31b6d085e8a88790823f0eb408f8217032e014c39987371a6634e46a3807324624904137802903be34dc11a868d1a960a9420a8775017e02dc9218d3a882b02c405686e30dda181430686091a82352420284150a0d1a3608f82171a660eb46a380b10e661cdc1378d3903be34dc11a9241246201cc0cb80530d6a1ac430286950eea0a743464775a272087a34ac0bf0d1b1b1c69d43ad823e34e41d6823b046a480469d43ad823e34e40db8d3f036234d437786e3065a02c439983ad072e48445e98d3b174248c410b8d3300e60a8c05e81970162014c34687cf10be1e643c180a5086611d48e18d428d1b0a8c39b821d06e20de452e43ad823e34e491882171a6601cc0db8d3f054606c469a80bd0dde1b8c19681970162014c39a8733075a087c302868d0d6a34ec6a5860d1a8243a46a18471014a1e4445287870efd1a3691882171a6601cc69a80bd1a7e065c029921f075e352c34a8774875b014c08f81b71a7e085c6998d39036234d405e83ad00e60a8c37786e3065a065c05887330f9e1f2442f88a50f321f8c3c7923f0582487c35b868d0d62352a3c7c11f0f9e217c3c7877f842e34cc03981b11a6a02f4399873704d648e413892071a1d0eb603982a3032e02c439a87330e6e486c3e787c910be22943cc87e3014a09bc135802904e2112c15c8d431a7611c45d043139b3a48e4690430f832e1f3c3e5885f11421ea44078113070a164c1be411f823e2e2418783130dde1b8c1b7832d05460c441d691fb0efd1e9e138826a8eff0a8c10b819701621ccc8b8921d0f921f2c45288a10fc6203c1c2874f1aca1ac435b877f1aa602fc16043ad842e08ec11a8be3046a08ec69283110362372c1d6837d16f604e42c689d503962dba1d6c7350e6e45045ab431397120eb43d3823b04860c4a3d3c217075a355c08f8b8924620e8c8b6830f00a647b43d98db70f4e48fc05f83ae8f4f02c439986b10d6a1cd437586e30d8a1e9c31247b3842e355c0399231032e014c15284770eea48fc3d9821f0f9e217c3cc80a5016e205691c8d1a8f671cd4399860d1b5a1e9e8748daf0a9a298a3bac2a500a602fc05287910f2a229445087e30f960b0410f86b70d12181461b43af853a02c439986b50d62181435b821f21ca0b021d6c11f1712085c8a78d4d238e4892187c11f042e1e9c1d1830f1aae453c6a643a3836206dc6b6430f8f4e2e2408f830f047608d41218313229e3492189cb3b1b2d0c3e08f87a722da2e240588733244a47b4187829d054a495491f430fa3da0c34189830f2462037402983ad043e1f3c42f8827075e36bc237854d07450ebe05887350e6643a42258dad074a13e423983f4875b02c439986050d6a36dc304860d1b6a10446d643a380e6065c02987990eea1ecc052813d017e057c8f183a3002a20541d683af113722a444d86d8a3db48c40cb8053246e47b410e523781621ccc14e82a524aa365a912cb89023e02c43998737229e0e2c18391fb053a0a949238d6aa3f7014c0cb921b23db1f3c42f87a9240545b66d9914f1ae11e9e5c4811f042e1bbc371836f06220cb48b691710f4e372c8e9c73714ae291e1ba8a469b9702a411d82431b3a48946e547a786220a8c0cb80530362480c3d388910f9a486c8e3c23b046a34966928d6aa2e335840d88d4ca2db0c44925836f042e1b8c39b86ed0b1206e48b6917106ea16342c98b5916aa466e2e48506a2e3085c8b884f30b16357c2e48b98a2e3162437186ed1716141c207850ca2db0dbc10b85890372492c8a08375027207244f051418e6e2d942c681cd16b12e2608f821701621cd437786e30e661cdc6a88d69229e06c41968d891b222e245e9854d1b1a35de225802904dd2f4e39a873724960dc41bc8bd29713047c6b481b11b22453c6c486ef0dc60cb410b8d5101621cd4399873704de00a42258d8d0a9a0df639a873716da307c1bf8bb0823f0df48b8811e8eff02c4110c7331711047e3bf811f06fa08848e382171aa229a40b187afa472345a3bfc37d036e047c1108d91238e02f40cb80531b06466c8b691fb1b26))) (q (q (ReplayFast.packedGroup 6 0x68c09b87391b06273c6ce874f1046104436848238e6a1ccc65786eb0dc632c434484110c4232aa1ccc2171b2e068c039805312fa368415380a50f2a2284411813722e63684454847d073125f610b847f12f92f3e39a8733231d2e460398053014a1e5445087cb026e08ec898821d060e2f4a4e7c11f0e6a16c427591fa92fb047c6b848a987ce1b8c37586290e6a365c6c18da11b3a1f263a7860d19551dfe39a8733196232b43498ca8842f45cc10b459d939e071a20ac1a3034a36ca035c0530ef601aa10bc11f0e6e0e3410b4313a2fa029210bc137023e1cd4399821701aa0c4c2358221241a167420a4313842e01cc08f80530e6a0c4c6d9921b08fa066411085b1075a13ac0528795114234fc3d291408627085c06a8137023e069418982210b3a36b4346c05f016516766db8d890e6a1bac37183e70c1a18a44bb80b28627085c6c4807300a611e423d847f1b5e36b41d68db7075618348d44217826e047c39a86ef0dc61ccc0d1821708d60c4c2d68d210b661a342ce90e9065a22a45e9877f23aa0c445ca869917211dfe39a8be321821e846b988a52421167639a846b023e16b4399859c8d1b1cd4235811f0b5a1ccc1f3859d8d1a1d9a189c46b0e6a1ccc18991291b9a11d4238877f1b790c4e2358220842f068c03980530b3a11f469083ad014a1e5445088230f4a085c1cc87c90b3a11f40d1807300a6047c09b8d21075a02943c888a50f7e1cd42d685b30b6213ac37786e3062643041968d3517a6071a10bc735023e16c42758053042e2f8a2cec137023e1cd42ce8221179e36446ca874f01aa25f40594bcf834601cc029859d04420eb40528bcf00be047c68a4bcf826e047c39a86eb0dc61ccc3148dbd23da18344bb8ca719561a2c90e8ca88b3b11fc1d6859d08f635ea2cec1a300e6014c05287971122217409b87350dd61b8c1f38629179e36446ca874f0b3a32ac27886071b1e108c6c94bcf834601cc02980a50f2a22843e581370e6a1ccc39b92370c1a2f3c655837f233e089291bc1a300e6014c8f680a4905b2084453882c9b7b1cd437586e30e6636f46e086290e9e32ac657897d0d124874658522980a6019e0528791114a1dec03380050ee94876399873704d636ee16180b28b3b1d3c2ce4d7b826e1cd46de8d8b1b821d3c9178d7b046a2a4210bc3e707da0fcc1d283ab240e46f46e44137823e1cdc10b81371b7602f41c6921a9b7745cc6dd52118f7e071a8a0c0dd101d36ee89a8dbb0d0e484409b87350e6636b490e90e9241936ee09b8db71b764502912c52f0a1148761d682170e6a047c6dd85b109d604dc03980531a7e03740d0917f814a45fc0864065814a1e443ca88a511421dec4118065000e0fb290dc735243530de1f38c36a43743046b64c378dd61b8c3998c36a4230f9c10b811f1b76484290ac0d523c5484639a85ad0b621b8c37685bf0a110e6623a83e70e6a047c2d884eb00a60e641d283ab240e46f41f952078e6a1ccc225439988ea0e6209bc217026e02f405f80b71a2646928f1c05d0165469639a90c11ad5344e39a90c11a25348e91c8d228d8b1bac37187330d892f8e39a811f234a2f8c2d84313834601cc18951a5890e122c6e04dbb88fa085a362c6b10d6a1b143124137842e04dc39a87330906047c2d6868d892a111a09bc1a3042e047c39a91e3234a04dc3b3847100be45cc45490c123aa0c446b78d7f1a3a366a09bd173026d0e6608f80530e6a36ea09bd1a5054e068c10b81370d1a085c0d182a700e6014c052879511421e941cc87c9823e014c39a8d8b090e34e43e485b087330a9c0298399014947ee029923f022234ea1ccc11f0e661cdc13582710732121c6b843998f2222943f182a71b3208ec1cc82b88d1b0a9c03981a300a602943ca88a10f961e44452877b07ce47ec6c691bd1b3608ec346821ea3f701cc02980a5085a1e3c6c14dbb8b6213ac1f6478f8f2222943bd80530e661cdc13781df0f1e35d2216c3ab00a602943ca88a11046047c39a91fa826f01cc02980a5042e047c3998737245e48e4135826f04e200840eb81371a3a10b46dd4d1d890e345606a80b2885b1e4c45387690f2222943c3807300a635ec68e8033085904de0398053014a1e4c45387690f2222943c38d15006648046c68d17075604da900c0530c1a08d43ba4d158f26229c3b48791114a1e1c03980531afa34541d5802f026f04dc03d51fb8c1a0fd42759228a34b085c8f1836f0e6a1bbc37187330e6e37248b98d95234a10cc1968d4b2182484406e83111ae62d7c09c8a68a34b45cc6ca836f075a068c0398053014a1e44452877b23da368411d80530e661cdc033802f0066348c8d28d80a3db1e44452877b22e636543b29214a3c7047c2458d211ae1470e11d91518622452289cc29f0546360a690c48b04410c4e06e8311239d085e6e582171b9a1ccc39a831321d236f423a807322e63644152860d227244d46d981a31a4144e68e183129a4345cc6c887330e6a43a46de91390ede08ec6ce4313842e348405f80b70625348610b8dc51a4236cc89ac11f226934868b982171b22372c6e6847100e6068c02982a7014a34846ce823b0d760a9c0528791114a4542690c793114e1da43c888a50f0e085c03980530e661cdc91c826b04de348413881d7005e10b668f807b085a04de09b80148933) (ReplayFast.packedGroup 6 0x276a5c2c0d11a0633bc67b860d02c6276a3e4c6e30dd618a4068873d0e761cd439b8d091b2a352c6e084270622373c3058b5d171e04e491c819113b5084e37786e3065a0af405886c50f92109c10947cb865a350c1888b5d173e0dd45b942bd8e661cdc137802116561cdc399826f0042034415e8cf5019a02cc1108d651aa2355c37786eb0dc618a46ad860d065a34cc1888b9f0e9e11f46b042bd8e6e1ccc137802116561f2c40a922f1af200e46c48057044248346db8daf00e60eb439b873304de075c6d683ab0c1a34fc06e81a1002a1da44538793104202948cc80b905791f2e39b873304de00843e58b2b81aa274e23d80b28f971cdc399826f0042273c37786e3065a088437586290f9636346a18dc9237a32b46e247cb8e6e1ccc13780210442274c37184270dde0cb4109c2130f961052109c6e30dd618a439a82131b2a362c6c88d930a9a181c5c742138dda1b8c286873504262e3c5c28dbf17423702109c54d1b9a36fc10949d38f92273e06a88a988fa02ca3e4c6e30dd618a4068873519f6342468190c30f92341a3b6c76d0f15208e8d7807e8f97153459d83111b211ece4e9837913c510b63a78b9484271d2c5cf41379a720c2469e411f9b1a0c246d240d1a26a04dc08f87350e661cdc1098d5702ba009c653821301a20e668b98d888627014c05280530f2a22843d2916e81a3084c69f80d10352066c15ed21b1b65034606882131b2e04dc69f8d570e6a1cdc08f815d01be34b468c91670ef622943d08791053a01d406b8053014a0434235846f09d616c46d94213a2e61ccc39a821321d20af445484831a410af606891390e661cd410990e908560af45e78d8b017e363a15ec0d104261ccc39a811f0e6e0af40ae802723d10af689c8d25085604dc0298d651aa635448dc8475017e08ec91483450016087a109d173085a1ecc068811f0e6a0eb41899155057a069c0ce88a91a8234d42438212857b03443d9842d075a0c4c68c82bd1a462f3a15ec7b3075a034418986ef0dc60cb409b8b2b057a0e6423784710866273a15ed13704e201d439a8737023e057406b915502be346402980a50f221e5445288a10f0e1dec3d28d1310460af4926807b1a2e018c14491f0857b01d402980a50f2a22843e58791114a1f8c3c38271026e2cac11d82bd22621a245e98775044610c400281d9062201fc69b82891a1d208e0298d3b195e360a189c1371aca354c6ae8d5100ea11c418981a71a650c4e11d80bf026e2cac02987330e6e02943ca88a10f9634cc1888313043a1a240eb8822885b45cc2164af1872e0702216c7b3075a034421687350e6e047c553caf102b910b61f386e30dd618a43b381370e6a35946ae8d511a3a183403a81371aa608ec05f842d1ac21d3c55347b3826e047c39a873708fe30dc6be805d0f66356c8aa815d0166037c6b14d7d81a211fc6be811f22aa1cd439b815d003e037c08f8d630165363e8e18d409ac71cf439d8d629afb44e409b8d531aa202fc11d8d331af7069c8a84c3788fe047c39e873b0e6a1cdc61b915502ba007c06f80b31ac7034c06481949a4736348e18d429a43047c39a86e30dda069c0ce88a91a6a16c42d685c10a11346608f80bd017e464c68c4c3788fe034409b87350e66354c6ae829f00ea30dc35a86050c26358c3cc8d1d833a22a48608d4c994f47a46d740d1994e45cc6908137023e1cd439987371a460344874844b1ab6009c0ae40d19a4608841d68d21023e034409b8b2b023e014c6ad8d651aa2357402f807508e248bc91c921d1a3a353c68888a91ac2076411a80b70e9e1dd43448aae9a47348439a811f1a4616c42d683e70dc61bb49124d238442348408f80d10dc61bac1f38629026e047c6b28d511ac203543a7860d133e02ca068c73d0e761cd439b80d09a4345cc09b847d023e1cd439987371a4225dc23d8d5a9a43047c89988a904420eb408f87350e661cdc4bb846b026e1ccc39b8d651aa2357403a922f247209bc6a78d1103ae02dc9004d1380a6352c6ca8caf8622042a656c74f06222e7a068d15502ba007c06f80b3018e03440ca4ca9903e1dea110c47f0441329e09b811f0e6a1ccc39b8d5712ef46540ae48a9834e06ac6a34217a45e35f209bd135026e085c05f8dcb017a1cd44bb91a51b2e36846ce91730e9e360c4548d9919522a424bbc217016e20548b98217016e1ebc05e8d131b96348c08f8137194e25dc6de805f1a2925de39a86eb0dc60f9c306862912ee3452653c1371b961bac371847b0c5235ec30687350e66329c655868b09261dfa654c217017e090c2088d9e97c7458c4104b918dde1b8c196841486fb0e5c1be49cf8e6a36dc6e69173218236546b9823b072e298a1ccd1911b41085e1cc8217023e25f62358d70873344d41cc478f88fe1ac21ccd173073110565e9837c87332e4420a807300a625f41d680a50f2222943bd83990f1e273a5c8c6e312fa1bac1f38629075a10541cc813700e6014c39a87330e6e1e3c6c48db70476183465387751956075c345882384da09c4897478f92fa10540398053075a02941cc878f12fa10541d683990e661cdc137882304d5273e6d68d890476101c9048daa882b068c0cc921b0829208e0eb827117210e6689a821700e6014c6cb81a312fa368415380a50f2a22843d283991b3245cc23d8d971b42)) (q (ReplayFast.packedGroup 6 0x18941a78303072a02c40da86b50b961b4425284690f22021489b4791851246721cac6dd0e7a1ebc08d86ef024e1b8c20a8135100610cc2138729069e0c0c39c86eb072a10742fd83a1227201d43e481a70e761cd439b915502ba042c0ca8025014a083c04282eb062247346c1410b87421cd439b915502ba057c06b81a70f221e5445288a10f7e1e9408583111b0635a48e68af08f9334d469d819d01820e5c0528791114a1efc0e381c11a8a16d40af8d47036a45523d7c415026a200c219807522720e8406887350e6e33ec67e91c119e633dc18881a7072e02943c88795114a22843df87a50f4e33c406f91d702b51e9e06c810a823f45cc08f4797a3fe1dfe212812c8d57109c30f4699836a273a08fc2130e6a1cdc08f81ad154d0bae3558414826f1a6409b411f8426047c0688d011ada362469f86ef0dc60cb439e873b0dba1cd439987370dda48e41378025223e056c0da81951b66046c08e8da31b621cb42e58507061a42a42da8b96842f085c20a422181b20baa08fc2130dde1b8c1968221019a04d4401873d0e761cd43998737247209bc012815b032a046c20a82cb084e125c08f442d81be00aa1cac0410e7a1cec39a87371905047e08f821788620e5434c842c823f363408f82171b8d1aae218842c8d330c2c1888d86885b10b45b343959a7234d469e839506122d9a1d0c05500ae34e2110c1351006034439a87330e6e33ec6828cf719e6015c1518075033a0c441108d0908e244dc917923904de09c467c8cef004a02e401c8823223e10c40da8b950e9e341a109d17304250df6650875718290c960ee820e861f033416542bd87fe1422109c73506fa43041be830f042635846a98d511aae1bbc37186ed07420c946aa82bd07260c245bd85930b1a2dac8cd8b6e874303440908cf486fb0c3c6a880571aba01d41098d572272354c40087330e6e35340ce839701820df46b28471014a1e4445287e3074244c490c82710d1209b40eb877486fb355c6a888010dde1b8c34c843306f91a6603a86ab0d6e1a62355c0c1033a015c1cb87330e6e1e9a34cc7330f1d0e86068920519e90c3e1098735061e36bc1d090c10d56034468084131a350e86187821301a234046b68699084e36dc6cb86eb0dc61ce436886211b6a1ae41d091808d5703446808db30a9a109c6db8d970dd61b8c39c86d10c4236d435c877e8d330344680869909161cd437186ed0d56104c21285090b4d1a6623f81b91ae10c3e39a869921820c3a3b6cbbb188a0dfc5bb46c596c20dd45d3442d8d8a0dd45be430f8d320c3c10980d10dde1b8c2168d051b3637246e2874f02420c946d2811f07262dea216c699061e084c06886ef0dc610b43b687971a0e364409083251b4e0e4c18487ae885b0344684842d1b991a6618782132272068c03986ef0dc61ccc39b87c91b1a366c6e48d6f00ae0e5c060832d1a86487c1888b7b0d321a2c3d3c7a722f51f26109830f0dde1b8c3998737065a09ac8c682890f9235a46b58d731a6a359c188823123a61eba3e4c2710dde1b8c19684152272068c03987c9072e030490f84330f96205469c80550d7645ea40ad21f00ae45ec898868b04622dec1888d368f9736546c08057046244c23e4c6ef0dc60cb46c18da1247e0e6c3d7c74b16f50ebe3aa89fc861f084c39e87390e661cdc135826f0042077c14d83af018a47d410987330e6e09bc0ef83af03ae44e437786eb0dc602c435a86b1065a18143e587af0362034467d90c31a0e476c679805717a6087c06e8311061d0ebe10987330e6e09bc0ef81d70dd61b8c3e480b10d6a1ac43e587af01a233ec67b91c123b6015c1cb83ae8f97034437586e30f5e33f23e4c7390e7a1ccc39b826b04de077c14d802104e225f489c81a300e61f2c3e480d119f633dc8e091db00ae0e5c89847cb81a233f43e4c0c323e91ebe32784130c491e5e2a68b908d571bac37187330826109c24f86aa8edb034467e842d1b391d9e3cb80a486fb0cb41be46ab8c4a1aaa216c54d02420af637786e3064a1052109c0d10dde1b8c39987370dda0af40cb82131aae357467a8d5100ea015c15182211aca48bc91c826b08e2353c688827100720eb441180b922e235342c4874f02460cb46998d5f0a0e0c442798b8a875b034467a844f083a3562109c3ad01a234042098212875b084c06883ad082634121d6c221075a084c15e873d0e761bbc371832d085a06c491792390322104c03980d10e6a1ccc67d8cf31a1233dc67c8cef00ae0c44238803902c602e44ee91b10862275a216c6ef0dc60cb411082130826034439a8cfb19e634248618d07062210b210bc217046e474c52446c58e6a1ccc39b8b5f16ae10c45a8421380e60af40cb80b123421b143b383ad042636bc6c48db71b5a48c41d5860d1a7e037440a922f1af200e400a8769114e1e4c41080a5233202e41d142138dc60af405886c50dd618a43778737042636346e491bd0f95084e15e80b10d8a0eb437186eb0c521d9c8d08073032e1cf439d86ef0e661cdc196821303621f24917923904d609bc0c8827103ae276c5c28d8b1a7235a43d78d75075603740b18039017200543b6807a970b03441888cf31a8234d469b8d0f084e183405c8d49046e1dd24edc0d113b62e146c58cfb0c0e47625c2c9db170a109c6df49db8e6a1cdc5ae8b8f0272) (q (ReplayFast.packedGroup 6 0x33ee0b181c099f3478467bd22b00f933d601791e099e7175c2fd4cf181aa0b22366c6cd0e8d33be36382ca995f170c0ea4cad836e4362653c527096e1ffa641c3a707d91a9635280b298bb46ec3e04c37853a182435c869e982b047c09e4bd385a20d4a5e7c76303812ee675c860b1d812e8692981c0972304348a58224971f043400ad0df00291b26364874688cb061c3a34189819206242328088970b1be43a34b7d853a182435c90e7043d2d7e27c811296af1a548ab4b3b899e03ba595c10d22b604f2553c3b10741293e3b887ea949711ec1d049e788fa0e824eec4890165276e0e089d78f86465c8f0497d86a20e22455d1971a55229e06484630115229686f88a38f0247821dbc183030a1d1a1dac3b7076a1bda450c063228e200a44fc7f70fd50cae8c1880286470c8c374832a913b468c1f7431380ba0c4a217c477085d1dae0d2876a8eeb015c3ba479980ea1e6244cc29d22d90d1602c8344912f066c8bb48958202431a449c29f243122462379198911b01c491648878df2436a3d3c19b0f4d220e02f8b2a901f066c4074881833635fa43fc0711a3d1cc637c873080c7014c031406980a601a209dc0730275087602b821c80ff01c403f413d80e604f209fc073027d0fc602c83f087df01641f7407b80e201ea21bc075086d0fb602c83ec87eb01641fa43f380b20fca112c0570449087e02b821e8447015c111411380aa044a086c0550219043e02a810e82230154088443580ea10d203ec07100f9105637c841490d7228c44e47fb91461fea432c8a310d5212645088488f3f22843cf4695914a1a52415c8a51119205e452882a901b205c40647f5902e1fd23f0c8170fc11f5e40b87d68f7b205c3de486390ca218a42ac86510a920fe432883e9067219441947bb90ca1eea43bc897110d21ce44b887690db225c436477191561dc20edc8ab03b52186455888290bf22ac43948139026225242ec8131101213640988609097204c426481d90262072411c85f1125206e42f887e902b224442e48119122212a3e2c8910f891da645387688f8f229c40d46d9913e1b623b8c8990db1076e3e381da802b1dc400a47698ed200523cbc0bd00a61e5a401c0dd100301548b5479583321e523f1c70f223507a638881e88fbb0d8c88747cf8df2434a2fec6fb0bf90c0637f830086071bfc18147cb80ba42ca114c05d045108b602e822c8457017411543618e6e0d82394c6f90e51138e37e84e28ad71cd42b5456d8e6a15b22b7c7350add15a639a85688bf71bec2fd46038df6180a2ffc6fb0bfd180637d860089d31bf427444e58dfa1392270c6fd09c1139e37e84e68cdf1ccc33742ff8dfe0bfa182c6ff06090bf637f82fc8e571be4395472f8df21cba396c6f90e5915c639a8570810310ac04047c98e1e44023d7c6ff21b908be02e822e8f5b034468347a581a234123d0c0d119fd1e5e8e880628f2b01cc06d816102751e4e2f1802a8f2319d43a3478984f61cf63f886ed912e1f7236ec0bf22cd10ce23385c6831b19fc3a3418b831a1d140c544158a621c443944405853e03041cb82b8875b068c02b831124050e8e2e190d48743017c20242178476085a1ccd18b05d7217c4084217817e4522109c30d2291020605291cb014a1cdc040838a821703446798cff061a33ea040c6e30dde0ca418380a5229e01d439e873b0e661cdc1c691bf036e042c040922f247244dc0c88271042647ac08d8d2913cd020608580a50e6e0e340db914f237e0e8403a836f0e7a1cec9179239226e349c0c882710036084c36e811b23ca34a43d087a5114a22843c387b1010235348b083a2810309c403a82171a220eb4040421780ea037409e87cf0862020605c80808427034467a8cf7218633e467780dd0072058c05c807b027a1e1c08fc8a50f59042e0528737071a06dc6998b3b229e34d439e873b0e6a48e40c88d0f02c627bc3ab8a12814b45cc37786e302160c9c08f80a51a86366c6d78da5072610546c640a5a2e602946c4810b014a368c08f8d970472084c09a8d3f061a03446808735042e06b48b486ef0dc60c9c40186dd149e10c452540a58426042c10b81ad0dde1b8c19380a50e6a1cdc0ae8137803e1e22052c213026a1bbc371810b064e200c08f8217014a06b48b4873b0e7204dc21982ea842f047c08582170dde1b8c1938d3f1ada368c6cb839d0732105618682391491085e109811f0216105437681350dde1b8c193880322e6085a3c4c02504511bb6109810b0f2e1b7639d87390867107423444158dde1b8c19380d11a0233f46798cff07260c2c5249173047233ea1cac071017609cc01c807a8217047c10980d1021604846828d01014b01d40d6915502de057c8b480d10e6a33f467991dd19de33c414f8055034e00dc5dc807b0f12229c3c980a508de4304683410ba2e603440858d3f1a02046c09386dd0e761bb42718db11a5a36240688d010dd61b8c20e8427082636ac6da8dad0c4a1424267860b09ea3172085c6ef0dc60cb408f80d10e761b74376810b1a0a36346cd8d6f1a86046c18883971a62049c2718dc316d2133c20e8db88217084c37786e3065a047c20a9139026a200c1d0807508661ebc09387c9034e0e5405480b5021602921cac213023e1bbc371832d0e7a1ebc08d81270e761b7437587390e66107421384130e52) (ReplayFast.packedGroup 6 0x15243b2805d203e3d5471b8ded12da02b41a587ff11920c441c790848fff090c11d90a3244e41323b2c5491c6e25b4721834d00be3d3402e8f271bda02bc05387651eb6182c12188d911c214443e4870f0c4a235425286f10ffd1d9602f8f4d00ba3c9c05780a7002e008432b841b0cb2489c1088f47094a3cc478c8035074e113405f823b0eca23643be85110f8e0f2a4c1c91b1306086c46c4e4380ba017c71b84f5203215246f6896d015a0d2c72188c906220e3c83d4e4380ba017c80c82430476426c91390449bdb017c02d8e4b1bda13d47214d118c4a34443134e378a92017c282921892db152402f805d00b64294282896d1c9638dc6f68e1d1c860c3427a891920cb1c4c396496d8a9225b43965025a03e13d4793496d8a92429483290cd0e1e017c28280af00ba196491586b3047e407c80c8f27204a13d44b689730d2225ba915c659244b23a43a988e2a0cb017c282805d20de419479c900109ea1cb4387871312da246410d88d6a43f12fc28450a5815e02b476a85aea13b427481190190c0e409284ed0a52136182484e50a58c161834852521da43626343b1894ca4371d543ab893ca43325cc3aa896aa4231c4c3954e2d846238b26dac36d1b6948362bc814b031d482e1b18746a41337dc11e8df8a40b029c6775203848609547c94ddf9dea377c1218ee4a40308ec11a8fc2a3ff175431251fb847640aa8f8c017004208441b4820e9a6306746984345868a087a8f6c26f04d20b748f2c36506c14776152821ea3b7160c27051d98c2a448a7cfcf9f04763e6a230c46123af0ecc22151d5854202ec8d545638ac605728e9c1e7045142e61b390b8a3a3153409f51cd8aca142a089c1a70225214e43b8852909f213c0b551cb896e470e38c86f69497292c21451c18a7a1ffa8ccc5d5233146fe228883310dd03ee16d80fb060546f61ea83e1005546e60fa82af04f946de29d8d8ca363012404751af8ba217bc6c8cd9110e146962a490cca3431c3c328872aa33f1504396519d87ba10a2682cd0500c5466e7948fe9062240a28ccc64b0bf54176387872aa01f41747a0830d201d46562a4872ca32714b476a51918a8e1cb28c7c1bb02d1463629b84e0a30b17bc8c0c86d0fe145fe16782eea2fb1c5415e51778af614946be51718ba217ba8b7c4310cbd45b631d85eea2d710c42a751698a5212dc3888d7f0a12102c39451678fea210276dc6530e513a260fa8dac9a7311b469c4e7b9cf6459c76d81651d113e8640287f89cf739ec7ae4eb59ef63e840b18eb490ff00bc8f0922b10fd3b56388872c9cf73b540b38e7aa2cf05840b18e60a2c3059474651578e2214d4396515583ca08aa8a7d245228b451c8c451418092022a89cc1eb226b07b437b51339b2a0db404451318b5e02a425245c18b8216ba894c0dd1b91446e15181ab2355443e0808304a203031c141808aa1e706cc1af8154a1cf06bc05950dd8d9e0b1a86dc1b10165435613f90d383be099a863d0c71c5a08fc7f950c784a608e41288e1ea18742cc86187530eae310a861cced0ec2311a859c7590ea21d7462250af897e35aa854c75d12c93df62e885f29a3f347c1f64f5190961e12785cf4f1ea21824791413b8342037409d4b3b807a2cea6e7c5ab1ccd3736267851a8f3b133c3ce91e09b97036406e8e548f3b1e74077446788ce022c33e84a49b9301548bf4dc7834204ec8ad810c9b8b013c0154dc38e2e1bda6e0c4750c0e0fba6dfc19b230a04426dec35f04cd36e638983490e5936de063808a9b6b161404281949b670d3417f4db184360cdc7fb4daf9ffe0c2c7924dad8b9e17ba6d5c4a90a22134a6d3c85f10cd36962e791b69b47151c2bf85ca9b4315ec3a34d9f8af613824d0c7130ca61caa4cdc0df02a926164d087530eaa266c24f89849b3b12e43ff4d9b897213826ccc5391b19365e33887469b2b03240454d938e521b942fe4d918fea0bb26c7c34d0e5936362ba84b909c520e641c88690bda1b4c268435786ea0d5a6c5c2050605360e32a85fa9b03052c0c94d7f896e13926bec4b709c535e643087d89aeb442c9104d738e320c9a6b8c68b0cc135be2eb866e9adb15e46b5c14b0ad535a61ee90f29acf176c0154d638bb617640154d6186ca1d1a6afc1d1039602ca6acc0ff09c5355e076816c9aab1f8413d435985a20d626a9c53d21f9353e03a807108a5353603a8d489a9701cc03881bf02d535262e886629a8f12ac2aa4d4586be482a6a1c057104e469c89d91ab0016087a6a0c019041534fe02480889a7b0be402582109a7734f40d08d3a9a7b34f478381a91ef934f60d381a303563c2a657c0d3195d34ee0d281a31e8134e61d58d3787de32a40314d358362034c4544d3380aa13e444890e102251e9e01b8055017234cc3d391790f0d34ce0b3807a9a630a7c1cb83829a5b00d405f825500c534a62ee866e9a4f0a7c1cb922305d60e0a691c57f0329348601a83ef1a3f32a48f04d1d9d86183475c4d1b807e022268cc6c708fe1aba68bc68308d1344e2b190ae9a2317743584c5d80f631740e14797872e06743cb4d0f8336036427a810d0a3e212c3d54d0989e6044a3c9c5e50f250ef62c1874687770ef41dd86f69a0f0dac17e4d05a28a087a681c311075a452c10e4d0190a2153a67fc0d505892236017888c99fb07643b291450439))))) (q (q (q (ReplayFast.packedGroup 6 0x1c40b680ed01d6258c23c8447088a12e41d984e68d9301cc03889c50cc61214240826904d600a40f68449029615ac73b8e871cfe1b9c3144663888e111401483bf1ad609b2229c8ed0d761e5c3308675089a1d0c3a0873f0e7201d403889c50d7e1b2423c8453088a20bc1dc862710c226142e9866291eb18341a246cb91da1aec06486610d963552469c4790889230e4d481f903e623d23cbc6610d9719d403a80710d0219f4360c99511a63532330c67500ea01c44d188f70cf223c44c8462380e60d622a9c0ab12ad031e35d88ed0cea1d04039807500e2162406389a311ee19e44c881fb04f61f643ef91031066154c22a8979078a0f1c4af84b91211031e4bd88ed0d76198433c86750b12254403a8071138a188c134826b0036077c36086cb018e3b049338e93046e26a2360c67900ea01c436092671ae23a4a360c6790cea113403980750186023c461817306be1e5a311c8ed0cea1aec2c48951138a25ec33086791aaa188c1068e068c4701cc03880751d0206d44e292670d961b047608ec304d2182401081ed130a02cc24386229c0f01c403a8e9324ce19e46b8cea9046226a26aac675089a353e04589a5803609a2461cf6b1ec626944d4479782be01d403881710f2e269446f88c3254226a646f81fb118526964d28e0704763f224d2c231046a38a23cbcfb920163bac7f78f991c32091c3cb497b91da1aec33a858912a211342418957888a00a413446298c1a18a44c246618cea16244a8844d11f21984342495580e21bb413d81f311c9198603a807112aa26a46a7882f106a21843f086610cc609ec34385cd0ba607bc4c2870f0c921ca42ff84090c3d25563a889ac92a31d04039807500e21a0433e89951a9a2224419885508aa154c1e283c712f6258c25c84e10a6e14f44c4875b135123de4d1867d11ed1aee47689510d761d4c4d249518ce619dc4768955106a1f843a9895092ab23b46a7867492a71d4c3b0894e92a301c447d899703f609ea478c1fb11e209ea484c53f09c11aee33a86bb00ea24246a68d7111f61a044cb49098cea1aec44288650ea623ec34089970ba224c447546bb80ea01c435d866111a7234c44446bb80e2242435d8278921301d403888f18fbe234e41984528ceb01d433a86730d0219e433f895312aa23c44698d7112ad234e038888b0fc209e415888d28ceb242403889510d0619ec33a88f5132a26446aa82790562237a6aac0750fb221846b88996921301c4484916d254a19ec33a89a311f235340fd8d5511154a968b6807112aa23c433881fb12a64a8613d8d791a9945b633e868312a92426484916d0cee1a0c4a98d4d0ba22214432893111a5242603881fb04f61f644308d4d0ec224228b6c8f10cea23dc6a685d1110a2194461893183f245b2484c9430cea24c2476c8ed25422432480c52709c123b633889090cf224146a68889106601d4038867b1202115433e88ed11161f8495285eb04f54a9633e88ed0cf2241433889091a9a221443285d10bde07d446352a38dce1ca2950c753121d4a7e29985049d1318c474447d38c6207d412e8dad10d21f4a68fc02500320842032c0650002003468f529d8de6189294dc5d70ce617f294cc0bf06891e5e0188796a52f0b5c1b18360a52b0e9c1f852938192023269bc4850cd61aba1a2cd3706894a4624581b70b594a3e0258108a51b0f1c7be526581da0f1c6975161a4ca45847af528b8af6138a944c7170baa187a88ec4ff2239158e0738562a50f016c06190d8a50b0764151821c9a37030c68d528383be083a928c4b90ad537b60da899a939b178401549c583ca09a24e0cded047649424dec4830aca16b24dac34d0e5526ce4d989b5138207e44e249b583e607d44e649b3936626f40fd89b4a48315fc1b69240a50300c493fc0bf00c549f60ee822ca4f7079c115515ba2b604fa8eec60d23b9495e0b39256a4f305c404444d18956134293bc7590ea626ba93ac6a30c4d49ce2b28156a4e316fc2d7526f86b643aa936c19b01823722935c3071a8949a605382c8a4cf01c403a8e9e915b235445680ed118949960b381611d05498e02f8505015e02b46c685aca4c31d444b3525f88ba022292ec6e70dea0cb292dc1a924b313e4086525784e601ea6bdc23b053a35ea17bc29105ed49560d3922ea4a716fc0955251846a3f1a17bc01700420bdc105524f82ce02e403e479f8e320cb2077c0ef0f3e1ec2926c44f00f9492e02f805d0e2a1892924c3111101491e139807ea487166442687aa99fb08d467e48cd9182238c15988cc926b24d41598960a48319f43a347a58336071a040c0810f4948fe3a8898ca47320948d390df2356002408652378baa17f2918c6f10dca1422716ce2d1c3d48be1519150a45b445c17a46278c4e1b94311522b89d616ba21ac3ab086944a60d09128a43f07e490752198cf619c42224d378026001469b520d86ce4832852c6790bf53ede01a91e11e9b0f347a3c7c70ef93c662e785ec91b3236446a4f138d021d1a721c34b0e5938de27a8f129a430e9c6904ded9f6e091c7f649158e222452488c1f91f651ffe48882b512411d963b285490ffd364611882351c5525b66c88dac8fff1ffc05780ad00be16bc90f85ac92bb0b3c0fc85cf1b5a1c2c89f491580be12dc28448d992ba086c48a47ff815e02b438885ae8ecb) (ReplayFast.packedGroup 6 0x2b5e33e8ad715a53e7e0fc8a3695af19f43b1849f15cd2b5633d867d15ae1d5424f8ad494db19e433e8aeb0eaa127c57248658cca22144328a6c9dd71d040f14edb859e293c6b74d67859e1c2c3b843e38c0617f41f18d669d4f0b3c1764d71a3020bd2697c7170651344e1a589a0998f1c4476d43af875e27c2662c7570ec62872661c0d924d931663dd918e89a71fbc41d84d305e5314e38c8506873f125c1cf4b498c9a1caa5a3c64d15db0d2c3954a27859e0cc41764453878e01e42294a018a9243f24fbca270eae27da4f5c1fb078e46fc94649a594021d5c4f5489f8ae62e1241ac21b1d4d20c657a866515d9198e24f8e2888ab07e4518445381da1154418883510761ef426a8d57094e04d42b5443f8a26145c63f41eb893e31020f1c89f134a114c4e2866306ce052c0c880b1087e078c2b5819321f607ac373811706520e3a536c9b3251928963fa82f292af1214059439f873e11e44ab489f804a09a2444c6550bf920ce02380888e3f0c5444f917e8abb4a843ae8eea88a30324044439f873e331c37c92771b8d0e7e12f92011ae20d9439b839f0df22e1493b855d0abe49cc5d1842b188238a46a488891066114438f8a1d0eae27c238fc42b1c523524442883b0fde03b438f864d0e1e1f24395850f1a251c7e076842b1c52352444287ef04be1c7c5128a6d16de45fc1998a6494db1d5c6b78b98944b097c16e91ed070e3e7a38fc3c10bcd11463b1875517ea0f1c228439f873e1bec93b918c8dbf0ccc536439fa40235c41cf8479088a009c00e83b302121b7c6698ceb168e314c51283c70eaa03b4697927719851b7e3ad8751198a33545a48c55144e499493b439fa40235c4215918d0ae649dc36f856b026a340c38f8c59073e4a86515875713f50e7e1cf8c331a920f1c445c889106611421cfc0ed0eae336c6a483c7110a222c3f7883b0f7a13540b486d7073e0bba62ccbf30eae316238fc7510eba340c5fa89fd186a0f1c07685d11a922214432883b0bda1c7c26b52738ca64a84939827f0bfa0f0446952a58fee0c52950d2a1004e234a950c5d50c8e17f42fd82070766078c22252778ae63582939c6d108f21ad27dcc64d1f7143be1e390eea4cf1c5430f5263877212042224d718af2052c6b8520186ca1cdc2bb9200a157307c8558c12a4af1d8c3aa894ea49f160422b847909c212ec25c844a9ac31cdc6b040f98d1e138427183b301f200aa923c0b1071d10b627084e3076610b263cc59118f1484e1d992038a821382900c7470df247428ead1d50eae1d4460e51d5983e1d7465951d189364632663ccc70eae3542663cc030eba31da621cc430ec21d743b18cc69887310c3ad8759184d310e621875f185146368c691cb8eb61d743a88c2aa31b46343ab87631995463662387551851340e8c6875d1a0546365a68757163535de0588d76a2e70074108516da2162f4a899c4d510df20fc437513188960f041d985faa23709bc0f6c1ed03be17f2857c3db2331134e36b84d2a01703541654fc9870e0c9a7dcc70f0c3d3e7e37c87370dee4794389838e94a73e7c19e833114a53e7e535833316ed3e6619e833114ad3dae01582e51ec7130c37b4eeb8ea227f236dc6db0e8d38a671487570ec632ea714cc350eaa308270cc7570eba2f9a6a7cbbf0eaa2eca684cd091a9e1d5c5a0435986b2442c9074e079c0e300c3a98bfe9c0f1d5c3b08c749b8f371c635c7570ec631aa6e3cbfb0eaa300a332c5d30d261992664cdc70ec21d8c6644dc79b8e1d543a98c269b8f31143af8c2a9b7f304c6d1c755180d31066a78b410eae2c4259ec7610ec62cf2612cb110ebe2c62599cb330eae484a599cb3318792e8e6128757174530966208c249ae315ac36f87351ac135be198917e98831d546204d6b87c6081c3004d65a4ee26ac3a889a696972d2c3a9876116392d2e5a58757163135760d680b29ab72f643ab8bb2999333243ab8c26883f01546df4129825a107c0944d55837e05a26a8c7511801353e3b18755163934ce1a7812c9a4b06b40ea4d1389a60cbc36b82ee965b145c2888b2c9a132c6c681c751163932be33a874692db18b44b64c5d817231725bec0c124ad084e11f8212937b480c7cf49a980e247524d1c0572235264605e81c292f711f48984979835234ca4b1c2a31a05257e11e8b7c842f0a7410b40398072491a4aac23f240125460d291d0922b1bf48e5490983523422233c0c908cd23e60e78da28b8306c42e048f781ba371a449c0c11125224602c889091e315ec8c648ed836a26f2461c1b524e521868bb9262905f00dc92747978c5a36b23a6c1b7071d1b2e06491328d9315e485746c1836232ba314c0730e661cd403a8d5d21d2356c8b98d511a4a359437586e30c511aee39a873702b6009c39981590162112c0d980a48ceb1cdc010873304dd19863398d6e8ac706d42b145538a522452273c1b51a250626022818888a7154c6a740c7818e19c435d8673132a23b433a807100ea19dc47888f8818f1aec476807300ea01c406386610d96114c75f8e8109ce1b0447c89551012188c496835f1d661d344d646c180e201d433a86810d81139e365845300e201d433e867911da139c1068e9289cf19e433e88c288a71b2c47686bb018e19d422687410f2e114c47c89550f72139c36488bc8e7f11e422344e780e6)) (q (ReplayFast.packedGroup 6 0x2d561ba837916a9388e7f489551c45019602c8064a5cb2eb41bf8b6896c70de41ba8b62a5c730742c68c28a18f431c12b825304823842970c57f17094b7e07080e30ded4b762a48728a5b719dc3998746a5af06c42d74b0396063fa41218e22a57b064408c8192a427484c5a64d178b0a345a576c71315d93e665228f9914dd4a8616882cf16b14a3696b8b850af2110a93bc21b21e149ce5d3837117c946e6329918ca22349cc614834114c90d0e59f8a4106862c42581c23d04aa384a36fcaf706fe2c1a19dc33b0dbd290e33b836d0e6643ea36fc6df16062c6c19b8a42a1f715fc3a3433ba4ee0cea7efc0170046016c02f83e508513e7e950871d066a2be222dc45b0e8d3bae77587570ea62b3a775caf30ec22b4a721c6e709c135f63ab8b4c9a0302a41c74cb78e2e1882658c5470e5132864a48c858ec2269a625c70f0a862e8e3288728972702ac2d84add95ba2d263ab876119612b7660f875318351f8674487e123711e5e89f8796891f127424780b2939b1c5437b85df13992b5e2c98adc8daf1b5c2a84a95983a0cc45c94a4f8a4e35f20f1c1e3231921be88192a890d718bc31e8a94907b1c3c5a446c98d92322240ad16709a91c3695e87ea8d931d4c64245f383f63e7a2e8c86f2519078e6258e2903c615b62988cc883c7444440a856d0df2312c1b387370d92160c3a3868503c62e8c5f5837d086217443898d528ba30df42f985d10eae12c460346c9a22220542b681e31746371c5f5837d095610c42e88713107a143c72145d18ba231041be85f30eae301c5b785930e1917ce3648c2a8adb1be462583670e6e1d543b185f30b061d1c2b6868503c6307c5fa8ba315a610c48888b1d03f621ac0f4832f15ad21ae3aa876315a62c740fd8c1f1b7e169c2c5839f041a3f7a2b6c5f30b060d9c39b856c8be71d8c3aa88151b8e21ac8888c1f17ea2c745d18cc915a60f1c21885d103f617cc2988cb710cd21ae0f1881586ce1cdc2c2856d9dd633220f1c56d03c51d9e3b388150b311c364358d008d93328457385d1173232245a081fb059e12c43868a4f144d15b636483670df212fc0a587110ada0b742d290fa90d70b3c386886aa5b3194420a44d1878e13427cfcf9f156d4b5e2c28eea968f1c3c5a352d58e260d245a445318e2214c487e4ad78a523df46be83c501d62b5a932c5310e5d44d607f854109c530162c68c049dd719ec5c24d6d83f609ec39e82f483c7052c1b38d6d0dce1bd44e281e31dd64ae41a583288adb1cdc89a826883c715e40a581e30ad935b62bc814b06ce35b42b78eeb24c94b4e13d87e18fc221c2307c21b0c1d0fde1fb83c2a5a30f6485c4853890616a224cc48d0931197e429865e93bb017c4ee4d4983f63a9a41ec431078e134441e88771a9147a61dd83a0989747a46644beb97d61d5c62552cf86622992966c5fb009e082a965c0fd06054b2632b8414a58f02c425252c589820fe41e152c38906111a960c4c10ded4afe8a18820a57b440c2a84a6d859e07cc53652bba37a17ea95cc38f06c14ade95b8ac9056a28c295bc2b30562299295ac1dd0c4943ee1c790faa567120c22252b18baa4ab26c1c6791b0547a632a867923d14abe2ea85fea55b0ffc93352ab8cf2180a954c4ab0aa147a68f490ed0bf9370e37d85d51b854a9e1eb8600a5430cfc5b4433ba5420ce419d8a3aa54328e41a18af6a3d3176c13446dfa3d20cc436f5277867e0d0419a8a48a4e70cfc19e8a96a4cb120c2d74af996462c2c19c8af8965f00840594b25964a2cdc2c58b2e964b16442c68b24a4272c741a18a44a4070d84171c2e305ca00aa900c0ab059147a652a91d1867a2de28dfd1e908d1463e1d98444a0bb192482e50b98b0603fc29f84e8980b164460250af8cf22e1226cc6e709b21ca2855c1f305d93df625b852909c13bae0db90fa9ae319fc8574cdb83c2082a1e0c3c10bf511261d9844895ab19f46b04663a30236b21cfc663073e2b5466d873e98f3163463c4cdb8b0211e422583bf24252b561cf84b90aea198c56a921311a52b561cf866308ae15d425c920288ab07ec22a466395aa198c8c64c878b2616346434cb7a20642aa63fc59318fd315619f834114dd30ce075816c94371d8c50d46478cf2175432385fa97132fd403c8ad295eb1c5437b4ad79ae23df256ad1d1073e12e42ba856b231a11e422280290046007429d842c95a314fc2714a2d83f607e45164acd97123282536c33305d928d639b90b893ef336c3ab8c3293d71964866439f892e0e7a4e4c0ab0589021e062808691171c4437b4865893a021a1cfc39f0e7d198e24d873e873f0e7c22944d7865e4692229c49f1b8d0e7e1cf867b0cfa10ac77584d713ee19ec3a08b170cc621942298c550eae2fba432c67919aa1d5424f8cb68cc719f456644d7885607ac26b886513d6198a442c6592349198e1cf86790cc521961cf88650eaa1d5c33d849f17d5219633d849f18961d8c5fa44d7873e19f433d8eeb03d6135c43287550ea21d5c33e8ad110622b22432c39f03d619f433d8eeb09ae2b4c33e87630eba2b9c57a88318a8e1f2226bc6790cfa10ac5368ad509ae271c43289c889af0f1c33e842b01da2b5c3a88831237e0f1c2e8867d251a17b40fc862b09ae22143328a3489af1fbc41d84d709aa143c36b90cd065e0bba418c88b1061) (ReplayFast.packedGroup 6 0x4efe06f88c2877b1bf41b683bca35f07e419982cf235d0e2689287af071115861df856108954ef616c82fca7771a041029236a7731a042fe5267a4ce00aa987c1b5261d4ede25f92faa76b086c16983149c5b3fcc7168e0c9fe73fcc11d82351f9d3fce7df82471fe51dde9c982470eed4ece25b87190a114ec637e87350aea1d1a9d7c5730afe055a061c03f01854eb614282c6a7570134270435386fe0b4c1a9516b896245aa99dc67f0c05038e06f80e30ad5240625b8900a3471a8c6944f61a0ae182c7fb4f4d8546088a76fc22323464a5276ec29d0c164de25b9cc3b176e0dfc5b948f588ea23d276cc0350752113c7a68cdb816e018a667c70b04364cea666c0d30b952a9629c8728954739a476b81631db9227623a83a7113918e676f8e6d02c63b62319c6330c712a6e0b381651ec118e66678a9f155a18b45524633999a18e454e8633153518e631786391545333631b863d0c7e333266bc04319b5333e9d58cd70c6a333a9d5c6310c7633829d4c23b1d494e4e0199392a74f095469553a5806647820e2c1c527471f143f353a1845e08ac18e81e6a73f0374086539da3a618929cdc0dd02794e6624191d693b7066c4ed53978a96055a9cad13904cd1dde3bb82b8a727091c03153918486182c1a2538f89ea146a9c6c3ab08da0fba9c5c479231d4e2616983548b3b066c2ce9188a11313d48445387a70e3fec1889056a70f0c341859008a70b010c108820b27071a042fd538186da19dc9704b11866e0ccc588537f8baa19242fe537d83ca08a2636ccb518da145c667537b89020ee41d053799a860fbc9b5c00d00261dd218bc3b32565005618b936b00aa00529bbc0ed22fd4dd62948728a4cb1c449325373a42600ac07982fea6e30d8c1815211869248429b7c2fd0e8617f29b6c1050a7e13929b5c315062e069c08653698e6a15e45c253678906110a9b2c6f50dd2141a42dc599027a458c42d536389861422981c04f260544168828550a6c318343049066a5330a7494c4f999f324d7e9af8333067a2dea9afcb1d066e2c129aec1ad01a6461a9adc1ad02a94d660b98156a6af014c89653238062036c0b080bd027a4c8c8f05355835213cc97f535388e6320a9a8c4f519054d3e067805b036e22a29a6c46d07560fb267cc44f19f126462da819f13211e76018879ca69706840864b5f83522d7a9a4c0c908f21174044801d088549462ba9250a68f0c4482d4dab9b5648829a2d17f1b57459c6d5496d8ec6246a4b5c1f912d9252679784f9208524ee48d896b0ec6246c4a487650e2225342c8893aa6870dc490b5341a0c2183482b533f86ce0d826acc5831ab14cf63358444a47f160c07f8ad093b702f44ed4f278a7e3ffa4c6c05f00ba3d1478f860d1e79262e1ee8d82930f0c2c1848f269307000c086496b8eb6246a49ece130c1a38ca48dc987247e262c32c8aed130e48fc4c5865925ba24f448d8987247e262c298896b0eca02b402f805d0e1e26341c7898306f2402427c8f1ea6770b4c1b88314930f261c3a9898ca673187411553378422083c1b482d5068e0bfa5bec03716f9085e1868216a65f1c449974d17810a345a89ac583226935ae3418d6aa50f06dc9434039817600e298fc681263d4c1e1b193069b3715d46cd514d8e6e453299ac71306964642217c2a7085d349e0ce8d268ed701cc3b5523980aa48e244ec60d113a4772999c19b25fd44a60399128a66343ec0f1532f8a5a1ca22fac8690be914de29b85caa65b03b4910532b86d21d1a994c0d323e94c9629d928aa4cf2b9c9794afba64a2dec19a8b1c86730ce457d8b0e8d4f314c37a8d728807100c353926695f70cd45b64339867e0ce457d53278dce1ba40744b4d9752311c1988b4c8187030c045532586720cfc5824f9f9f3e2be2991d1630ef9186e30d86f6a6431c5c31244bd897212f40ae531f8bb607fc2fe531d8d4609ba643c14901e2064a63ecc8718fa327a5f3cbe7188d4c6e0d7818aa63300ac0a39202a62f13041e152c18e324b02726cfe31c9a08d4810531581fe073c29d85cb0316158c2715313835e4ae287dc73706ce43ea988c0ff236d3d8e38a8f62911319e4444530f836e0d8255cc37906ea2ae2986c47d0b5d4c2e1b88b04a38712fc8e152338bae17f49199309809e17ea136c1df04d94c1e16b82fe9a8300946a05305a03a391c11d904aa6070ecc015530180121a5297fc0d90219070605e81c0a29b00a4012873502ba453405892fda40e029297dc3bf08854be60238d94a05b14ec2744e359c6a40b411d8ffe972702a45c952f78952226a194c22b06514bbe7b883971ebd2f9e5f383711751388e0a2856a998701d42388cc2977b1c5c57386f696c72d8c5de4a5d80624782524ca5714ba0dc45374a47a5de291c52449559c46380c4aa8fb4a5eb07cc12d52f38e323d8a978c0f7005548ce2eb92330bf9484e16c82db00552b9e16f92f0914f01244534ae395ce2b8c2c58ae09c47484c71152f185c200aa829d03d1c8208ec8084faf9c9e3d6c7d790531102408a977c37906fe29625decbbd06fe2de263ec59118f94446609858b183d03ee07d830305b200aa1a1d1110685484e12382311c2531569098c5515620cf4623502f9c7240bc11d9002a5db05040c552eb8eaa2992974c195032607240ae52e7839206e2194c7190651))) (q (q (ReplayFast.packedGroup 6 0x37120ecd37d019b394c065877f019a032c72b8e6d060e049c1658e69083a104c3638e631cca39bc1d393a921c23702087c4890d5d032e09084271cda104c73281d9024639a4065810f1cc2397c39082bb1ca613d41858a5524ca293215dc1231cd2104c732841d1cc6032c0878e6100b60c1c72981a709ea48a43d5882926a634d473542678c0a08aa0ecc0cb084e39b40908e5f049a094c72c8e5d00860774891912521fe4cdc14a841d2331032e72d80cb1cde076472e84271cda18241528123024239a47298e5f04821c8418682230fa2217420e86090c86190435b93e304fe0b1a0ecc4271cda1824152823d0d72048c73481211ca6397c390830d04461f4442e86428197396c0658e5d04ce07647324267884e39b411e81231cd20a74305841d1cc604847298e5f09ea0c3476f40cb819633ba087c2671cda105c0878e6484cf032c0918e691ca6048472f81af00b618ac13387210166399423584f51a6a10741c48e6b253e20940d490df24520c1c892822f27c64abc3e78c8a84cf016c06581af13a5076624480cb00b6439c73080b30546065c0d881ad1ca639ac1888dcb10261ea417587e92276076472c812103be397c4848e5d10f60e4c11183830c0a0d4435982670d6e09c415d490984fe43fa0ecc1d9043a08c411b8e5d247a39b2409c909102521ee11c887a972300240058b90a80b02d406784111ba24e9c736514b86be158c0db83911a1a342c8aa8717063e186437b40138022004c086914b043d209e412882721be44ec086800f043d500e02d80cd0165500605580a9014e47729c5c0d51cb949c61a8815f02a9488e2d58e62a3bf067414f8694a3bb0a7468a8e5c9b8b11fc93843b5876a3712016c05d1a1a342c9c980631cb200b40ee803500560ed47314b7386ce348a447c473269e39aa1c4cc8316e508964148c82821f043c737861322a9043e729888f08ea10847318c83104a209c86f913b0242397c1c48e5b054a18341868225001e043a1c4ce5f23ba0c1c185822f1cc219440d78389067547760658111032e06a48f1847d1cd5223e72984f5102521ee0908e5e9027048c734455f890a19ac69b8445088e00a42af826f15aa09a23bac0690486093c72d86a1a24a39622b0c263073e120c2b0437ba2be0d7c160c8031ca909ae2138e6d0d7240bc306847504d6030472b8123024239a472f87210c8621ec40f91650ee909ae2138e6d0d720a9423a860d205e204c44786a10fca033c02d93790582065c1bd8e6104d644be4548e6aa05f08f411d8e6d186f109c6e848138c1a11d48d391df0eeb0fbc00991dc8d3f115c9c5426b88ee09ac0d48e528d3b1ae4304823d053a30dc34e84771cd606dc34f8223060e0e3a34fc7d110ba1d44321426b8d72182411e829d0eea01cc0058e5512be087c1af82710fa209ac409865d0d3d1dd614e80570eea488c89781d7104609c434f865d04d13416304902f0002002c6825151a2a2394a5edc19b1ca52e7e1238e5896e7107473141c5880a0e5c0ce81c496bb0d6c1b6826681070db4041819495832dcc5ef8371173d2afe5ce8c3506e22f6a55ecabd16e20dfc5da4abd86f20dd45ad4abb96e60de41ba8b5c95732ae455d8abf06fe2b4a55ccab9157a0dc4560450189fe14040f34be796c62f9a9ffcb6f06fe2eca9fecc031856145c6234c01980227ec0768b1a9c4715e4711454f8962153a9e0c3a71b814ea60cd922989ea0442640c5b51901482624f93c08eb71d6c549487f816e21fa863c045021140be152824324513f563c080689d5b11749314e999b9248e470fc01107d9380e6ed8fd5200608d471c4ddb9bb6090c11b8e029bb73ed41278e129bab37547df82571bfd3756125824d1c3d261e1978987201d07360e685ca9ba7376c74c8dd5047a374a74cc24304aa3a626edcead2752376a581d0c7160640ba2adc1b50ab605624dec9bd241237f29fcc2370486383a9fad3f51f1a090c6fa53f5849e08dc6fb53f386ea0de45ac53998eae4baa6f0ca810eae297a6efcddf2732378411d8eeca7334fcc11e8ddc9c5b38b49fa93ed27324fe29fdca650eae2a629fcce2d27ea4fb47004bc797062f1c1b88c0297972f2c5c5837118254fde51d8a2d14cd4fd67168249049e08dc7085399847a37fa8b7c75714cd117e22f8559273145862e9916e9547101c2fd465fa2c22a8a2a7c4310cbe153a9f9c24304aa3b929f8c54921771c3c3944f798d0642ea66dc02f0c8a336c42e87849ed33de43058f68a7df12c46b353ed848609541278fb2a7d7127c0ea53e9883a4e129f3c6790da14f962ea870f0c4a449491b529d8dd24a729f1ce590bd6398a9f0c16303852f8e4488be312a10f8e33f83e2a6df1b94374936ea7bf19fc2fd4b858cfa2e12872d0e501654f760158153240526863d79307009626829edc1dd26710ff61fe8508967303640874ae5944207e44df4ab594822ce40fa8ab488ab115457281f315251b5636a82eca7b307e48f347ed8fda1fe29ebc0bd23c14f563d5884b27914f4e40f8844857f1d4c15f53d199524d3289fd13f0bd94f3e6548068a79b16cc25253cb90224f2628d875b0a3d4f1e06484631a7d4f162e78d669f3f069c97f4af99f3e2be45c0833118014f0e0e685a30b954f0637c918c9343098c132820e8c1f1c2c307434986922682865d0cb25e9) (ReplayFast.packedGroup 6 0x25e434b8c7a885f11fc217461b92f2394a217c02504de007c1d68027003200946868d0b05c610bc115843f8c2e186a217c02706a20eb406b8005098e039c2618e530896395473386b50c0a18747328be30b6239aa1d6c01f1cb60a94737800508fe47721c4c6e50cdd0a8e02a8e52849b11d410fc8831cc9033611d927e800f1f448b288290ef60fbc003806880cb48e41f6400f8cd61ad2002c0051ba2032c72b80cd1cd2003c3d58e530706019472d93a90712087a066c005084a3742007c829001e39b40028dd100ca396c2128413083a39a47328e630c164a5427a8e52801f30dc002c0051cda003c73081af036606dc72b8e531b9639ac05e841b0822398c7328035114a496a007c00f1ca5015e2118e68801f019472d8311032e003c1d681111caa06d443d8e6a801f019472d80051cda1ea489d800f04762422007c0651cb60c440028e6d032e48bc94280bf1cb2397413f90dc800b019472d8243001e02f472b81ad035e394c72a8e61062209344b190df000a3f52007c00f00ca396c121819700ae3994305937905463984066838880af015c733807500ca396c12186431cd6003c2078e691a561dec8cb9179134639840d98e531caa13cc6e5934a80af019472d8243001e065c2038e631a5600d43bd877d0f06047c3e3881b0c8239bc02b829d1cba19ac21f8d1880af019472d8057032e44b40398e55036610ba320c243054a341221fc3ff0c0a101c731840f1cd2498c874844d092a35c435e81df27c6190421f83d08d7b152c0cb826f06a2054472a813f01ba394a355d13904dd003e0328e5b0486025c3218e6b08e63994007806a8c87019472d8197036e190a217d1511cc1087e1888e60801f45948bc80a300ca396c2178605043e088c0078e53062239840d781b71cae39ac40784f3102510be8bc809700ca396c0cb842f0c8739849178e52885f06bc0d981b71cae394c6e58e6b101e11bc275937b1ccd0e6606080bf1cae032c6e84389832e06cc0db8e531b96496473542c1817e4e4a126c1ad0582394a066d0df0f0234aa032c065084a0332032ce531ba2019472981bb049a04aa032ce57035e39840d88e6b035a395403281e5045608a435e8605060e39bc4018477054e1ea442e8823017e10ba126c065049a39bc0f286bc849b374405e819714aa225c1268001000600cc3b98e5905420e643218e5c849b019444b80bd032e09340318009228909360298065032e02f444b88a1225a395415381b31cc1033620980cb025a39a4729937d060e395c73284f527521eac41480cd1cd611cc1c440cda6fa0c7418d8065036a07948aa91ed0d7a177435540659ca64df4032824d084e089c73680cd1cba094c1248e5f1cb2010c99b83470baa4fa2126c0cb1cae448c1178e59060e109c736824d0492397c72e8127061e39a42098e6509ea4ea43d5882907121b1c20fc4751cdd01966e880651cda107c8918e59048e24269138e5c883f394c0328e6d0c2639bc30a8e6508ea4df44848e6b036e06c420f8e569213399427c8605032e0c1c08887ab10520fca032cdd1049e095c12a8e591cbe3974892831b1ca601944848e568d7b08ac30993391cca34e47368229060e394c6e284f91cd606dc0da81b11cc2395472b880300ca1ea406687e90d7a39726e2c2291ca60c1c1158605032e04443d590df10521e046e28dd100d2001c1f84dc58452032c06681271cae397472f839d0a66298269cc22b2672399411483070c0a065c7348e5309ea04443d590df10521e041f89295000e398c034841d1ba133be94a8e628d7b1af44494a5588ea103c732442f885e39721f9c4f907e5107e44b80651cda374405e8e61073239641238e5d14aa39bc20f8e650c2a455252ac0a92475107e0cb82a708ea107c27c8e6b036a39546e580730ee5107e91c841f0eff00341fa860522a90e660328e6d1ba202f40ee912523b2448c73286050c2639bc23a8d211cc6013c2fb933680cb374405e8e61032e02b46868d0b073239bc3bf824f04ae396472f81dd224a448c9ed831d06320c1c30286171cca1bdc0328e6b036a39546e58803229e1eac86f8e6310521e041da91e1098e001c1f7846d1b9d1dfe44b8dd1017a065c3bf8e59006622840318e550ef606d48bc8e6b022221ee27c84f31cca204e2078e688eff0e647378dd1017a39849ed8e6500ca34ac735877b036a18668bc82c084d3374412a8e61072e0a7c05e91251cb200cc3bb827103ca1f2c11782691cca18143358d391ccd0e666e880bd1cc2065c409877f1caa06d4735874f0c32397435c82550732224c18387e5224a465c9c98e588c33374405e877f1caa06d47358477102639840cb80ad00a63434685887b049e095c72c8e5f03ba44940329123060e0c7418c8e650c321bdc07383b51cc649148a793010ef521ee43d8897860e4df243dce611cd61d3c23b80bd032e462c411842f0c0a448c47588971cb10e6605e839704aa0e641c24065817a065c05484f908e60194153829f1cde3974363827f05911dfe40981971ba201cc3bf8e650c0e11d43b7885d049e077472c477f83ca03746e8877f032e37448928307229e101c731485d81ba01cc0cb83129027374404a82a70542398472e81e50366394c72a86430eff3964019824f11421c8618382288c8744941c390d48707104c73242bb836e)) (q (ReplayFast.packedGroup 6 0x936114831b1cbe190c732822b0c0a00141d3803504d239bc12683ef10521e14034922704ae39b2134c05d04cf00140514213a2f211c4343842b042639749be9155060e0a9c1bd8e528427079403a809f05520e6410991230546394c34a81a11caa43cc1af8dbd16ba09bc33b829a8427017440f80750c0a185473280590d2a394c448819b07ea39aa09bc4071cc600d42088e6d08f6017c00280b31106126405a80d31cba498c0318e570d7219743bd878310561fa434e88931cc103960168e6b08e63994207812a814703548fa402d9cae374404b80a1014600b402e80e51cb6397436381371cc210fc3a68307229104de02f8e6508da399c04b80a30142017472d82131cbe029c2358d0d1a160c4467e8e5905920bdc14a8caf218a1164252402d800a273c01640e580ba04dc72d402d9cae374472e8097014204dc72d802d1cc20e5c133830701ca16cc2ce81c70006079e3e1919727ad03961838e571ba2028423580051a1a342c2d785ad01ca13ac38c854b097e372c72a811103ce1e8c3d491630fd204fc1a8826f0cd24e548e18271063210141288e5e84cf09a47368613045d039623580051a1a342c07285ae805b395c6e881371cb611ac0028d0d1a16494c2d7802d01cb23b4733846d1cca1874280822a805b001423585af09d6025c04f8dcb1caa03941a8880f0722437c18f832106361e0472f8251005904de4409249060e1d3473040e5814211ac2d7929109d6152c8ad880e813f009c34b8e650f62395404f846b08e611b47358e670aca110c24a88ec813f1ec472a8e53013e035c00f800501ca39ac18981371cde112c24580b301a61a6472b926d1cb904de0728e6b0f62395400f81370d32397209bc6971cca099c72d860d01ca39ac09b83131ca6027c00f902f0c82204a189c0e51cd604dc72980e51cd6007c189864183360fd669a8e5686270c4c18383f50fa23982189c4eb06250fd672984eb04ce396c18883139ca6027c06b877301ca39ac3d88e55003e001403a8e67090615945c980b284cf039473581370f62395434b8e651ca6027c06b801f004a001469a847d1cae02cc0cd80cf1ba21aa427584f51cd216fc2d485651cce01d41894137803e001405a88a881cb009409b8e5b0e4204dc72d86411ca606a434b8e6509f21ec472a80e701ca027c06b80251a1a342c5af87ab1052099c8e78075001a399c1fa835f0c0a457c116866d06421bda133c02504cd190609b8e5b004a19043bf826784ce21ea3bfce610efe1a5c73280d71ca619045af87ab105204dc72d81a909f21ec472a80e5013e00948e7800d07ea1814225822d1cde35cc3a789748eff1a5c73280d71ca619045af87ab105204dc72d81a909f2027c411877f239d208e3d88e5501ce343468593a10c0a21ea320c1370c82396a09bce53026e0c444118e60826f1a5c73281371cde183472981a909f2027c06b887b1722473a411c7b124d6395240dc493061d04de72981a90d2e399427c809f01ae04dc6e4844b8f623954013802500ea399c242866b04de054c22548139a864dac1fa47b18f62007c0028d15103611fc73747b19ca6208c72d88131cba208c72d86971cca394c00f8005112e39843d8846b111e02cc0698dd11102395a3d8ce5d07321ec244bc3991046396c3d88e53003e001423580b3019e034c6e892491cad206e34b8e651046396c3068e5301ae007c0028897103602d443d80b3062211f423c8e611cd6399c4be8be29037394c4118e5b10360c4473088970fa1206e34b881b1cc9225e34b8e6508ea208c72d860d1ca60684039809f01ae0c1c3b9887b8d2e399472980d7003e001405a80b308fa11e473589791ccd208e01288230455217623e85bf0b51208e09a86971cca007c0128005104608a418382e101d2131c26187b108d611cc0598b931cd5208e30286971cca394c06b801f004a001405a80b308fa11e41148e6b1cce0c1c4bc481b88ea1ec672980730342035c04f87728d2f394c34b87b11cb6204e1888e61060e1f46002838e8f63190434b46bd81a604aa354ce53013e035c0868dc921be0004451469788f61a5c86f8781082637443218e5d0732101c9228e628d2f394c00286970336395c069868c8d2f394c06b91888c8700144414641804a1c8230bc8ab235515860698e56887f090c1d6d2271cd90cae002823d04863974a018dd0826f007c00280b523e9027e01283ad045204dc737809f1cca0cac1d680d7000a3434685830705c2158430286170d5210fc97984c71ca616c473589790cd6399a2b0c3ad004a08aa09bc32b075a009434382a11cba04dc11582a79a5219c49d64137875a0094114832b0cda0a9c7308687013e39941d680a3012a00946868d0b05c20c8437b84c70456181430f8c371a42488a04fc1371ca60c1c04f80d7003e00148c490df0f02220c23d8e5d280a02ca217d3391cdd04de09b83ac86570eb40128229075a10bc737915f054e39841af8e55004e007c00c82e306a2035c00283071ca603a426385611cca44748748e6b1cce254419587b08ac3009c00f8019075a10bc737915f05c60a9c730835f01d2131c1ad82a11cba271413f83030c82399c2258561238d1906013801f00320eb42178e6f22be0b8c1538e6106be03a426184c71ca60c1c72a82a11cba035c0028641139e39aa320c54d09f2) (q (ReplayFast.packedGroup 6 0x36f40ae85790105018e1a78727025500b60009401000d0006003802d01a60002016c0231cba032c6e8823b00c6396a000c001019600b47338e5700ce39947298dd10142396c09b80e51cdd00b672980cb08e211bc01640a181421a840658dd10046397400380b527261e0c3f480231cba028400080671cca001c11787cb0c2a39bc73686b91126340473040638046397400080cb1ba2018c5cf40a180020c1c0508e5b1ca6001c0658dd101a6035472b88811cb9028618380671cca02847298007016a032c6e881131cb2035472e82470382462c6e587e903ca1044736842f000e035472e80d31cae019c73286b908ee224c735914b1cc1044e00380671cca0774065822b0c3a39bc52a86bc80cf394c00380cb08ea11cc069802d9cde00b4735406383ba032c6e8822b0046397412a8e6d23b2184c20f8e648003001c05380cb1ba2027c6868d0b0226019c72d800100c60c6c18f83211cbe09441258e5d1cb20774035824d1cc5018e00380cb1ba2449472c82472715002616b937080030874000400381a6001a000c11300ce396c0008e53000e02d40658dd100a644b400180330ee6396418391248003394c00380b5019637440028073013200040048e5500c60d7c3bd917923664622033c0670226394c00381d9042e084a10ec0071ca6085e0cd85608427019c00380b501963744029861683b3394c00380b50196374403980991caa49ac8a44067800e032c0338dd08227001c9c58113019637440ec82470476085c72c81dd1cb5076600380b5019637447298e61034e07649178e5a83b3044c0658dd103b200cc35041d99ca639840d380cb1ba2014c00380b5225a044c7308e530002002c0ec8e5903be085c109877b22ca08748928e5a843b0c4410e42178196374411d82291cb5084e00380b50196018c6e841d98226394c73080cb1ba2091c0ec8e5b0622232a0ecd37d0227044c73041c1a312451c9c94113800e4e2c08980731caa00241838e53034e001c0658dd1013e00140698e57072e462453487a902be0bac1514113860e394c0d38007016a032c6e880530d2a46ac3df91831ca6069c00380b501963744029809f000a034c06a8e571cba200c1cb8d271caa49c40e0406b83ba0ed2033c23b2715008e06a8007800e399423d80050d19001e00380a10045001e0358e5b00ce001c14e80cb1ba208ec1cc8344819b11f42e040678c1a182c02b8e6e80470f9c003806b1cb60a740658dd104760e640028e53042e397c011860500ce39bc02b847f0c560d142398e6b005a170c0ec80cd1cc232b42d781252462492a066c23b06223d343e6916521be1dec08980030199076627a81251cd1019e0658dd1000e01ac72d829d04760e6447a4023800e01ac72d829d0196374411d839900a6008c737860d08ea261403340239ca6001c0358e5b053a032c6e8823b000a015c305898525321e6444c8e671cd600b49948d370cd6008c24b92b280d701740038399019637440298005230e399c03a81d91cca01ac23683ab04aa091c12880571cb2397c737912322ea0a843028e611ca6069c8d441d980ba00144e9406b80ba0014035912e8357113421b406b88da01d402e80070732032c6e881d91cda015c73782a100d61dbc9ab8605006609a2035c0cb1ba206ac730821300d507661d580070732032c6e88005016611fc7378dc110521e149d340079cba0eb4002800703b2396c02e82a708f6399430380a31cdd076600380050c12182c73789dd1cc9001e0658dd1000e017472d824311c2001c02f805d0c56481431340078196374404f80051a1a342c0ec8243049e095c72d8e591cbe478c89281dd063a11ac18c8007076a398c23d8d211cc907661338e6f000a076410f8e5a83b3099c737800523c6190c732847908fa399c73580cb1ba20eac6e088290f0a0764034421f81660a940658dd1000a11ac1358345043d09ae06580071ba107660658dd1000600cc72c9125060e186a065c0cb1cde016c00280cf23e9032e2138e6d0196181c1c140cb882639940658e5b019e016c002826b1cba206c05940cba2aa104c213868700b6027c31380cb0086077401585df0c3e1c5c89240cb8d0e109c20986271cca11d4736841d1cc60e9c1f791a7019e01640658e5700b6001472c81d90166397424983990d7209244728bdb05ef0a848d542a385460552153c00524290a8e1a88d3084d3448c72c42238bae180202bce6d00ae39b411183ad1cba109c134850f025509a623f80050196034c6e882690476478c72d42698732032c6e886c3000a4ca402f8e531cca049473484f51a5632a49a68e671a6e19ac302869f19dd088e1d68e5d073239b423f80051cbe109c2088423083637447328e691cc60944695877b103e09a406982a31cb64ca41118e5301424d42151c00523c509a673681338846109c099422380b6374410b8e52802711fc35940078732397400288831cca02f472b8097012a394c00984f509f239a47358125139e397c02e82571cb6182c18680070445004e72983991cba00144418e65012e024c04a82691cd6273c23e805d1cb60cac3058013104e0fba134ce530732397400288831cca025c04982a304d20fcc02e860b1cb50a8e412882921be1e14088925b060e000c3ba4269800a02d41cc8e5d23ea39bc44180b31cca11e46e083ab1ccd) (ReplayFast.packedGroup 6 0x15405f8f85230601d423791aa826f0a7c275836904e204dc15181cd084e37c20e6c369069e09c405f877704763d947b6865124f904de14f81371ebe045c0908ed71e1237c494091471f3d044e1978112826f067441541139daa0da41b2850706da056419d8f7280ef14bc09b4001800214bc3a28077199a16cc28384eb0a0a1684089849f0595044e826904b02263cba000c52f0e8a01dc0e68365071a0002089c1a50225000614680008227153423792430d71000629780770b66141c2758001210a069479f85050d7216843d59081109a15342378598800314bc3a28077039a172c666850709d60da400080bb02263b5435382c1073a0a7c894846f067641ba1cecf371eaa153419c42c1822602ec14f852f1daa01dc28384eb06d214142d0906b1ea6170419c91290b2a427a089c0bb053e068c154852f0e8a01dc0e685cb199a16cc28384eb0242141423d91e30582044c1ce85a1892a142a1ced3051ea6391c92a901c85833d547258d7b203d044e039854d08de1d9c89480531bd5000614f84eb1d8a0b0408b8121000239c46ec86b9017e437c894878108de11dc36e8ebd1d92044c75042c19daa1a9c19d8eae80ef14bc2d984eb0b8601dc16085a10332168c75782811d560e7406081c70f86460c35c8e708b4714bc2e182c106da168c098482b81820ae49d181c68b430a3474642c18a5e01dc2d084eb115239c435c90df0f0220ac16082871d2922a62e185a100c214bc095836d092a0c6232fd1830d7114b629688a913f916862d0852f00ee13ac3e191830d720db46f585a31ce116862d9852f0b8601dc2d0865f1e2206640b081c3018239c414b8f2e8cbf03ac03b85c30a5e16cc1b681a10256168c09a8e8d0cbe070c060882b85023aaa2d1c4951a3516862d0811b051a37622d0c28d000101de2e185a10b4614bc2d984eb06da09c4415807702c6066435e8c5d0f8600dc01791830d723b4408d8dea80ef170c29784eb00ee4cbc45585c3084e04aa455c11b1e2237ec35c90df0f021dfa03bc4eb0a5e3c4435c90df0f0201dc08d877f1bf501de03b81350cbe1572415c13100b6033c059461986d214bc36b86190b86107441548a986fe2752415c131080e12dc4158775069d228e7af8f091f0a3dc46618f8a8daf12dc6cf416982d21edc3da87ef22061b5c17745079146141c452c49f2185228e283918c91434c2c58448999802488458d407f817201fa2b6c371271114b61ba837113c1141e2b68711097e167c2968506912f0cbc8ab4891881620aa447cd4f0eae1d8c5ec43af998a0eba441c6f305c24aea43dc32f1da9214e3b18c2c90571c442844827957a2afa411c375242d206e0aa856e900731f465947d181ea040c01546bd83321af215ec71505791f360cc932283cf00d40f347cb866e333a3d8d3ed1fe51e7605f93a6886b11b421a46698a7e19a2087c61d021d1e6639993808eff02dc67a47758a564eca3b9c4f126a50bde0be82f6862705bc189476f8ce633ca3a6c67123451cf62bd902c8e5f0d9c98c4721a4324a3236cc57f262917ce17485f281f3160c07c433986722a5459a40c5818a49e2065c56501951b5602591128d7b02e49f046b983424e7a354c1b301651a861e7829a8d3b1c449ba46998cfa0ef234bd1c10dce354a346c68314691a2e38593b48d1308ac89185db0bf919fe23e80a90b5d19ee1b68b848cd3040c1ef84e48cc70f4c27046438a76356230cc53b0c3119063418d608c37173c3074619896e42fc6cf46178dfa368230ac0ed02d10bce2f7918105e5184e6598139145517b62f68ce10d26339a2f6c68b0d2233722e0cafb169911a66728ced0d1233aa1a3c5770cfe10e41eb846882030d1c9b981012229158660180ed13f9140637c8711276e1bda24cc3db1b0511ae359866e88a31604270444b9a824a3a21fc5d515e910be329842e85e70b4417944378cc60bd2217c6790bf910ae17e86e90e59107e2e781d8844719cc111440587ce14221fac1fb10d2445c36a85ee87e70d2c8ab43ef8a2243ba1e7c1df04210a8e20a834e8483090415143b58ea62ac21d6c19b03850e6637982e105be46f485243838b9e1c2436c415b87b64cea0aac15502b606d42b4437b86d64b821a2c4730b6a13c41f693d30a350cae12785eb00d23d1c1e741e783ce2642190c0db0f390c7e05880a90d9e129218ec33304d5055e06f815686330114228431381be06b40ab42f7818a0b6e022808885af1bfc90992fd0ded0af629982bc854f2d545b542a598fa332a120ce0304823752151ce031baa08fc1198e0c84d707e40e082f484d309a41358df9046a3e4a135c247046237da134cf8f1bea08ec7c6426786be158a12bc67b2169093612690271fce08d4728424da7f238841278fc0843f3ef41218e0a843b1ccc6cb421785ba3f22109c65726de1cba0f2c36924260c0a0ecc3c70bd907068c085f0826f1d149e1411380ba255a07bc4792279039624190da819706d442940a18dce1bd4193409f8df63c4a035c05d00d5020e1b482db01ee362a033c2750e7a0bb202bc6ff265500b606e8b2a804706dc2d7400781be4d62002c0c105ed000e0d9931a80030004183802d26fa396a000c02d1cb6394c0658dd10006000400380b5013e00140118e5d05420a7c7378e6100ae07949d380670c321dea033c35f21e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0c0fb412d8a1e04b20fbc74503ee0afc075831a857f327c09c92210fd61fcc8e487bb242e0e6c88c41f7993e04e4076932d0fd61fcc8e487bb0651074e3b1811080ff04443b1850700020db43a2836506aa12cc08881a904e201fc64e8bcd151a2844630833d265a1fac3fb87cb07e62e3203fc745096601fc4f28bc517aa03b41f992a116b2225c17787eb14b61fdc93b8bd880ff01fc5028a1709560b441f989d90e1626ec3e587f9222e226c51385cd0b9e07bc50a842f058101fe09c807f18ca0fcc5bf9343100e29e43fd87ca80ff04e427584ab01da225c0fb932d037a1fac3f9910323921eec41f8d470aa2208c6ab84d508de113c01d807f0b3621643c3411183520d540e6800106da0d943a28111176627c46148c2309662fec07681d3259230820e9c5cf057e2992088c50706da06a41aa81cd06ca1d140888c1d13de30645d884b317f203b40e98c1714c6173c15fc1f90c620bca0e9c1110a0e073460e84150ca60b4a088c33902221d1425980011b8d04460d481cd00020db41b4836504e2074c1d7874501da442441b884122061ef415f8111219d0afe09c91190b6e4aa20e9c75f03520db41b2850f03a61c4476a8729065e0e4c15f865917750e4e32c89f8857f04e40fb932d0b6a21bc3f541d3899206a40e680010a0e0db41b48271219e27ec09c81d3073a4aa442888570fde1ef444c8615065e06ec15f41d3839a09c486781a906da27ec09c84c906d230041c9921700020d945b193fc82230fcc29a887b13c604440e99167221106a60008369035230941b481a900022cf2259c69d0a6a12dc4488f7c876315b47d087ca835314c40d4439da5c6311a1c9c807101620ec3dd8855221218542da92a886ab4b6419cc00123190cd66b7910b0ad90ca64118d5519950c6e5278c6885a71d7c60d42c18ec2286215fc533025a0afc01284c301c20af419441cd8002472a0d4c00106d234220b4ca9b1d1e058474241378c9648da088c0eb13c62c1c0768a4f175900061b683690222000409b875d01d645dc681875718ee03b45154137826e04440b4837105a60004283836d06d207346be833105de1fac8e481a9271107363ae811082d30d9400082c0826f044409b80010eae1d745d44001826e0444000850f0a0e0db41b483650e8a0c6c19a8b6523260cbc5ca89e1160a04e40e6922102d21fcc62c85ca839b03ac8bb81cc82d3162458282d113c22e5409c9193065e48840b487eb23920e6c1aa433586360444000850f0a0e0db41b4833506e20ce44e88b37148a04e49c488070ff61f2c5a287c916950ce61699193065e0ce44df8a9102724d0c40387ef05de4cb4075917715010ce61b89193065e0e4c3e48cc706721fe43e58a231956334409c93d886730dc488b833915ca289a1c9c3930ec228a21c9c37105a6464c197932f06721fe43e58b4902724d0c8f3880703f21fbc177932d01d645dc637864918e50ce61699117100a0bbc9c480eb027245dc19c433586364cbc08883650cb20cd21c2c7570eba26ba19ccc6301da2cda129c2530bf50cd63b08be486371d5c08842eb804e007408442c19c32044215fc12d0262010408441118c32044214cc3b10ee90a3661a82818ea630c20fbc139265a43dc30a4111800204440fb42539ac6081c301422188222a8a0fbc8a50a1e4cbc20885048223044409bc3f31149044628383650b12000428784eb06da0da41388253022204dc0fb8753093e2eea0fbc5b3050207dc57b8b6d16d203b409c84ab0e1a48820fbc71d0a1e0dfc1468bf9126e2c2c4998a5f0a3a04e4423822123ce12d425981f703e21da2146c70706fe0a345878a6301da48843f587f7276a1d4c60c87c918350a3609c84ab04410a063a9849f13f104de1b682810aba354409b91d4850309c43a890ce8227197c3e14111865e3b5419c8af90222044c09bc4ab0272154442b880d23fa04da129cb7b13fa2efc58e8c1f1806158425581390aa221443f7917f065e3b542e04221a20a4e220e9cb4f26ee2c1a0e6cb0513c203b45c141a98eae184a09bc75116f1044e4ea89cb066a27ea088cb4f160e0cd486740778a5a1eca000c281000218641b2850706da01dc0ac852f0b663dc40898111039a04dc1c981a8839b0a7c0d4c38d1ef504de1978f09060e13ac1b6836904e204dc6f881cd0352024c05d80c11d063d7c14c81151eca088476b41a983520ae20e6c253084e3e220d4c7e50fce460c3e28b390f4a3b5c08a8f5e826f018405f8777026204bc7b286c1251e130c629411186ca141c1b6807702b214bc00081131e120c1c7b885b309d60da41388f73035204dc0e68df1017e1ddc0e981a702221ea417587e9057e0e120e9cf731ef60c6c7b6823b14b2479c51d41cd8242046c7af8ed7018203642ce41a9853e0a747bd831b1ed904de1b2850706da01dc0ac852f0002044c784830709d61d1413881371be2048408d85cb1ebe4bbc76b87a71ef63a0c9a49287114504de1b2850706da01dc0ac852f0002044c78483071ee202fc09b8f7b06363db4440823b1ebe452436081a91f0d04de1b2850706da01dc0ac852f0002044c38c836f25de074c360850526ca11ec8f1832c822714bc1b2850706da01dc0ac80011ee216cc275838b1ef60a7c0898f73026e4bbc360811702423e1c2828d3b1dae3c246f885a125fe) (ReplayFast.packedGroup 6 0x197c16588d512b2236448842a98bca016c280426980a2179402d826905521da4280c53f01fe14040954769926a23ca154c26900a2179436e80fd06d60c0c37a923f11aa0abc479426980a20db413487670dba03f418186f5247e49844b2426986da01442f2826901fa0c0c37a923f11aa0ad44b04269855a1da413482a9069e197e328865e85530aa402886a7055a179402e805b069e15243bb862b1c5a48923bbc76112c2242c4cc90b91ab20b3c38585cf078a129c89f4769855a0d3c1c2c6750f4a4872134c5e513260ad446e40518bca1d74028406386da1f9a028c3850bca140402887650fca0aa41c286a7055a0cbc2f2805d00b6005c01087770c561da437c86510cae018c10880eb0ff6242c4718999059e35bc134870b04361fac1cb92a48ff719d415982b5118a238446088dd1ade3de42e787f111a221b40ec476980a21d943f287688fcf0214341829a8fcb0ab42f2834d134e0ad447347778eca01441548385099219d402e805b002e00843bb8ca1243a12547ef87a5041638b446647a586da1a049704777855a15241a7405180a21d962f2849f12d914060e7896c86ef0adc6424051a44a014435382ad014e017c02e82cb06ee0d3c2a4850118961d943bb821b1e3613d47f647778f0e17923b2c05d00b6005c0108e2b1fe208d41218fcb209e195c108450180be246c3b2851112910dde2f2875d055a0d346504051856e0e143d287e51942017c94f85892462057c35382ad0bca19d405780ad014e005c010834d0e221d9416585090b66312c0e786f50eee4b241c786b3092a0844280922500be017402d805104d2086c78d8fed1c223fac7fa8fef033611d405e837700ea2d5a3f2c5e50eae25ca3d2c5490a6625c23bbc5e50eae267a1c2c5e50eba0e1426486a7055a179405680a700b6007c00b8777194215241a68109025607542d987a50fca22b415a88bb01da242a3f2c4c9002e007c156834d0212029c165805d00b60084912821b1bbe377432b824704223b823d2c017003e042405382cb0bca01743d28ee504361d8447147a58f4a017402d88ad04363c6c7088ff101b200c42908845102245e43c0810d0f9f024c8f047a5802e007c084805f00ba1f3c3d288ac8f9f017c7798ecf09ea3bc23e5c0a700be017447382cb0f4b086c78d8fed09ea3fc23bbc5e5070a1ddc28787a519091ece8a386b88f4b132415685e5015a029c02d801f002e0d34084812b03aa312c3c3c76113311dde26482ad0bca029c00f80170eee22dc4ce89990a920d3416588e10212241c15a80ed1de51dde2f2921d189632121c2c5e50ece0e123b4c34f05591d9e156834d0dbb0ab41a78a01093e24ea353d21d093e17943b08920855b0ab41c285e4856f1d742f242ad8bca0ab499a896c855b469432c80a7059619442f280ad00ba0e3c36e86a70bca46943288659015a0e3c36e80af0d66029c165805d00b60ab448f88c90d221ffc7fa8e2f047e40c2156c5e5234a194432c80ad071e1b7405786b3014e0b2c02d8379055a0cc419b8549118a04bc09882b701fa464c86846dd80ba24844d5899911c60de46d842b7815a0e3c05382cb0bca017415b86a7924a23a419b82b523350ade05786b3015a0e3c05382cb0bca017c15b891f1232232434887ff1e66412427a9050856f017c1bc82ad066e238446b8691131a422483f42ad80be017402d902920c2415c7188ff7056a0ab415b88f48cbf02bc02f805d0e1e344230cc2391c01185633e80568c274e1c79e83091e4517962f2894c8be713e47ac45f1848e386a2f6c4b51e7d17963a98945093e486a12bc36304ad178e37986e90dde1bd49ce45df87b64f7a2e0c6570a7b14f4394452f8c62429a242c65708ab1ca437285fe8727160c274433f8dca1b9c29e8d6885ab115455a42179422282c2c98a1c80df315463e806f067e3012037cb2507262cc2032c42700dd003674c800d00c9040603880751d0101be0ee822b05aa046c20e81dd0086016c29780f3090a01bc015912507f61c5c0808217263901be242806f0926478a242c5c105aa046c24290c28b9b2bcc1578c448b83047416ac1dd05aa08aa2d0c57b09d10b5616a81dd083a109c297834d0b42168e24f918c8b43077420e84270a5e0b541a690c28b3b0dfc5dd459ba07213d481a4599a582499a2cac4f509e6411216ac2d52342193c86144b5896a13e42799078896b41ec27a908485ab10740ee80430a5e12d416a82288ac3133c1a2455d8fa213922a8cc130ea6303a29ac7350dee131e26384c5005514be02182110baa4e1225ac4b505fe1d0c8cc43258a26145c54141018e2e0774944861f064a08442ef83690201147681584f51e51141e3ab8c96896b0774192821109670da417f44858f9e2bb493e44699f623eac3068f9a870707e45128382886b0d2c389919e87e7121499e439d82a6131c074439b89e61ae203bc0770a5a27a20d4c5cf03f206a21c9cb410b262c9a1aacc7f19750ce62f185e50fa10ca62f98a4503ea07e455b431b89ea4d32179d0e10d710b4e2f684688583320c01a93ce857f10d4416934c84a71a0432a8253263e46f20fbc5631bda156c27141d389e213cc79e41cd810a1a0c8df41a98c6217c2088c33d243d01fe29f8d9c80030db400081cd022201fc50d8001039a141c03f811103520da41b281d317ae)) (q (ReplayFast.packedGroup 6 0x10c4547490b8952325a484c0d309491a0e83490050c1641c213dc1ef04f50c0e10286830606242437992a69213081418181e50de635aa307c5d30d26183a28ac38b0149144e2898b1f0a2a2c82483c25f0fa1240e1b3801e91eb19540ad476583f23a9a17ec76505f923ce4c48d4b11791f9e7b187e691d30abc56f48e784024b2a472c2b1158d018e864806291c71cd42b9861491c308ec81448cb945a4fdc0fa8ab2914702dc4704627884e189a172c2e5114513fe38a84fe87c71e1c1f148958caa232a156c5e105590c762bc831c867f195c19f47878bb22252080c07302010cae39b8786806700cc19548e1807633e242dc1a510b5237632493e491b303048ef41c581820712427c67324651c869038720873319541cc481b90361114058899b109d235e0db839085270a4c6db478f8f1e4ac2289c5170a262c9a46ac495188523461678b6084d31cdc13448cd8a4e35fa465c3dd2555232625a86638a7e138c29f86630fa10d5663c835490d70de451c414182824b9a313c41300ca189a426c1510add05361b2802700321a9c0a680b289870b9426188a28dc32aec56045e38dc2178a31bc68f1b050e76172839c8c5f18bc38e863710d62132462cbf506e22f0a460c36b1a0e0c140838764856f0adc18148bb836e141245bc20104120adc97643bda56a0ef2456c53f1b3522ae40d8d8c91531f4452748a3829a03a244cc7eb0fee43c244bc7571861027e1b6809e912b0f5c9ef4891912242ca41dc0a9059118fe62f863f064b0c9441d4891893e472a441c4b511031f44992487b8c561a3c3c985fa87fb14cc1fe486f881a01948ff4861a5be04ba42cd2b3073d21562c58cc090a302ac05881d484af1cdc12b40e39b1a49442ba80e326b604c231bc5170c6e31b2317c62f0c7a21ac28b8a7c841f00a400e820e8c6f18dc53d484d909a2a4a1aac3551935213e92884831035213631b8cb4903712e42ba881b01be15ba423c6fd0dee1cec27148418926128c059483b94ee145453c48378e861b42416c387016510b6406842c905716bc411c1b50add13fe37884ff0c3d20369d584e28e1b1d0436846d9836e02ca09cc13924411b5e11393208d3313043f345258a4a1b5a321c0850b0a06421c2c57d070909a634c86fd0b0609a21c9c84f0aa909a61b38268827304e4386404982ca223200fc5830db2190c07f853b039e0e4c2e5804908c6158c00f437789520dda3ebc34d0f5d06a68c081a88a5f07d474482af10e21f5c29748078c9a26d200bc01721b11ffe00b8d5c8a6b005c29a44c7802e131a2ccc0170b31157600b855c8673005c19c46d5802e1b523e8c0170fa1094e00b82528ff7005c44146a9802e1aa21ccc0170731079600b81e481cb005c07247e7802e273216bc01705ad1a9600b86a48fcb005c8c347cb802e4c0a051c01701451e9600b8bbc8f2f005c9ee4793802e358a3c3c0171ed51dde00b93288ed3005c9ae4767802e4dca397c0170e5d1d9600b9212891f005c24740fb802e03ea36ec01715cd0b8e00b82e28d4f005c90143e3802e0f8a216c017085903e600b80f88d1f005c8de4675802e439a32fc0171b75185e00b8d5e8bcb005c6564553802e2252104c017041102ce00b80b28a03005c858402b802e00aa25ac0170d1d0ef600b8c6684af1bfc12b43858d06015a1bbc5cf0e121e5a18ec3671b010bc637b80170f250ade00b810725e10ab61138cb685530b3c178427da1163ebc81183111eb509a610e81e2831f01e413e40afa20645aa056c63112b9029e11a8f1a80bf2a9429c86e72515016e9fa8f911bfa08d47cd40518a96110a010d08d2026182c83f401f831e1b2c0c54017803e0ab400b834b056e26ba00fc7570bc9005e2f2875d002e014400f87670caa016c4b2401f80a2179400f875712cd007e00b801f0d4e0ab429f805b0c96195c4ce834f0dba0be44304017803e014415685e5002e008410891f1041e0d3415b8965015e321433a80ad014e19f430b83bd03a9017625a8f4080b7017c02d831c803f007c1548051014e0b2c134805f00ba016c71688d5063b14fc8ce42698552007c1bb8051055a179432b834f015e0e1200fc01f0bca12544b6401f86ee0aa402882ad014e017402d82cb003e18ac71688d511c62374057862d069e197c470401f8bca1d7400f40af80b614fc082812a803f0ab4028826906ee007c02d853f025604141a785530552197c07586a70bca02bc0538501063a0f142528d9f094e1d84471896f121626641678382863b09a41548377055a014400f831d0a0317943b08992863b0aa4156837700b614fc0958105069e197c07586a70bca1d8418e401f80b6007c00b89650a920d34084812a863b238c48589990b9e0c721bbc2a90bca140432f83768a030adc15485e50f0e09a41568117015a029c0ea8501264a1a9c15481250e7a1b9c43086dd069e106c65846dd855a0d343f287cb12e1140615480510bca0e163b089608553179402882a90ece42a2154c53f04d202b4053805b0dba04149f5812a84d31d941348051055a017415b82a924d20e146b2865f0a02240c47988d511b207cc7d945018a9202bc053805b01fe4b4409581cf09490e161a680fd06d60e12154c2b700a20ab41b682a9069a03f41c2c30312ca1bd491f42a9856e09a402880a700ba0aa44818965070a) (ReplayFast.packedGroup 6 0x1bc437980e8912f152c2d3440188021a62431d16d2441201e10d87cb866229b415790ca8e3718d4158821b219629b237bc37f0d1514d638788068597340416543c189e213e47ab439d8dce363a105c97d04150cee44b8cd8841730c453382b1159507fe10381ff0055080630c833a829f281c56d80791891013e24f867907821dbc23c91d7029e082c3b7929b009e1bec2eb83990e661bdc29a81dd24b9053e33c83c10ede10640a790fd253611e48eb841d07661c6c10087cb073a0fcc86a86d084031dbc94d871b04020d3c097471b809e0ecc2eb87330df64b7c0f6c1df0055053e33c83c10ede4a6c0f6912503be101c93a841908f2475c3e5814f108214140dc93270e36045c866414f829e2102121c24310c6391411e8e1690c7095411d901a8487411c71382431fd916562ca90428e9b405c2798f228783234c34f83c083db11e43b791d70aca117c1d981ed07e64f9a2ddd0530b7609541218fea8b77389411e8e14850f228458e420b8e2646320f6c76f2536013c39986790df61b3414390eb03da4a5c10544d19b0617642eb88d286ab016403a846d23550af615e93f7162607cc565431da072403411d8e3c85db1c3c3248728859b3e7411e8f96846708cc4aa4003892e000c136c49f0cb24632125c95106aa3232001c49f21a609a445b92830096011c869826d003a0c741b38043009e07bc8c68e291b8e105485e874d1496143c42081430006062c94b83610376310416686e904960cbc17687f3107e218c2dd8beb09a20df22ddc7550ec644442dd48b78df619e445b90fb21a522de32a81df04da1dbc02783d525f2128c24990d313ba210433a88b7041509b60f1826c94b7308c52ac7551875293e98785b083531d4c5d2411183520442524d0d504fe268410649c1817e0a749c849a7a2f2207c27c84731c3e496a4a8c35512a1116e22c845a8b2b165479884f11e59029e05389c1149208c44d384f51bc9292670284f51bc527064e08247047638da516ca2d056a0ac45624a2d95b20abc5ff40a7945a13d478a80a71bcd166e6448757180d074e2cd8f2a80bb074c02e4a478eae2b82522c0a905950a5614a82c69473291c5244a2f8ec629ba474c8e5145e29841598a8691cb23a44728c0e938f086c4e3421f843e08d67f28e4f046a408a51ad31323c928ce7ec8249207d28c695184e4945b269c7e348e9856a23a2515ca3100f229c2512cffb08e64002327c64f0c4925f64be82af15d125f651982b3153904a609981290bf522962c6897c87c74c7c015820707c5176e34085db03fe1802043c047010d16662fd85fd009e16620c6c5850319186651286191149289630c918c814318ac0508632943b2ac43188ce480ff01fc40d491b9236286e557875714d5246e3a9876114dd232e3b18a5e8c330cbc389919488831d54609424b8cb21caa122c75f159d08ce119891b0c3237fa119c2450466092c70843f788820f4c1fb443b8876345a27fcb3f165a2c8a1ffc1b526190af62f488ca81430ffc15e929f097e028494884fe943302c435a46d5942a1b5236dc6e30db528560149172942309943974a0b8836108c2704a099d4a183475d4a05a0fa183480848d5892e23524fdc497188525f62c88a0891a30b44468488b87be13a22a7c5930a9d186e318861a8ecb1be444545c186661d921a1c64f12f90c0e1b48302867f0cfc2e0406f80de0d0a4fbc23d1db921be210886e8ff70b7c3fd47ed85a21fb434549f1a61e16ba4f7c6d10312108c27249e9893e338a4f2c41d13c7046c27448ab845e38b22aec4b70a56157240dc8ab1b1a366c1d9881a93bb0f841ea872e902b03b440a937693b3192c95749d38e8a0a6a4e8c1b50165273e38a832a856f0dac37985d90bb60ada11bc5730ad5087e10f824f046e38724e6ccff106d272e2d190c285e31ccc17849bf8caa4aaa4ddc2431fe126be05492c688632f042188bd0935702c422249a79382385c1188e26818b346c062812a8aef15dc0c649a3989a328c2188cd2933f073c0ca499d9a4a04aa473cbf3187e10c460e42d986d60b644734293808e0a4a4ccc3c5227d264e116927d27791e4e3b18a60864b0c9454b8a890a2229fa31bc7930c6d07362c281cc931b1d8466c4989a32633224c3cc8f18e2144465f437186e24fcc9ff497d8d461774956497986ea0de45b041d9878e44cc0ec4973a066133c77749719cf60eba4b7c757184525b64b6837f06f22eaa4b6cb5106ea2d9a445c4c11115259e304860720110f0e37386e507850dc65ec8c2b06e22e62153cbcb054e0dfc5aa8bae92cb11d41f64963912227da44bc753112d25865e3895da5ca0dd41bc8b528b8b171402b495996f6255e3a98b768f231ccc3c84951a3de3292401c52707a60fe421442a598fa0a94401858b1931178e14d86770d550eee1dd8508880310042f1491192222aa24a6c54d1c911a667b18699005525260d891f2928b1124052915d224e20ca49dcfd7202208d47204935926a18243059068926b3fec3039004876b0ed455645f18be23644704823b1f9517c67f885f11f7524ce71a8933047208fc71549339c3609447f84925924a24cc9a38f3692670c341848f3e924b36bc8064311930e403c79c8311200124861148e4c923f09fc876491b84a2092c11f8fb2923311f42e543bd8de21b9c1de491194e6))) (q (q (ReplayFast.packedGroup 6 0x8247fd8a93081e3ffc2888517150a499454f40a9a0063a6c3bf877d237601ec7da85eb0152113424b803990fe00e41388fe9107602ca054c4a511221adc66d4055808a119c0c48d851b0e1192003cffd01f23fe403d8f1d00aa108c20884271ffe3fec70984f5006a0ae4069934d1d36209441482db21be1e1422686b927ae0afc7b38f950a9606b400340559e3a3ff402a80a91ffd015607c8ff9023a103c7098ffb08da0154069934d05823a6c4128b030482437c0d791b480ab103c7fd846d023a384c801805500ea03e47fc84eb09f240040ab815f01fe04ee23e80351ff6015403d80bd0336276c9228d210ef624d408f869505763fdc0598373036a04ec7b3415788fa103c7fd846d01f23fe408e8e13006a400c1d4807500f60b643bd881f102e4e34302893505763fdc08c8f9511b23fa468c86c70cba06ac25240a99e3a143c05484eb09e613d48008ffb08fa104c96b813081533c747fe80f91ff20bcc2098ffb269a208441291bb21be1ae47b380a902be05bc0b98f951d3600ec05c924c8153104c7fd934d104a437c35c8f6701f23fe408a8f95015211342278d1b1d3502a69a6882510220afc2a5889102ae14840da80a885e7143c78e8ffd01f23fe403d8e13006a0ae416c877b22f21ae47b38d2502610b6670980690efe2c0c12091b51d350ae607c8ff9006a057c4518e9b02fa05cc7ca8f670f664f5a07cc011009a106420e840708363ffc7098ffb1e3a13d407c8ffd01a64d3474d8825278e437c0d7c173032503e67098ffb1ffe3c7427a80f900f60ecc23c83e5094a013c0e481af02610ade23e922a83ff045470941cd859e22646b740ff82323e5207cc46308ae3a6c0698ffc81c71ae478e401181c63fe407c8ffd07520044264807b0a7e3ffc07f82db1d3600ec22783cb1032207440f87850efe384c2098ffb06363c72086c4131c2503e6793801100f611e425280e30992143c6cd844325f6142c0148027003a0e942708ffb01f2043427a8f1c821b062474d8ffb1ff2043421386c31c2640143bf84750ef6207c641410d83123a6c7fd850f085204547ca83452002230c9a78f671fee0c8c78e81630a5a23da071c4dd09b6107408685ab08f207240e68e2324a2054407141cd836204c20e4c07b0165043620d9003083a384c008807b080e3fec26e8fff09be136c02684c91ffa0434800847d094a072427585a710464c320e4cd851b0e4d3406988291d361e14365879d037b1b347f4410d875613c41a280d31f2a0bdc74d40c9a7a6147a008c53f01923fec1ec8ff908a2366c2098e130dce1cb425b8f1d021a00447ca410d8746400444882a4819314fc7ff84c901923e540de8ff908a2366c1d384b7068a400424685a9032e06d47b38f1d01ba13d49ea810c837b115c7fe80c91f2a14fc7ff844d09923c7427a83ab068a4d3415f9001104a152c23e85ad21be06d40c9c6b91ecd032629f8fff0192118c22b8e9b1ffa04540c6ce131e3a035627a80d3a7a21dfa064cfff1ff211446cd84b707460c4c8008f671e3a13cc179877280233ffc22684c9006a4f5c3bd877d22f21f1c1e58011101e13cc2d39000816b04547ca407b816a03240678e9b1c2600bc8f0807b019e034c09840a98b6a400203dc0d31f2a02142078ffb0f021f143bd917900f640140678e1300a6034c7ca80c91d3603547f480b5015211b45128ffd0b7e06342758f1d0d7223b47b3418d8b7e0aec0658ff71ece0e5c67d40a98ef6207c03888d91fee02a427582bb02934004083c9a71e3902a61f68c83269a0e947fc8ffd08ae0fca03dc0cf1c26032474d802f016a478403d8ffb08ea041c80080d51fd20a840678e1300a6032474d807101a63e5405a877b01521a540cc8f6680f701ec7ff8107200216fc27e867e820f034c7ca819f01923a6c0678e1308ee03547f4807b1ffe05247fc80531352465c6968423200501ee06a8fe90542033c709805301923a6c017807101a63e5405a93d70ef601ec8008477033e1a5203dc0b501aa033c0648e9b01a63e540a48ff91c2600bc9eb818d0efa46ec8cb80531fd202a47b381630332228c03d832113523ff41388ee708ea43b40258ffb0cda199c110928281531dec06a8fe90542033c709805301923a6c03880d31f2a02d408380a908ea11c47fd8ffd239a159424790e2831b1e0c3f4877d2376465c7f482a11c26014c1198fb516fa00e41ca82731dce113c0af816305723ff47b381bd01be26a446184772001052606a8fe90542033c709805301923a6c017807101a63e5405a84071ff611d49eb877b020f1a54042c19b1e39020e310862509121ac2037c20d058e3f3a031c6fb06da018c6da864301be01bc3468f79229a09ba031c58506da1bec3c8806280df01bc2eb8d6b04c200aa037c3d70875018e041806f03fe0214083865300c5021603783e300de0724042858506da1bec0788193028e05241c681cd0b5602940c641ff839e27ea083c0850b0a0db42fb81ff190e0732037c0850b0a0db437d80270f0e0f5c1a38d1721d20efc213818d0392073c39b86e3223e4ba4860850d257a045c3d687a10e5a01ba041c681040a0c0c04182b70c02041c1eb82d90055255625580ed1db517c6672875319c21d5424f8cbe8bdb277c0768b80814f029c2f8405d80ba17b24a8c56526cd22de23e86d89143) (ReplayFast.packedGroup 6 0x3fec2098130815300d49eb40a1870a431a04bc097092a000a04bcf1d01423ff42368096814301ec00382db1d360f9c0088fff000616cc78e84f5012e28942e18f9501424efc7b340a182261af204bc0111ffe01347fc80030b6613d4641882510222244290407d83663fda026c0111ffe001c2038ffb278e3a6c0268ffd083a0632026c011083a384c1d984570d3e001c9e38e9b080e3fec0268fff0efe1dec3c09179102201f426483e508364a6c04b80df1e3a3d9c27a86b8812f0824084407d80223ffc00185b3271e3c7201dd3c71d3500462a28002800f00447fc80071d3605f47ca81731ece0664001815f0b6600ec709803500a702f44eb81c28077104c0018ffb092a00447fc811d1ffe001c74d817d1f2a05cc7b38199030e01140af800300f6022c88085b31b0a361c7f480c103861f0c8d3877320020a3c8624011800e3a6c0be8f9502e63d9c0cc815f0006004401cc41d1c2500462d980bd03861f0c8cb8011274a3ed2008c289114d001e0088f6700763e5401c8e13000e3fe4001805300ab10647ff4053816e057c2d9807b0efe1e043e281c3132206748008ff708fa1aa2008c03b1f2a00e470980030b66004435e403b839e000a01cc007005b10747fc4007800e02dc05c80b51c25001e00180071ffe3c7408e815f0b66384c2e48f95075a00463e191970efd001e78e850f000e13d42798ffb2002000c20985c30261001e001803b02be0044412878d000e01f47fd844d089e3ff4285854b00723d9c0d0802c8073057c8e6816f20023e540f3810c8023057c00185b321be1f1435c83ad1ece05bc7ca4007874e00ec2d98d850ee60fc41f6934d2002181423a8ffd0b8640147ca83ad0f861f048c191bb0d7201f47b3844d0abd000e6c28d8701f23fe4003803902be000c226845d1d3600ec0068e13023a104c7ff8ffb1e3a13d4008807d0f16460c35c8f6702ea116a008c03902be000c226800708ba3a6c07c8ff90076003470984131ff604747ff8f1d09ea025c05c8c831f2a20940b790df032500363bf80b719ed000e01c815f000e11e403d84a500a63a6c00684270d9e384c7f4888d04e2000a006c00700a63a6c01c8011001a3e540b7818102fe046408a847900f612948668fff1b0e36143668f671c262c0c3bf83250ef613ac8bc80e2801b400c003847900f612940298e9b0072057c07c8ff901423fec1d3800d1ffe0474709877f111a1dec138881f1b8240143638fe9000709cc0018fb4801b03e47fc8007007211e403d84a500a602847fd83a72006057c2878429219a3c7427a819b001a14144768f670d721e8c3d5916310524e6c6e0854b200a19ac961400d80223c740cd8ffb09ea010407c8ff9074e01640298e9b017200ec0388039000e36146c3832501fa03c402a80a9171e03747b380cb02ea05dc00681bc8153075c0f8863704223ed2050ce9b02be103c2098fff1c261dfc0f3878120021f148e68f670b721af202ac51309fd014e01c800708f2015201cc00700f600e422e82da8073001c07c8ff90072384c08e842708263ffc8018ffb1e3a13d408a8f9500a63ed42f580a1137e433444885b9197102867da85eb074e3a6c01d847900f6129422683cd1032207c6e083f1200a181469b40538072384c03d801108263fec08e8fff1e3a13d421390030082001c23c80f91b0a361c02984a5014202a431f90cd192a18ec31a8c8b1ae2261a079cc0b0c623022054d0cd06490286932923127be0284319929d077a1f9a029c0391c26104c7fd811d1ffe01ec0088f1d09ea03e47fc83a7084e400c00386b7219a014c192850511da3d9c35c87a90f561fa44148dc1200a17943638ff71fd2224c05a40538072384c2098ffb023a3ffc78e84f5084e400c08a8f9501523fa436380530c4e24d48008505190102a601c8e131e3a04547ca8e9b0172104c08e8fff00a600360cd8ffb09ea400451289a70b6a00343df82ab038d014e01c8e13022a3e5408e8427219a104c7ff80112006010474d800708f203e46c380530ede49d40e4862f0be206d43188f6702c6287a029c4970e7e234c2ac8029004e0bac30a8637041d00e674d8071000e11e407c8ff900f6014c3bf80b70ef6465c40f80a9084610447ff8ffb0ee60e9c800803901fe03cc25286cf0d863fa480282a108ea46ac6418197056d03fe05b806100f63ed411986cf094a113443f81f51f6d00e60548e9b0efe1e0c3f4877d2376001c23c807b01fe3ed40ab84a5089a00e20abc6b70d9e1b0c7f49005054246b207fc0f91ff210447fd83a70efe1dec40f84231ffe001c23c801100f603cc25286590d860c9480284eb12c903ce00380111b0a361c226887f04e2112c17d845a81533a6c003847901f23fe407f81ab015203e40038479002201ec0ab849709a203cc68f41ab804e0184003847901f22c0c12081ab092e134452484448357001c23c801100f6055e252844d10fe09c4079844a81ff400c74d877f0ef6207c030800708f2004403d80ff160609049478157094a113443f82710591055e025800701f23fe424b84d10d8e40149e08ffb0772154c94140ff9d36001c23c80f91ff20044054804b251e03fc2f4815710fe09c49414157878e232c53c40ffa0061dfc3be87c7016e3fe401d847900f603fc22684a50d6e13443ad8cda81ff3edc1e883a5074e)) (q (ReplayFast.packedGroup 6 0xe4019883b24021abc90a824c807700ec01f8e51048e3f9a01fc2550492383a01dd0551c5e093c7e84039882a00cc98f93b90baa08ac448929b076a0b4c356824c806700cc2098533083a48c46c1402d8be22f9c0164033882a430a018d3610d0500b67b0905e801b0b347d24003807201340298fff00063b9c01d8e13006200e40168f95001a3ff46c28d870752133c23d8411200600cc7da803f0efa1dfc03482d91d362c0c0c18047076e0a4c2198466807f000c77380531ffe133c01d8e13001a3ff41d480390062104480180331f6a00b47ca807b0f8e450c1e5844d089e3a6c419815f02e200fc59d4053881e00e201dc41300733fec0168f951e3a00e401d84f502463ffa01dcf1d001a3ff47fd934d00063b9c41290df16721ae47cf83071ece35147fb40399e3a3fec0068ffd00063b9c7098031007600e49a6403b9e3a3fec27584f909ea40047ff802d019a3e5201cc8251052437c3c287cf25fd00b6016819f001a3ff40018ee700723fe401e803b016a10942078e131ff602f48f0919706a900ee01680530076384c20984251ff613c47ff403b812a000c77380391ff200f4016803b23c21dec02a81071ff501560018ee7081e02847ff4053812a014c70980031dce00e47fc803d001a3ff4016846f23c21dec3c0881f1022320c7fd840f1ffe16d46e64053801a3ff401c8ff9075200b40018ee7082610947fd85611ffd00ee86f8781012a000c77380391ff200f48f0403980aa00ec016819f00063b9c2da80390062014a01dc0031dce057c0b3803a809b101c7fc402d805a02d201fc0db1ecd00b6800840f1ff600347fe80031dce106401684eb269a022478e402d801a3ff42078ffb08da01d40018ee700f63fe423e84250846384c80180b3036a3d9c78e81610275004641585a6801b00b420780851d3601347ca80031dce059c01f8ff9007a00b403e844d00220034709408588ba0212044d0e1266502160268f95005a103c03e404d805a103c7fd803f1ff2000c773807b01ca1da48008a251ece3c7427c80db24b608943d5403f883200b6045802d007e10347fc403f807e057c01683b9090203747b38089200206940018ee701b6021474d8fff16761e6c08f813d0a961174221403f810a3a6c045803f00f6497a016c0851d36022c01f807b24be02248008fff1ff6022c0018ee701ba3d9c06d815f009a00b2045c089200203747b380851d363ffc03d8d851b0e384c07180bf017a3fa47ca847908ba03c47fd808b02be06140c180970d9a4f32045c4f100063b9c9e388911ff2133c06487728113021474d845d0906000c77380dd1ece036c0428e9b1ffe01ec07b8ff90112023404580c302be00747098b3b0642110c3cd80930a963052044c0031dce120c06e8f67010a3a6c03d8089003a00fc2218e130a961f340728f94811303dc7fc848300063b9c06e8f6701b6021474d8fff00f602240af8b3b0f36047c05a8f95030a03e4223854b027a068478e40f986da361496d40f7810a3a6c03d8d852282117c18b8d3f06da4b6a077c0db02c203bc3ca40dd810a3a6c03d8d851b0e11e422e80f7200203740af8d1b01124a4c70980e3003a02fc05e84451fd23e5433b82970b8e349206ec0f90ace01ec0428e9b01ee400422e8fff01ba388c0d68d1b278e3e5470981e71ff103e603d80851d3603dc800845d08f23ffc0018ee726921184285844302e23fe47fd83a50ac23e5207bc45d0aca06d44a880f7004e00740ae8263011502160428f95016b02d47ff40859ffe000c77380ff1c2602dc3bf80f91ece0594190808501963fe207cc0ff1c263ffc3bf8781102203e480080031dce15942d583a31ff213ac26793c881ff104c7ff841d084e3fe48018f1d1ff6000c773807b09ea03fc80081b102124a5400b89348213133c9e5882481ff4d54870877281f3384c05b80e281e33ffc0018ee708ba3ab42858d8d080e10442098ff920061dbc70984cf017e3fa41498fb51bb617ac53d40e39ffe000c7738e13006247843bd917901434d5478e408580063b9c0b280db0ef6047c09e807b034a068c8008ff7090619d2008c45d01c63a6c3c5878d23061f140428f6708260042042c0b900063b9c0b38199179e1af2008c0031dce00440da856510ba13ac9998f1c80233fec0018ee72002067c00892ff1e3901f603e84251c2501f60788ffb00063b9c05e80f90ef61e0440f87c500fa057c0b38e9b269215940a4407d88f201ec20c8ff901fe129421190032782401436380851fd21f94050807c81ff16cc2df81c3033e400207cc0bd0006297477340f180063b9c2128e13006202f44eb84251c2602f40018ee71ece06640b08ba081c7000c773844d08ba20bc74d40dd80f61f92002c19900e6016423a80048197152c2d540b58376000c09640a181822bc204bc0031dce036c23984f110b6152c2d58ff9009b1dcc95f8b3a802313e478e40078dd24642001cf1d012e3fec0268ff900223ffc00380030b6601ec05080df1ece032c709803508220b643bd878122f21f141cd9001092a170c16d8f950d7a3a6a050c0a10169032e04b84131ff5028600180a10b864002050c0cb1ece00447ff80030b6613cc1cd87ab21be212c3c0851b099207fc003800300f6361c3bf8e9b2256028416d40cb816a025c7fd807b08f61ffa05ac011012e) (q (ReplayFast.packedGroup 6 0x3f4970828b050a1be47bc857f001601cc038926302e639e40c88e751cfe072c0e8817522be39dc1188179002e0c5c743889d1cf905e63cc86f901fa3de439f88d3098a08da0bac36d0f3203f4970828b0fae040a0b9c79901fa1be47bc817302964b0c47c41738f3205cc2b288f882e735dc4bb40fd8c5245345fe40c5a26e031424a836b01fa15fc4cf8d9525f200741a688c081fb03f4062c0c7092a312c4c285430afe4b841b3849f092205cc2e5818302ea05e40da812b084e104c99787290b621b942b2846b22be03120c1c54306ce312c0c18187018604aa0c1c98500e601c408090b71a6e39dc743860d0c1239fc2088e8482e7124430b4165893e1d8448641598eae23ea088c6bb0c51040e06392e081f701c40fa8d4d1af209da072cd750c45031603a807117723a7a05ac07300e200ec0768d5709a61eda040c753187101fe39b8514805b077c14d4025994e000425b8669004a240446688ad26da1d0403f873f005a02d42ae85db079e020205ac74100020fe41128a150103062414d402d805a009429284110d3a4632016c4b7194e0094081937d0a4e2334456807f0e7e4db4292917d0a0a142423e8711078616b448388d7063e0a8c4488201005901fe25b802526da2334293810304c201fc1a18531067215741fc8183010208bc32f8201069e22ec44882630d9e00b2040c025119a098419c855d258a19ac012807f01ca24043a084b726da19a400081730d4101fe05a8025119a03d425b936d0102149c081811b22fa0ce403f822304c609842ae82e710061d9432d407f804a233407a84b726da020408186fd069e1c4496486d4804b01fc26f852716ea0f4c25b8669194e009403f857504c200ac26f857b0cee4434293885123ae098c062866f129242fa062d0d70ab6228203fc241004b04441e984b70cd20094062825f00fd031608281e4816b07a4861407fa21a149c0b28081096e1bf48be86ab194e149c03f844911220f741e281030e2202d2012c3d3096e22041e988a9022205941e983dd096e19a488685270206000437e874109be08fc07d917d04de0094062871110a234ca062c001096e19a407d910d194e149c08186a7098603148b4829b1a66197c864411187a60f7425b86690a4e1bf408881df03da45f444180250e224632088c08102ca0f4c1ee84b70cd2149c37e811103c245f41fe85e705ae0842088d10d0a4e01fc08880f5264e07dc0ac929f035a103409541118e2a1c44653910d0a4e01fc224810302ca0f4c1ee83c5096e19a401581fd112202d62f88be704020d3c68190591222268c4738111016905c612f802a82cb149c20388bb02060e3a040c527194e040c00084b70e6e1ccc39c86e30dd61bbc39a873b108e24041e98449014a4714893910d1152059416d829b21ca4df404041658e661cd422480a50e6e05c40ee83910103020420688ba82071dd4203852b02061c6425b86fd1afe138439d816522721f4211fc8cd07be00aa081c2df05ba09bc11f82df05c2040c124802b07721dd2124c24900021bf412684df25b5093611f86f302060b7c17092c50055040e081824984920f7c4664249847e0b7c170802b05322332120c0010dfa4b6a11fc2410e3212dc37e88cd047e0f7c17842418e660ce448a423f8e3214cc2039362844b176498b41e384be078a0dec4eb042e16440de420f845e0932104c48713ce194444341ff97be1d4c5ee41f18bf208320f3c70b10be359c30884a708090096012801921ea0caa021c29b00860f3a0ebc21b0666068a0e6c33305510726545875714c1071e1ba8b6083871d5c60541bd8b16284a0d7c1af047208fc6f341af9bca094478d41aba1aa268448f41a9843606720d2c9f50ec6285a0d1c2cf0e3d06863878ba2833f173c2e081f90c6246120cec993000506660fc85f4813f15fc04f403f8cf200fc323411f8d46047a0c9c49710b1063619881cc830b0ccc38d418389760fda0c0c61926bd05fe30c8f9882fb186452941778bc21b5a0b9c74113dd05c639a894482cf0114432416589820eea0aec12713c9055e3988547084e04c20a4c7370baa1bec340931f01b6273c34c82dd080104b632a810d1ab6310496e86e50e1e10bc1b881ef025a052409ec13d16dd052690787eb0fee1a2c9fd413d8eae2e6209dc27f23ee1b42096c96f1981047e338864d023b33fc36841138c623a246d3860e821f0f548cc410d821a186452892cf1481043630c8b1116de0cf457e4109865e184a083c5cd155d03fe15882b314dd03e61a6919e81ef12643728a0081e3282476540e58bae262a071c57d0c81037684090391c7a41e4806846d138103568418f431c823adc83e80d5210d036e98485fc819b15ec29b40c985ba0cb205ac43117c10286279909a810b1cdc042409791c238c2023c045008e0022018c34f006101a60348a56812b411c80d8f4f1f5641f49248e4481271bec21f408d857a1d5c045c32915422bac0f98b4281130cbc3958200810b1bfc90540318062000a03ec619175206a430c8ba90eaa127c5cb407b8c321d545bd40698eaa294202ac761174d014e71d823b2061013649e8e3a807f102446e403b98d62fea018c0310be100ce20a85a3082a22441da929b0f1e00ca01cc7a523a500ce448929b082a0b4c94d8033007238b401d810f0d5e122c94f4039a536) (ReplayFast.packedGroup 6 0xcdc08c897303a62fda08cc0f90472239427a8f1e822304cc07c811521920442085c133023203e4099812302220b1c1b4807d065e042c18282950b8a3322099c0fd01f204cc32b90c2826703ec07c807d066e0a3403e80fd065e1524098841702122494328813301d618ac07c833700f6055c58c8c39018a173c5ff81591312303a0acc4ed0a220764613849517e1055e03e80fd065e1524098841702122494328813301d618ac19b8753030230ec062821b0b9e300c0af815702b2304c276851103b230ac24a8bf482bf03e403e8337058e2b4c1588f1b06163faa0acc71109821422049c4bf0125044603e81af061a0c2c088415782ae0da417e81fd0ecd055e1b48203221d047e2ce8c44822338541288fea821b09145644105884e03f2081d1950cb5008e923802281fb135c07dd0c301f3127c8c6832f1109031e30c832f1a02491c033407d818e224403e40c78c320cbc2a489eb018e2ddc072c757174d031e30c87610ea62dea03dc34100f503162a080f9020a1b9c37484e30e8a36ca03dc0c5018e0ccc19e807a818f0ccc19e82e90c320cbc0868b7b0a8e433430c865912ad031630c833323a102d6047875506f902765368a1a813717441f740998cf2446a048c1e30e5d023e60f8acd093e2d22043c34d219901d61b4834d033901ce927844480e301c411d8255204101c64dd904e80cf19d4098404785164a0a01fd087201a08f481c402588321b1c1c490fc802f11f44e8400b808e023a003c007093e005a003c0070ea21d644d640098ab20e7a003c00b119e002400588ff007e244c00388ef00e229b40f987888013002c01f8913000e23bc062807300e20d344a780090f721ed437691c923fa24a413d87ae80130094005807300e2495c49f8c330016233c01f8913018a0d348c8870f130a086c374894f000e002403887dd06020e2c04c927d1d3a021c0ab403f8016253c00580c5266a0272005c00702b2002c3ab88ea801701c4157800b012209e2005c025037e002c062803f03e606ec0808164807f0abc0338025001201cc03882750fb61f7c3f787bb1a9602440dd80751aae0cf401f82f5123a245c07591b701f9024601287df0f7601cc038816a80eb01d43ab890e80eb0094157807104ea1f7c3dd8d4b00ce03143b0834d012201d43ec91c9215a1d5c4d6892f107a0d8c0d4898481230cdc03ac91d093e248a033c76100ce024403a890d03e6286a03ac0c51a260244033807503f607cc46f409180ce031404d834901221d8c99a88da812307d4048409b8eae26b2033c0c5001201c40338a1b055e09d43ef87bb266a23ca033c0c500e2019c1a492d52422261431580910b9e4b4c2f740918eae265a033c06702dd01d6463807100ea26143f0890480eb001c062811f25aa2c5c4638905055e03ea033c0c50e26009499a843506961cb42878763016900fe19882cf00e20abc0f98066804b00244598757117d001e01f80c5001201cc03a807124ae02444bf88bf131e00944b48d4710ae1ef46ab816d121e03ac1b4834d000e36ca012d2570122263c00488bf007e25fc039807500e200944ba84b10aaa0e4c42b81bb0f7a05b407580fc8123495c0488757127d024624f875712a6251a02bc70f0c9232c201fc03f012200fc02b890f11c6254c4d64057807e024402b803f125e0d9417480c500120444063889e80af00fc00488bf007e253c1a880c50df200240888057013615d44c785391b3203ac072890f06d20e1496d881a81cb01cc07283350c32249a04dc057007e03140398071131e25a404d880b0f76355c0b5890f037604061a681568137031401f894f00e615b499a892680af00fc3b1894e807f495c01f8677018a1be4004811100e601c43ab88b3127e15cc6b08057125223fc311880b0f76355c49b8c331b3100fe01f8757128500fe04d8953007e04040af92570205057e039892d06ae251a081c07302060d5c49f88e311fd040e47e88e31ab5040601f809b0c461d5c494403f8136254c08180c500ea202440588770f7635343328985020205bc0af892d12561f24689803e820303140808941132a352c471898082031a04080416f83d624320afc0c50e1e01cc0388d5702be25044ca895b1a961934552898082bf0314039868126fe07bc1ac832f107a05f2081c0c5001201cc03a88b1117222f4081867d101221dc6a68665116a2614329937f0e1e4eec04481ef06b222ba081c00900e622c41ab88b281371d5c04d4101840a4dfa04dc365018a00240888953128e2e142b9809a81fb15ec29d873d264a4f1c2d585cb09ce0402004c009018b252c3ab89b08013002400b409d8eaa24fa04dd257127d02661bc837f1251005e92b80168123495c4c74017927e002e3ab898e801303143cc836d01fa4b841478547002e040403a807106da1e6407e92e105163a4c1428ea90afe09c475e815f1d7e172c66681cb02de1ddc761800b1d7213c40488e9f22be0024081409180ea01c475c8091013a026404d82311a3a204a005c091001601d4038847b0822478c760895f1d3d057e0388075002e04041b6879901fa4b841458e93050a3aa413881731d6604040da807100ea15fc2d9815f02ea3a7c0e78e8b123207148f18247019e375a0bac5b302be01d403882310b86071474541738df2099c6a2835f0e26178a00bc36d0f32))))) (q (q (q (ReplayFast.packedGroup 6 0x36e03b87468193125406440d78716009c15383710dc2162c84e40c991aa1a5c66440b980ee358200ac015018d02d638789b4803f44d437a8541221a160c48181cf003e23e448c8a4e814b02d424f8adc8133086c0c6409380ee038a047c5cf04d50226448852280ef1be490490c280e30b1c7e1404fa142428c2a68f888003194c33c80010a9222146c9834d109e43b2019c4f10be500c65178a98804f0174081802181fe0082012c1bd042e22945074019871628e402e81c88003000408486e525b9000608486810bfa009414886d108fe4e0c20e8001080e0db43a28019040a00cc98f849f01ee0cfc20c84a30f921ca411586e70e26094c1c58099009e15bc0088071054e00c42dd8a3e804b344c3408109270617f4102801901260cfc04487350df615dc96e825301ae4c7c387822b0716013c37392c90a96135c019871d093e1adc2f484070832107424984a3278e02642b880270d8216bc0128197264e03ac083838b00ee28e404780d51ed2191443e9163027e218c51e8511147d01de1c589bd0b76090c6e98077054e25841f58163017214447b88f6d13ee3e2204cc0df13390226340810901264b7404486da8127006424f810915da105434093690b4e0e2c0494071871601c42dd808f0a223782047c0dd210d01c651c89610a221d540389305011e392c2a68df0812721040a0825280731d5c54540338212127c3408019007217f410280328073006408485d70131006608480390dca175c395834d003100e608486810bfa0814131801880630ba424f80310ec600ce689812c8063127c6df40278032042498f86810df6009c01980b1036e00c42d29131014a1054100803911222f9c1a782290006417c04985d501b61a62049ca190be2182483040398df616643cf85d5045500c600c8109006606d40188027093e1a042d387350b4642bc9d8855704a603a40758aed110a04b41978c410eaa223c6e387631b56304a019c49f261a009c084849f0066175420185ad0e6a024a019c1090032009c98f85a30e221cac11582a3071a0cb2018c109093e1a043a2800100664ee430186f108fa00c2019c1090d020a44368847d0066175435a4033821211f40008745093e4e0c34f801102120004103931f093e131c2d340318d3e0042013c033004e00c4379868104a6038409440318dd228041cc834e804f06c424f930c803300c41b28109263e127c019867f0b4e094c00c8027116e1e5a019c49f021210548c6403180620424019810900620524340813a80631a04084803101b64e0c2fe83650e6e4c7c1ea80c900721a9c12982e301ce45546e1937c807308ac8929175007103260848031270603242d1870f05da102432740c9821200c4340813b0bf900c608486810baa04ec3728031021a1cdc37d85d50de21bcc93d889123ca094c0a980c901be127c44a88f501fa0804152834f1a060c442f68ef6821b1bcc01891e5028e094a044c49f067e03dc2c34031806202c442040318de6175437287370df647a42ea86b50dca042434086d105861a24416889101124b74018410b86ca21443ff81d5146a0e1c1b04109893e46e2007c479001d041e10281070eba1d8c3b087570be227a40968cbc820f2954611849f187204163a98c3a8207070c64840ff92ce281207ec3650e6e2e1424f858681f7114c70340f9a11616d47d240a38cb24842041c5dd0d461f242078fb880fb01ec883406b8f262a0a00ac59311d1001e003801480cb001c8ac4049800e45ea01cc5d50c9600e4852905d218500e6325806500720f8438b86fb0baa05dc30c804910de1e842fc887b08322182032c6190e2e012443787a107aa0f8436e85d50df61024430806b1a5d012632585d50df61c5c44489d9026e4a6c39c804908121034430868f044e020a024c5d50c964a6c9dc89c5264100e630c864b0146419c302803908fe01246b8807d231e41b49c6882521be0f841ea85d502ee36a437d868f00ca1e9203ec5d5214a01f2024c0a30c96012494d40a38baa028c33982208147186432580391ae2498c836861d0c9635c42ea85e90826101c71c92af2706429483192f91d623b64581883b014500e632586191b52175438b862125120ab401c84072706271201cc3fb0baa192c3108d710df619cc33080db0072131c28540658c320c1c06b80e71e7620047ba40498c9618642ea932100ca38e40bb8da90df61c5c339876f01b6043c3fd80390d1e039c19392df1eea49bc17f8ef9109e48d413880491d61031e08380ff15a60ad451b407d8e2e1ac430f407b8c324df403d80fd0ca203ea03dc0f9218603f403d87230cae03e4197810280f701ec08280c680f703e403d8b4b065e0444983807d0216249407d80fd0c320314097842102120c2418589611d9a133c790410980fa0cbc088810b025e03f40868417021203ec1ce84b30dd21424328811908420314492833702463c7c774900709ea133c5fb412380fa0cdc10d8a5a821b046407e832f0222042c097842101f60314983807d124a03e419b82c7021a048c0998239061a3caa099c2c71fd63ba480384cf1459048e07c807d066e0c24185811f05623c6a08cc32f02224c1c07d80f900fa0cdc8c886e909660464184811f0ea6057a08cc0f9065e044407d91910dd212cc163807d021604bc07e84170212464c21080c5124a) (ReplayFast.packedGroup 6 0x8bc866811b0e52006424f84150d8e11fc00480c3009e008401386310c16209c00b8037a04a13e42788f24804f0fa41f580590dce13941e08027209e3d5c8108f051d8e0a7c0d3821901b200dc05d8064804f13d47a48ed31eb639cc267801712ba053a010c6e709ca008401390971e06133c6e340278c62209c00b80258b2a08f43a690188043424480a823d2081006624f813f1472033c866811b083a1ca437384e50dd21b8c35f847f082a00e40048017092e28e41b7800100320d8406d86b5007e161c0a886a4803328e41b783630242006435280690042022c5558a7515322a8404d8a8080430de4975401986ba06e200bc6e90dce11fc98685a713e228640da87450cd615ba006c4150072104c004813f0032109439486e9093e124c00b8025045e009c0108033001a427498689f122a620da019c00b15160de4526402780464274035800d804e00cc0068f0a8067181c1e0402780663c2c2799098804b0e2c51c822f0041005e004849701861ca4373841d093e124c06790cd0236139420a8039082604fc000804f010e083409089cd004a0e2c00b8631104e009c9869153045e03fc5194027804e017410a800b191a2e1c594810f0319009600086e913e208bc84e806d049618c4012406d8dce02cc8a981510e1a15aa012c0f108d2427437380b322a604743868671073e213401280d100f216dc5f5404fa19a0d3406790cd0236107439486e709ca10542098009027e00041068121031604d401f838b002e18c4413804f07fe0172027c00b17920ec45c340178716005c7a18efd20fa421c83b8fa5099e04a200bc82715720dc44b082a703ea005a01fc143016500e63e481271079006620a800f893e040c004841d0002125c2128a01110a1b9c08d834d09ca003c00c87570ec6330200cc20d08a60af45f68c230a220f1c7ed40178a223f8a007c0010d6e020a004c427082a1094004400d8e9a13cc3049096801304fc21390cd019e1ca4374811b083a1b9c1a6800d06ca104c070849f092601b44f88009001e0e3c1728170801f109c3948413083a0f0c131839e8013098c0a6825f00120f0c015400d884e1094866811b083a1ca437384e5027e19f43e4822f0826124c24b8531093e0e2c1388001024200341e18017001e1b4401380d70cbe02d405281b9028a346a00bc413083a109c2128729001a0f0c866811b0dce13940008121093e1b8c3e484970a6204fc1c58271261a169c0da85590cf6346c05a8970801b109c21290cd069a0484394806d093e1074373811b09ca04fc3e4822f0826125c298838b04e2000400b8019026602d41b6800d261a06d44b8400d80020174005859b007200fc00681bf0b6a27fc5018a0d078e41d200cc4270cfa1094866806d0236107439486e709ca1b8c09f87c90826124c24b8531093e0e2c0008d1b0d9619ec9b4872102f602942d3804f022601740058103003218c43ab8c8c809f0dc4153896114721b8441385110c62013a05fd0371ede153481d4017884e10948668121019e046c20984970a62127c09f841d0d8e0a0c39486e709ca1f24117838b04e2000400b80b586e20a9c4b08a390dc2209c288863121263c1405f80b4802f009c00b818b1cf600840d2413f884e2bb209dcbb7083e2eaa041c853010504de3188a648013002422c873e826719f435040439a36010a097c8910be104b64488a1c8253224468741239122146208cc891152d044e7bf908b0a9a420a088c4b9014902d605a8f56821f28340768c5a821b1d5c5ce41098ad20292079d251014903460528ae30b1a2b5a05fc30712c20f1c183896d118902d67d687a71d8d028e1318826810732d40008cbc80eb01d415782b113f101d64e389c280931d044e9400b816a04340848c0f00162dac0248c13021e028c5868a6101e6368a024c109181e043c0058b4716d5002e0848c0f021e0124586800b0a6a040a005c049161a304c530800b0212303c0868c0900ea2b1c2208083180e1fe412b80d080eb298410d860500922c341838075021d01265308109181e043460489390b821fc43f5886d0faa21cc3fb8c13017e040c7448048817f043c4188da280931c1c0fc86310436186c03e825d04b60a8434d8381017e0122068c6f7175d002e6df8be9021e0424607810d1812044458680a30a6a29846098b6b0206086c08c8ac70106044c3e987f910ea303406886f70c3619c41bd8baf0e9227b4042937d001601e42de8ea282330424607810f02222c340518b6b14c214d4081821b00e904460848c0f021a0444418810e821b0434087408390d207d47448083020504460798a60816b01ec5304083816a21a48b88c0d0aa2304c0418751182102d60888b0d0c5618f405a8c1082230464608870f022218ec5008c0e822301ec88b81f9241e2ebc4348110823301ec88b81f9241e2ebc434863d022345c41fa8c0d04c62b1a079c0f3021f224460840f381e6040c60481f900f6043c052811100f603ac6cc80fb01da27b40e79335241a2dac15387ed175d043e0818c09021e03ec29c811901d64a2c25380ad086a2daa08ccc0901e607e403d8111886e040a087c103095602b499a8b6a821b00042a841098ea6304a03bc0771485041e03b924081fb01dc10e40f780ee4e82074c07719ad039e03b933081c701dc87d40e180ee2b5206ec0770d99)) (q (ReplayFast.packedGroup 6 0x5ce24289ca82e32a944e5416fa65e272a0b6cc4b139505ae50089ca82d3354c4e541678a62272a0b2c4d91395058e47c89ca82c33b544e5415f9b26272a0acd1eb1395055e86689ca82ab1ca44e541538e4a272a0a8c7131395053e38789ca829b19444e5414b8cae272a0a4c7271395051e39689ca828b14e44e54141a7e2272a09ad2dd139504ce1a589ca825718ec6684115882a272a089c1a11395042e4358a3a8123284404840f7a3c23d449e440d181a2272a055d0bb139501c608a80f700e1019e05880ab08fa019a07bc069010e098403480870192097c089409b939601a408884e107a604240d0820926f60302038c9cb067e045406989cb00d2044409484e1019246c41e980b500b20424018808b041a01c4099834b005e127c32c80f722a6272444385af013604ac1ae80dc81ef272c3e486590222016407b8e2c805f083404580c90212132406382c702163a4478a8e01016e00bc8f0878110224f2404484f30b6625ec7e64133823601c64e5803100f627ac0638070825315044e541159396044489a406d826a47e4036410b841a022c06382c71f9500c60858030821f151c4e5410b94de1d8424f8a1a810f021c331410183d62d2a07fc7570dbd035e3f189ca8173019405c40d393960d3400640c582d218e2046c7030e0a040a042c2d1059e2d92033c7e50181012e036933e801b003466488851395011e2a489ca805b324c66f8cd506ee33a200ec753038e2dda00ccde91c660134007c4f5020500364e5800d00320dbc2a187310cae003c94b930701be012c0238085275e109c096400f9396003c0068c4b24fa150c4f5801914721b8403d8003043625643b086c48033272c3988427139600743988657001e00348c8870f24fa00b403d800303560062016c9cb110a246a00ec9cb001e491c68087310a8e109c033400f9396150c6dc400d9396150c2158369042641943d7838b13d6003c163872d0dd20c0400e800d123500764e581150201003e16387af1472209c55c807b03ea3f0c15882af0ed9003603d8e311fa6091c8144009939604a439486e7001a00243a280c501fe000400e87130e1e08bc08480690af61ba42c193c70946101c09986c7005a225c08580d6801b272c09480c501fe000410680690b0615ec04685812526042444b800d001e10a405d80cb1fc63f9474b8fdd1c1a3f8427880d2801f272c07f8129219a003425180c50e521c4c387832f0b0615ec2c08741080e28c4075800f058a1b42007c9cb0002083411786c71c5a003c1d78c41008a043c6b68a36826f209c3188a3882570e2c084842901763f8c7f28fd71fba13c41534015858e3f3c00a8fe48253272c32c80fe80b72144484400d801a272a022cc410eaa1d5c6118b6f033e2992016c0ff1396002426f800d0255002627087450e82367c22884e523b6007418c8041008a0024805802d1a7a0a6a004c9cb008a010418c80690e8a042400487c9112e04dc09991550d8e1b3c3948a4b0e2600a450a8117027e016c10781410252087a0a0ce290c62248411a85b50e9231040cf8b98827f4e640184137818a272a022c9cb00820c643a28741219a489c14d80c5079d010619f89ca803b272c084801d101a06841ef84e50082012c0228a4b244e0122098c9b703f227ca097c1b70149021e29f84bb096a1f4444540118b02042408880870022021c060c1110181049e25487050ee1036e07680da82270444034853f016a13841e98113024d04b60d681308253040c2c98854824f025c959809a82330194070411381be05544d5899a821304244e5410f94561d543b18b8882131c442948531096e1a74284840b0a4a332207fc57b199103c62e58919014903be06f939681b712a426a40a18906028206cce4f129a37ca05dc62b139602ec068c70f0a7903060348108817702ec059812d07ba258a059c0bb025e02cc3aa83dd12c618c408c40bb816602ec06087550eae04dc61140c1817602cc0608cc10c622a62060c0bb0ec630ec3188a6e817702ec00080b31c5102ee0598cc8816b044403484e281670f7424f80b3067602d431a8753154102d63b08c2c816702cc3b0862d020902ce05a80b3187102d63ab8ce3016718c450d405188f20142052c54b0b6102862a58446813715ac05240978ade0292043c43d0149020e0a880a480fb10e405240738b3e0292036c14b014901ae2bc80a480d315d405240658ae6029202cc7350149013e03d92f4803f4c4400f403f8e1601f201ec47900e500e603d868a806f01ec12d402780f60962012c07b215500860b39292803301ec04b401780f625aa006c4270019003e8b78aa0801b105401c800f084a003420a800b001204fc00081c9148e1d5c646852f1715003609f80cf007200341178017003200842f280230c163c7c27a900c8047421c27a8f42804300dc30583c11eb613d48514019819e000420e813f0072104c20a800d045e433408d801700321b1c23f8009004201742ca838b0d6a19d41a886a50366127c0119095202e3bfc7d38f4b1f020a7406081610ed6165c2c78a9880470d34106802309e63c5c78785b505a9008e7808fa9211e3e0c267803d01dd008639486e709ca179483c90731df6133c6f040198d8e127c00c80250bca074c11e9008803341f484b8f4f0046028200bc4970002107409f80390826) (ReplayFast.packedGroup 6 0x128429f8009083613a45058111084e104406484c9016e033400f80f10ac60b6c1178a45002602ac09180a910923c1c7868f3d1e5600147a240ab9d6a0c744dc40a98246211440891790f021ae46f785cb0ac63d740548f76813714fc00484c902aa1b9c56884e1016e02ec20e90871e8639047d28123017a066c42280f722f2260a02ec38b0136008e064853f0212008c208826d12f60172011c53f0012055437384e1080e02ec011409b871615ec0a2809b0b96027405580bb08360514011c02320f902ae0a2857b0716026c2e5809d0b1216846cf84a70dce044425d81550c56489c06b8041092a127c213822f028a03ac069801f0fa2007413080ab166602cc0ae81390fd602bc4d240b3966607fc2e980b303de05840538a58816704cc3f887eb10da4fbc6d68b5a8157034c080409d828a042420381830976367a04dc1450156170c02e847b031501b6036933e80f7053c0b54045893e0112039c75512dd00e63ab8038807702245bb4039811200e43488b77093e01ea01cc0d30eae00e434881eb163100e63ab803b00721a4403980ad013501ce01d811700720b3c253807301f6002427184e101d60f1408f88710fea0522039c4a70076054c08b809d00721a4c34884a90956002c05983e70a0601cc0b2411f8c563c62059c62b0b9e0b3c38180b30c2221e43bc812504da047a059c21b013709b450d403b8eae00ec304811501361d5c01c803b0c1218340598703059e045400588430b9e4f143f5818901d644fc1e2874909f6143c267817b01f505960b38cc8827707040c340b38eae00ec30480390e060b3c2e7889b094e445c10d818901d602cc07d932525d502ce88b82cf0e06173c44d8189099a132c41c403b8eae027401c85cf059e1a4c3488703016600ec1bf811f02ce125c04d93c510ce04ec07d81690dce059209dc605083e04ec5f782631585059629f80091332138204dc00b096212a407d853f0136059484b84ef1e9d059627b84ed1ead00ee38181250ff21ff444d88730c220454005875509ee12a4276803b1ead02ce01c85cf059e1c0c0b281250ff2226c25380b301f612a408a800a8167181429f80090165059630380390c6202742e782cf0d261a4438186050e9e047c0b280fb0a7e00240b486e7016702cc270416582ce002c254889b108613ec288849f14c9047e61e8acf04c6047a04ec039059e1c0c0bb81fb0fe21fac43687f71b5a18243a5812480731a4c3488687007209c43ab809d186230bc1368671023902760a587570d221a4c0008c3d0ce600e404e87eb23920d4c5dd82650bae09c417492cd25350276000809c80731a4c34881650eae00e40008c3d159e098c08f8bbb17a63e8401f4039860e30bc5658263176a209c01c87f9100a0d4a0b2c6910eae299c0008a1a828f002405b84e308360592047c147011d06860a39344833f051c0d14197828e48b20c8c147102906260a3917e830f051c7534139828e04e20bfc14726ed000e151800282ef051c6a44007828e001a0aec147244105660ac80028237046c00141218242000a0a9c153000505260a382ee8267051c17a413185f2000a092c1470629045e0a48002816f045c00140ab829a000c09280aa811304cc001403b821e14fc01d405b8eae04c2017c003021e04cc06982a314950076010801d000604a4004842113c500760698041041a00840648177003a04a42648cf1005e4adc16a8fcb1c0202244088781083642e402d8fc501523e3a017c0d3003e04a40649293008200bc00e40218006007409480d3008202dc00f805f0042046c017c753005d02de0698041041a03240bb801d025200242648cf1256e0b547e580891022021c3c0801b02ba05fc7008d95080e3a447e280b7248905fe0018129001210344f1415d82ee007495b80d300820b540378003025200240ae80bb085105de3af801d803a007c664401d8006034c0808eeb143604cc00e8b7714da1fc443680d7008230e47448c30803b000c09980e51dd6007450d80d3020207cc53687570fe228a4376818f0192315a0bac757131905865a587570ec200c40fc8cd8803b0abc00e41578296177a0a3c32f0007011c001412d821e332204cc365257101ae035817480f71d545b7404d8ebe30c200cc00b0132040a006cb9b0ec22dc2001c019001a000c0ab814b041a109c0bb8187009a065c50d822f0465013600190dd02ad00761598a1a80331d4c0bf400382ee061c001400f8012138a001c00300f6246a001c19f030e065c0c4800f248e1acc1658003030e246a001c00302c224cc00e83a1009a0064081823b0a39003e0078187032e004a007c00f0822055a00ec00d160608cc0a58a14801f06240cb800f06ca067c0c881470dd20d840968500801f061c001817f003a058479a934120ae003c82d419f884e055a00ec6e11472086c00e418982ee065c117417f830e065c006817f006205dc11780030312067661d80538ec2338a026c00300a6013430691fa832f053c0a34191830e3322097d247025d03fe07f828681cf097c07381e3093a1a120c5c00902120e8455384bb09c1062610d805580aa2dea0a0c14d0281007e00f89ca80af015c4e540018002272a0c3c9eb1395060e10489ca830332c44e5417da592272a0bdca31139505e622a89ca82ef41944e541758cf6272a02fc05f1395))) (q (q (ReplayFast.packedGroup 6 0x1c1c01f85d302fa1fe497b800a8037003c00b801f004e1d4c00d401d8ea6005a00dc01b06de02240088c31003a30e402b8cc8803b001494d8c3d01122ddc07d80170072174c023817d02e6056c1f083d500160f145f882e3095206442a7801c804f007c00780170ea6286c3188021808e044c61c401f8eae005a00dc0170112034c085801b06f22c0431a804702262bfa00dc0d3163218d402381131629003e069800f169500560698b4a801f246c00a80170112003c3a98010801f00541b78cc903021ba40a7816f0112003c04991e5045e006c00f8021201638b2010c10f0242346c18780490b95007e0da85008037058c0258143003d003e0108cc90302053c0b7810f011233c424a801b0242046c0618b73001d006e0028e2d045a006c01483e51495003e0108cc90302053c044811b045e00146788181029e003c07d80ed1dda3b8c1188ef4801f005c04480d300b6003c03a8fbe802b0054012c495199100560108cc9123606040a78015004a3f5c8aa893b202208c4187903c804b034c0c0814f021e02241c58d010596491c1b288ab0242009436c85ca804b1d042bf8042802b06040a7816f002e022467888ab0242046c0618027004a00ac6918065025e351400a80c500b500ae090810f1232172c06786d8804f33c47eb903d03f2082a012c08906b60e2a010ccc903021b940a7810f01124ee40bc8cf1083a22ac48d401781a62d2c6648025004200c4069816f0302053c00b8cf1018e08340458fcf006a009c01581850255005e00280fb0302053c0b78025004200c4015803d00620084012816f0302053c015801700ee0b3c0fc863b235e00b2015cc9719c6336425480ac802f00140c0814f02de009401082cf006203ec015817f01da1fc44368037002e325c671838319b1005e0a782cf002e00f63b08c34802f1d8400b8c3a806f1b4c2548c8d1262325a015ca211452005c5114025800a0084018812d004a1a04664816f0302015c0af86e30dca07bc04f938301f60f140c387f10fe61f5441f802b007a010410d8037056a002c06d89fc8083040c06d8a2280571fcc41f802b0ec200f664b80db145100ae62286351875009e0028c750c6a31ca012ccc9007a031c01082cf0062015c01a81f3004a1fc43ea804100560184013402b806200f402b803503e6034c0c086e5005617fc890802e806b2bcc31a8aee805700c4044805701a633c401581f1115500ae01081870fd61fdc06981810e020b3c02b812d0dc600f4018802b0082049401a8c510c6a315a01ac021030e1fc437680c7006202247758035031e00440718a28808300c410d819c807b332402b8031004200cc01ac7611dd6061461d4033988a338c4038af280571e1c0be815702b60f6c6b886f10dca03a452540218112015200ec04b13f1004e0b7801300150046008876c802705bc283401192f249ca007c9b300dd002607d8005806a034401a80090026051402e81710dd215ec40689190b96001424f84a100420d94464930f165d002602e80090252046c007400980ba14fc00484e107a600d40aa815109c620340088005005602c42499247012203bc01a853f02aa054405886e9003a0012015c0130a7e00240848011112e0014019803d094600ac0dc804106b603f2020c033002200d429f800900ba042427080bb007a128c002802b01c2032c44b80d90e6e286402090ed01ba27143d8813e808300d44e6402b8a7e002402e84e107a6138c40680f5165e00aa01ec53f006a05543748151019200144d7801d81320072019c05d0a7e002427083d309c6203406480410022001406f802b006626bc252826501ce4e5a019c53f0012017440684e107a6138c06f802b006a042405d80110196101c44b80c9000a03841349293272e06cc06a8265000a0024070805d09c202ec0848407006a05540a880130e6e0d744e290ed01ba38b413e8095078200ca008c05d006a00140848069002203cc060937b0a7e10a41e9842d04ca00f2008c06700ba01a401a8005021201443a1836500be025c9bd80110a7e10a48c7897b0cd60472008c00506c6004403e81931991017e0028109010616ba028c005006a04244f886e900a1017601a86e700a304a40aa4035822e00240a9800502d6007412f8086804705d414640058112001200fc47d014900160028013825202dc004814709d1001600285b30212004c44b875500e1004e29f8009019200142d9838b0212007c009805d04da282c91389af022212ec25e858d0b16014405f8c9715160ad40054013803e001408482a70b16004a00fc53f0012035c0208005071600d408880b509c203ac1e28023104e1b8406980ff026e007a01ac0d7008200141c5810900460a9c41386e10962034c38480ff026e28e40fc8da50eaa0212011c53f0b6613248428fa300be38fc05e805d083641d401a802301ed0176004815500ba1b9c05d84e080bf14fc0048427083a390c0aa405d81f2421a009c59100e100160028371028a010406b88270dc2004c0aa805f0dce03ac47883c50176034c07f801f811e28e2009c0050082209c08482a701ae1b8438483710af6004c24f81450b960274315841b1416109c2748a39094e04440788a45045e029c0f781311b4a03fc042875311a1004e0028371028a15ec0a380b709d1001606b838b00ba026c084826d0d92) (ReplayFast.packedGroup 5 0x404004800301121d840728005001e054c08b862b01f603b4385821b02fe06340cf87eb0022098c67485d31ace079c485400d800a03ec08080ed0012000c00380010eae02245ce870b0436067c413800d197604644aa85d304c63352006c00501f6000407681a102ce3232004c0070011000e00380030013246c00d80308007000c0808009003a0224006801f13aa06144fc401f803a0024007862b0202201c006800301121d5c4f0400d800a0074044810103e60024007862b000e03ec07681330fe21f5400a820b009e086c006401d9dd60026003800121f2001c001800102020224004810d055e07cc0008a6d0eae1fc451086ed0ec6063c65d849b189d00260028167000602240808007000203ec5b889f3001603b40d0849f1841000e04480031dd60024018810100060154007862b0c0a06140194003801200c4003810100022bac61a808b173a289c10d87cb0fd618ac88187f7000604d424f803f191a1ba465d836f00da209a004c0070012246c00dc00122dd00263ab80090036000404489568037001c004801781122dc2004c039000e1814080830704361d5c004837f002a2b2c1068bb5057a06141178c311f8238a435f80e280131d5c3a9803f0ff2445c5368acb00022b3a003c0090112001c00d8b7b002e1d8c24f813c8037005c3028044802f001c00d803b0eae005a00dc0070ea6015200bc089174d001e08080170062173c31881f9027602b425484ad095e086c0fc870b059e173c1e484cd039a065c3f587f903b6001a00bc1010072006c31881f9015a186c00b84cd032e21d200dc91b0eae127c9754017833221d430d40158002052c007401380b201aa007c0170ea6034c5a5800501f6004c00b801b001e005450d80170eae309c0b781810016053c25480ad1871004e3aa8016801f3324012801d001e034c890820d1436005c044805724fa004c3a087430ce617e4356802f0242046c06181950eae2fc44fc8acf187201e401c883480270014044800f01a6083402b927d03021b9400e8cf1002e17ec1e28013003e03ec2548757000a03ec58c819113f1007e50d808901c610741c580110b75007600d8016802b005c00a801b8eae00ea00ac01d002a006c00f8c310112286c00781ef030e1fac3fb801f187200fc008801700722fc43f888770d02098c61e91610172332200dc015000a006c07d8a1b002e02240118cc90eae045402b809316ee27e40468c39002203b40eb401b80c6008a007c0170ea6006c00780470226286c31880170eae30e200dc01b003b053c0c08cc88037007401180051436034c00d801701124a6c00f80fb16322ddc61c8c3d059e)) (q (ReplayFast.packedGroup 3 0x1ec0008a5a800700040b6849f187100060448015001a0024003860516e2086c000873702b2209c1178d888003001400680fb0022005400380030002004c61085110016059c0264013820e0a32008c003000200240068007002a2dc410d8605051a011c009849f02ce30d41178c21112e163480f4001802a00340038c35000a001c00681010012000407d89f301da000c385821b033e05fc3f58281000a0b3c18380fb0c0a30d40b380190146049c2e98c2e800300340038017001a00040448958801b00543ab801b011200340018007144200440b180770026041c24d80a100fd006e0038e288023001c4c6400d801a) (q (ReplayFast.packedGroup 1 0xc0028080800f00040398002800b1d5c001c00101a6000c02980030ec6127c660400181a60002001c0030d6e003c000814d0209000e00080210006) (ReplayFast.packedGroup 0 0x504003849f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31576 : (runProg 6 (evenMask 217) (s31576,get4 s31576 0) p31576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h64 h75 h76 h84 h85 h87 h96 h100 h104 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s31576 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3581,Z7594,(R u1 Z4 1)⟩,⟨Z899,(R Z5011 u127 127),Z899,Z899⟩,⟨Z1805,(R Z5615 u96 96),Z1805,Z1805⟩,⟨Z2611,Z6795,Z2611,Z2611⟩⟩,⟨⟨Z271,Z3800,Z7783,Z271⟩,⟨(R u85 Z1104 85),(R (R Z5156 u84 84) u127 127),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u71 Z2016 71),Z5797,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2816 126),Z6926,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z480 76),Z4271,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1338,Z5324,Z1338,Z1338⟩,⟨Z2232,Z5996,Z2232,Z2232⟩,⟨Z3018,Z7155,Z3018,Z3018⟩⟩,⟨⟨Z691,Z4651,Z691,Z691⟩,⟨Z1572,Z5471,Z1572,Z1572⟩,⟨(R u126 Z2391 126),Z6400,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3355,Z7379,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,Z7628,(R u65 Z26 65)⟩,⟨Z941,(R Z5046 u127 127),Z941,Z941⟩,⟨(R u100 Z1860 100),(R Z5632 u96 96),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2661,Z6817,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z315 7),Z3854,Z7838,(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R Z5182 u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5822 u127 127),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2850,Z6967,Z2850,Z2850⟩⟩,⟨⟨(R u76 Z589 76),Z4358,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1385,Z5375,Z1385,Z1385⟩,⟨(R (R Z2267 u12 12) u36 36),Z6092,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3091,(R Z7219 u75 75),Z3091,Z3091⟩⟩,⟨⟨(R u7 Z716 7),(R Z4707 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u64 Z1626 64),Z5504,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2432,Z6532,Z2432,Z2432⟩,⟨Z3422,Z7457,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,Z7705,(R u65 Z63 65)⟩,⟨Z979,(R Z5081 u84 84),Z979,Z979⟩,⟨Z1909,(R (R Z5649 u96 96) u127 127),Z1909,Z1909⟩,⟨(R Z2690 u36 36),Z6854,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4122 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1207,(R Z5234 u127 127),Z1207,Z1207⟩,⟨(R u121 Z2123 121),(R Z5846 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2908,Z7025,Z2908,Z2908⟩⟩,⟨⟨Z626,(R Z4447 u96 96),Z626,Z626⟩,⟨Z1409,(R Z5402 u127 127),Z1409,Z1409⟩,⟨(R u76 Z2284 76),(R Z6208 u75 75),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3207 126),(R Z7262 u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z779 u12 12),Z4921,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),Z5540,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2487,Z6652,Z2487,Z2487⟩,⟨Z3470,Z7500,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z141,Z3757,Z7740,Z141⟩,⟨(R u85 Z1056 85),(R (R Z5118 u84 84) u96 96),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z1957,Z5761,Z1957,Z1957⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),Z6892,(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4170 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5284 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2183,Z5866,Z2183,Z2183⟩,⟨(R u121 Z2953 121),Z7082,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z653,Z4578,Z653,Z653⟩,⟨Z1496,Z5428,Z1496,Z1496⟩,⟨Z2332,Z6284,Z2332,Z2332⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7305,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4965 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1754 100),Z5582,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2548 121),Z6746,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3534,Z7555,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,Z7598,(R u1 Z12 1)⟩,⟨Z910,Z5021,Z910,Z910⟩,⟨(R u100 Z1846 100),(R Z5619 u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2620,Z6802,Z2620,Z2620⟩⟩,⟨⟨(R Z295 u69 69),Z3808,Z7793,(R Z295 u69 69)⟩,⟨(R u85 Z1108 85),(R Z5163 u84 84),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u71 Z2022 71),(R Z5801 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2826,Z6937,Z2826,Z2826⟩⟩,⟨⟨Z491,Z4299,Z491,Z491⟩,⟨Z1346,(R Z5339 u127 127),Z1346,Z1346⟩,⟨(R Z2239 u75 75),Z6028,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u57 Z3032 57),(R Z7184 u75 75),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z696,Z4663,Z696,Z696⟩,⟨(R (R Z1600 u87 87) u96 96),Z5477,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2401,Z6416,Z2401,Z2401⟩,⟨Z3373,Z7393,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,Z7688,(R u65 Z33 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5055 u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u100 Z1868 100),(R Z5636 u96 96),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2665,Z6833,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z320 71),Z3875,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R Z5188 u84 84),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z5829,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2863,Z6986,Z2863,Z2863⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),(R Z4371 u96 96),(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨(R Z1391 u75 75),Z5384,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2271,Z6112,Z2271,Z2271⟩,⟨(R Z3118 u128 128),(R Z7238 u75 75),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4723,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z5508 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2449,Z6564,Z2449,Z2449⟩,⟨Z3428,Z7471,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3727,Z7717,(R u65 Z68 65)⟩,⟨Z983,(R (R Z5089 u84 84) u96 96),Z983,Z983⟩,⟨(R Z1922 u69 69),(R Z5716 u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2694,Z6872,Z2694,Z2694⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4130 u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5240 u96 96),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2136,(R Z5851 u127 127),Z2136,Z2136⟩,⟨(R u104 Z2916 104),Z7033,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z632,(R Z4462 u96 96),Z632,Z632⟩,⟨Z1424,(R Z5414 u127 127),Z1424,Z1424⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6228 u75 75),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u64 Z3219 64),(R Z7270 u75 75),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u76 Z785 76),(R Z4936 u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1732,Z5553,Z1732,Z1732⟩,⟨(R u104 Z2498 104),Z6672,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3498,Z7516,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3776,Z7753,(R (R Z165 u12 12) u36 36)⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u87 87),(R (R Z5123 u84 84) u96 96),(R (R u85 (R Z1072 u69 69) 85) u87 87),(R (R u85 (R Z1072 u69 69) 85) u87 87)⟩,⟨Z1975,Z5772,Z1975,Z1975⟩,⟨(R u85 Z2758 85),Z6897,(R u85 Z2758 85),(R u85 Z2758 85)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4186 u84 84) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1288,Z5300,Z1288,Z1288⟩,⟨Z2188,(R Z5870 u127 127),Z2188,Z2188⟩,⟨(R u121 Z2957 121),Z7098,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4587 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),(R Z5433 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2342,Z6300,Z2342,Z2342⟩,⟨Z3319,Z7323,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z853 65),(R Z4978 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,(R Z5599 u96 96),Z1779,Z1779⟩,⟨Z2560,(R Z6754 u75 75),Z2560,Z2560⟩,⟨Z3550,Z7578,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,Z7603,(R u1 Z16 1)⟩,⟨(R Z914 u84 84),Z5029,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5623 u96 96),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2637,Z6807,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z302 7),Z3823,Z7801,(R u7 Z302 7)⟩,⟨Z1113,(R (R Z5171 u84 84) u127 127),Z1113,Z1113⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5810 u127 127),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2830,Z6948,Z2830,Z2830⟩⟩,⟨⟨(R Z518 u12 12),(R Z4318 u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1358,(R Z5345 u96 96),Z1358,Z1358⟩,⟨Z2243,Z6040,Z2243,Z2243⟩,⟨(R u121 Z3047 121),(R Z7198 u75 75),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z702,Z4679,Z702,Z702⟩,⟨(R (R Z1605 u87 87) u127 127),Z5484,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2407,Z6440,Z2407,Z2407⟩,⟨Z3382,Z7409,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,Z7696,(R u1 Z37 1)⟩,⟨Z971,(R Z5066 u84 84),Z971,Z971⟩,⟨Z1879,(R Z5640 u96 96),Z1879,Z1879⟩,⟨Z2670,Z6839,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z331 71),Z4067,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1195,(R (R Z5192 u84 84) u127 127),Z1195,Z1195⟩,⟨(R u57 Z2095 57),(R Z5836 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2875 u87 87) u127 127),Z6999,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),(R Z4427 u96 96),(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨Z1395,Z5390,Z1395,Z1395⟩,⟨(R u100 Z2276 100),Z6148,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3123 u128 128),(R Z7245 u75 75),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4731 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z5513 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2453 u127 127),Z6588,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3445,Z7488,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z7729,Z88⟩,⟨Z987,(R Z5095 u84 84),Z987,Z987⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5746 u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u100 Z2700 100),Z6883,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4146 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R Z5245 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5856 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z2926 u128 128),(R Z7049 u75 75),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z641,Z4531,Z641,Z641⟩,⟨Z1447,Z5420,Z1447,Z1447⟩,⟨(R (R Z2318 u46 46) u61 61),Z6244,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7277 u75 75),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z799,(R Z4951 u127 127),Z799,Z799⟩,⟨(R Z1738 u36 36),Z5564,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u57 Z2512 57),Z6713,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,Z7521,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3783,Z7768,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z5141 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z5781,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2800 126),(R Z6913 u75 75),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4211,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1312 u58 58),(R Z5309 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2194,Z5960,Z2194,Z2194⟩,⟨(R u121 Z2961 121),Z7121,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z680,Z4614,Z680,Z680⟩,⟨Z1554,(R Z5437 u96 96),Z1554,Z1554⟩,⟨Z2347,Z6340,Z2347,Z2347⟩,⟨Z3323,Z7349,Z3323,Z3323⟩⟩,⟨⟨Z866,(R Z4984 u96 96),Z866,Z866⟩,⟨(R Z1789 u36 36),(R Z5605 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2584 u58 58),Z6775,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3568,Z7584,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7615,(R u65 Z21 65)⟩,⟨Z921,Z5039,Z921,Z921⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5627 u96 96),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2655,Z6812,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z308 7),Z3833,Z7829,(R u7 Z308 7)⟩,⟨Z1119,(R (R Z5177 u84 84) u127 127),Z1119,Z1119⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z5816 u127 127),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z2839,Z6960,Z2839,Z2839⟩⟩,⟨⟨(R u76 Z585 76),Z4334,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1369,(R Z5349 u96 96),Z1369,Z1369⟩,⟨(R Z2263 u36 36),Z6060,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u121 Z3060 121),(R Z7212 u75 75),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4698,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u64 Z1615 64),(R Z5493 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2423,Z6508,Z2423,Z2423⟩,⟨Z3388,Z7417,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,Z7701,(R u1 Z41 1)⟩,⟨Z975,(R Z5073 u84 84),Z975,Z975⟩,⟨Z1902,(R Z5644 u96 96),Z1902,Z1902⟩,⟨Z2677,Z6846,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z336 7),Z4107,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1203,Z5208,Z1203,Z1203⟩,⟨(R u121 Z2115 121),Z5841,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2885,Z7016,Z2885,Z2885⟩⟩,⟨⟨Z609,(R Z4433 u96 96),Z609,Z609⟩,⟨Z1401,Z5397,Z1401,Z1401⟩,⟨Z2280,(R Z6184 u75 75),Z2280,Z2280⟩,⟨(R u126 Z3197 126),(R Z7254 u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z754 u75 75),(R Z4912 u84 84),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u65 Z1698 65),(R Z5517 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2473 64),Z6608,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3455,Z7495,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3750,Z7735,(R u7 (R u1 Z101 1) 7)⟩,⟨Z991,(R (R Z5102 u84 84) u96 96),Z991,Z991⟩,⟨(R u104 Z1952 104),(R Z5752 u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u100 Z2709 100),Z6887,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4162 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),Z5274,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2164,(R Z5861 u127 127),Z2164,Z2164⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7066,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z649 u69 69),Z4566,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),Z5424,(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨Z2323,Z6264,Z2323,Z2323⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7289 u75 75),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4959,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1749 100),(R Z5571 u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2541 121),Z6727,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3527,Z7538,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z267,Z3792,Z7778,Z267⟩,⟨(R (R (R Z1100 u21 21) u30 30) u54 54),(R Z5150 u84 84),(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R (R Z1100 u21 21) u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5790,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z2809 126),Z6921,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z473,Z4243,Z473,Z473⟩,⟨Z1328,Z5317,Z1328,Z1328⟩,⟨Z2207,Z5976,Z2207,Z2207⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7135,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z686,Z4635,Z686,Z686⟩,⟨Z1560,(R Z5441 u96 96),Z1560,Z1560⟩,⟨(R u126 Z2384 126),Z6368,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3339,Z7363,Z3339,Z3339⟩⟩,⟨⟨Z879,(R Z4988 u96 96),Z879,Z879⟩,⟨(R u100 Z1793 100),(R Z5609 u96 96),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2605,Z6782,Z2605,Z2605⟩,⟨Z3574,Z7589,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z7595,(R u1 Z5 1)⟩,⟨Z907,Z5012,Z907,Z907⟩,⟨Z1808,(R (R Z5616 u96 96) u127 127),Z1808,Z1808⟩,⟨Z2612,Z6796,Z2612,Z2612⟩⟩,⟨⟨Z287,Z3801,Z7785,Z287⟩,⟨(R u85 Z1105 85),(R Z5158 u84 84),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u71 Z2018 71),Z5798,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2818 126),Z6928,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4274,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1339,Z5325,Z1339,Z1339⟩,⟨Z2236,Z6004,Z2236,Z2236⟩,⟨(R u57 Z3029 57),Z7156,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z692,Z4654,Z692,Z692⟩,⟨Z1574,(R Z5472 u127 127),Z1574,Z1574⟩,⟨(R u126 Z2393 126),Z6408,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3357,Z7380,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,Z7630,(R u65 Z27 65)⟩,⟨Z942,(R Z5050 u127 127),Z942,Z942⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5633 u96 96),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2662,Z6829,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z316 7),Z3861,Z7849,(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R Z5184 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5826,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2852,Z6968,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z590 76),Z4359,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1388 u75 75),Z5380,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6100,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3105,(R Z7220 u75 75),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z719 7),Z4711,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1627 u30 30),(R Z5505 u127 127),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2434,Z6536,Z2434,Z2434⟩,⟨Z3424,Z7458,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,Z7714,(R u65 Z64 65)⟩,⟨Z980,(R Z5086 u84 84),Z980,Z980⟩,⟨(R Z1919 u69 69),(R Z5650 u96 96),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2691 u36 36),Z6866,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4123 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1224,(R Z5236 u96 96),Z1224,Z1224⟩,⟨(R u121 Z2125 121),Z5848,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u104 Z2910 104),Z7026,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z628,(R Z4455 u96 96),Z628,Z628⟩,⟨Z1412,(R Z5407 u127 127),Z1412,Z1412⟩,⟨(R u100 Z2285 100),(R Z6212 u75 75),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3208 126),(R Z7263 u75 75),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z780 u12 12),Z4922,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1706,(R Z5541 u127 127),Z1706,Z1706⟩,⟨(R u104 Z2489 104),Z6660,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3471,Z7512,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3762,Z7746,(R Z162 u12 12)⟩,⟨(R u85 Z1058 85),(R (R Z5119 u84 84) u96 96),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u104 Z1963 104),(R Z5767 u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),Z6893,(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4178 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5291 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2185,(R Z5867 u127 127),Z2185,Z2185⟩,⟨(R u121 Z2954 121),Z7093,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z654,Z4579,Z654,Z654⟩,⟨(R u126 Z1533 126),Z5429,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2334,Z6288,Z2334,Z2334⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7314,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4966 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,(R Z5583 u127 127),Z1757,Z1757⟩,⟨(R u121 Z2550 121),(R Z6750 u75 75),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3545,Z7562,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,Z7599,(R u1 Z13 1)⟩,⟨(R Z911 u84 84),Z5022,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1847 100),(R Z5620 u96 96),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2623,Z6803,Z2623,Z2623⟩⟩,⟨⟨(R Z296 u69 69),Z3809,Z7794,(R Z296 u69 69)⟩,⟨(R u85 Z1109 85),(R (R Z5164 u84 84) u127 127),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u71 Z2023 71),Z5805,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2827,Z6940,Z2827,Z2827⟩⟩,⟨⟨(R Z514 u12 12),Z4302,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1347,(R Z5342 u96 96),Z1347,Z1347⟩,⟨(R Z2240 u75 75),Z6030,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u57 Z3033 57),(R Z7185 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z699,Z4666,Z699,Z699⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R Z5480 u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨Z2402,Z6424,Z2402,Z2402⟩,⟨Z3375,Z7394,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3661,Z7690,(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5056 u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1871,(R (R Z5637 u96 96) u127 127),Z1871,Z1871⟩,⟨Z2666,Z6835,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1187,(R (R Z5189 u84 84) u127 127),Z1187,Z1187⟩,⟨(R u57 Z2089 57),(R Z5831 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2872 u127 127),Z6988,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),Z4399,(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R Z1392 u75 75),Z5386,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u76 Z2272 76),Z6120,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3119 u128 128),(R Z7239 u75 75),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4726 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5510 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2450 u127 127),Z6572,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3430,Z7472,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,Z7719,(R u65 Z69 65)⟩,⟨Z984,(R Z5091 u84 84),Z984,Z984⟩,⟨(R Z1923 u69 69),(R Z5737 u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u100 Z2695 100),Z6878,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4131 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R Z5241 u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2140,(R Z5852 u127 127),Z2140,Z2140⟩,⟨Z2917,Z7036,Z2917,Z2917⟩⟩,⟨⟨Z635,(R Z4463 u96 96),Z635,Z635⟩,⟨(R u76 Z1430 76),(R Z5416 u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2295,(R Z6232 u75 75),Z2295,Z2295⟩,⟨(R u64 Z3220 64),(R Z7274 u75 75),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z788,(R Z4939 u96 96),Z788,Z788⟩,⟨(R Z1734 u36 36),(R Z5558 u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2503 u128 128),Z6704,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3501,Z7518,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3778,Z7755,(R (R Z166 u12 12) u36 36)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u87 87),(R (R Z5124 u84 84) u96 96),(R (R u85 (R Z1073 u69 69) 85) u87 87),(R (R u85 (R Z1073 u69 69) 85) u87 87)⟩,⟨Z1977,(R Z5773 u127 127),Z1977,Z1977⟩,⟨(R u85 Z2761 85),Z6898,(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨Z440,(R (R Z4187 u84 84) u127 127),Z440,Z440⟩,⟨Z1302,(R Z5302 u127 127),Z1302,Z1302⟩,⟨Z2189,(R Z5871 u127 127),Z2189,Z2189⟩,⟨(R u121 Z2958 121),Z7101,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4594,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),(R Z5434 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2344,Z6308,Z2344,Z2344⟩,⟨Z3320,Z7326,Z3320,Z3320⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z4980 u96 96),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1782,(R Z5601 u96 96),Z1782,Z1782⟩,⟨Z2576,(R Z6760 u75 75),Z2576,Z2576⟩,⟨Z3563,Z7579,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,Z7604,(R u1 Z17 1)⟩,⟨(R Z916 u84 84),(R Z5035 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5624 u96 96) u127 127),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2646,Z6808,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z304 7),Z3824,Z7813,(R u7 Z304 7)⟩,⟨Z1114,(R Z5172 u84 84),Z1114,Z1114⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5813 u127 127),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2836,Z6953,Z2836,Z2836⟩⟩,⟨⟨Z519,(R Z4319 u96 96),Z519,Z519⟩,⟨Z1361,(R Z5346 u96 96),Z1361,Z1361⟩,⟨Z2245,Z6044,Z2245,Z2245⟩,⟨(R u121 Z3048 121),(R Z7202 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z703,Z4682,Z703,Z703⟩,⟨Z1611,Z5486,Z1611,Z1611⟩,⟨Z2413,Z6444,Z2413,Z2413⟩,⟨Z3384,Z7412,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,Z7697,(R u1 Z38 1)⟩,⟨Z972,(R Z5067 u84 84),Z972,Z972⟩,⟨Z1885,(R Z5641 u96 96),Z1885,Z1885⟩,⟨Z2671,Z6841,Z2671,Z2671⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z4071 u96 96),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1197,(R Z5195 u96 96),Z1197,Z1197⟩,⟨(R u57 Z2100 57),(R Z5837 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7003,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4429 u96 96),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1396,Z5393,Z1396,Z1396⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z6172 u75 75),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7247 u75 75),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4904 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R Z5514 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6592,Z2454,Z2454⟩,⟨Z3447,Z7490,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3738,Z7730,(R u7 (R u1 Z89 1) 7)⟩,⟨Z988,(R Z5099 u84 84),Z988,Z988⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5748,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2703,(R Z6884 u75 75),Z2703,Z2703⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4147 u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1248 57),(R (R Z5246 u96 96) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5858,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2945 57),(R Z7051 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z644,Z4539,Z644,Z644⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),Z5421,(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6252,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7279 u75 75),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u76 Z802 76),Z4952,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1740 100),(R Z5565 u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2518 57),Z6718,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3509,Z7522,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3784,Z7769,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z5146 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z5782 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2803 126),(R Z6915 u75 75),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z469 76),Z4214,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5311 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2196,(R Z5964 u75 75),Z2196,Z2196⟩,⟨(R u121 Z2962 121),Z7124,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z683,(R Z4618 u127 127),Z683,Z683⟩,⟨Z1555,(R Z5438 u96 96),Z1555,Z1555⟩,⟨(R u126 Z2377 126),Z6348,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3324,Z7358,Z3324,Z3324⟩⟩,⟨⟨Z875,(R Z4985 u96 96),Z875,Z875⟩,⟨(R Z1790 u36 36),(R Z5606 u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6777,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3569,Z7586,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7616,(R u65 Z22 65)⟩,⟨Z926,Z5040,Z926,Z926⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5629 u96 96),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2657,Z6814,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z309 7),Z3835,Z7830,(R u7 Z309 7)⟩,⟨Z1128,(R Z5178 u84 84),Z1128,Z1128⟩,⟨(R u104 Z2070 104),Z5817,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2842,Z6961,Z2842,Z2842⟩⟩,⟨⟨(R u76 Z586 76),Z4342,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1372,(R Z5350 u96 96),Z1372,Z1372⟩,⟨(R (R Z2264 u12 12) u36 36),Z6068,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R Z3069 u127 127),(R Z7216 u75 75),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4699,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u64 Z1616 64),Z5496,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2426,Z6512,Z2426,Z2426⟩,⟨Z3412,Z7421,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,Z7702,(R u1 Z42 1)⟩,⟨Z976,(R (R Z5075 u84 84) u96 96),Z976,Z976⟩,⟨Z1903,(R (R Z5646 u96 96) u127 127),Z1903,Z1903⟩,⟨Z2679,Z6847,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z337 7),Z4110,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1204,(R Z5209 u96 96),Z1204,Z1204⟩,⟨(R u121 Z2117 121),(R Z5842 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z2887 64),Z7020,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z620,(R Z4434 u96 96),Z620,Z620⟩,⟨Z1403,Z5399,Z1403,Z1403⟩,⟨(R u76 Z2281 76),(R Z6192 u75 75),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3198 126),(R Z7255 u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z758,(R Z4914 u84 84),Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5518 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2476 u40 40) u46 46),Z6632,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3456,Z7497,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3752,Z7737,(R u71 (R u65 Z115 65) 71)⟩,⟨Z992,(R Z5108 u84 84),Z992,Z992⟩,⟨(R u104 Z1953 104),Z5755,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2714 u84 84),Z6888,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4163 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R Z5276 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,(R Z5862 u127 127),Z2171,Z2171⟩,⟨(R u121 Z2949 121),Z7073,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z650 u69 69),Z4567,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u85 Z1475 85),Z5425,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2325,Z6268,Z2325,Z2325⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7290 u75 75),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z833 u21 21),Z4961,(R Z833 u21 21),(R Z833 u21 21)⟩,⟨(R u100 Z1750 100),(R Z5576 u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2542 121),Z6729,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3530,Z7542,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z268,Z3793,Z7779,Z268⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),(R Z5151 u84 84),(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5792,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z2812 126),Z6923,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z476,(R Z4251 u127 127),Z476,Z476⟩,⟨Z1331,Z5319,Z1331,Z1331⟩,⟨Z2210,Z5980,Z2210,Z2210⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7138,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z687,Z4639,Z687,Z687⟩,⟨Z1563,(R (R Z5442 u96 96) u127 127),Z1563,Z1563⟩,⟨(R u126 Z2386 126),Z6376,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3351,Z7366,Z3351,Z3351⟩⟩,⟨⟨Z882,(R Z4989 u96 96),Z882,Z882⟩,⟨(R u100 Z1794 100),(R Z5610 u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2607,Z6789,Z2607,Z2607⟩,⟨Z3575,Z7590,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,Z7596,(R u1 Z6 1)⟩,⟨Z908,Z5014,Z908,Z908⟩,⟨Z1817,(R Z5617 u96 96),Z1817,Z1817⟩,⟨Z2613,Z6799,Z2613,Z2613⟩⟩,⟨⟨Z293,Z3805,Z7791,Z293⟩,⟨(R u85 Z1106 85),(R Z5159 u84 84),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u71 Z2019 71),Z5799,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2821,Z6930,Z2821,Z2821⟩⟩,⟨⟨(R u76 Z482 76),Z4291,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1340,(R Z5326 u127 127),Z1340,Z1340⟩,⟨(R Z2237 u75 75),Z6008,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u57 Z3030 57),Z7168,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z693,Z4655,Z693,Z693⟩,⟨Z1578,Z5473,Z1578,Z1578⟩,⟨(R u126 Z2394 126),Z6410,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3359,Z7384,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,Z7631,(R u65 Z31 65)⟩,⟨Z943,Z5052,Z943,Z943⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5634 u96 96),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2663,Z6830,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z317 7),Z3866,Z7852,(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z5185 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2080 104),(R Z5827 u127 127),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2854,Z6969,Z2854,Z2854⟩⟩,⟨⟨(R u76 Z591 76),(R Z4366 u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1389,Z5382,Z1389,Z1389⟩,⟨Z2269,(R Z6104 u75 75),Z2269,Z2269⟩,⟨Z3106,(R Z7223 u75 75),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z720 7),(R Z4719 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z5506,Z1659,Z1659⟩,⟨Z2440,Z6548,Z2440,Z2440⟩,⟨Z3425,Z7459,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,Z7715,(R u65 Z66 65)⟩,⟨Z981,(R (R Z5087 u84 84) u127 127),Z981,Z981⟩,⟨(R Z1920 u69 69),(R (R Z5651 u96 96) u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2692 u36 36),Z6867,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4126 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z5237 u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2126 121),(R Z5849 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2911,Z7031,Z2911,Z2911⟩⟩,⟨⟨Z629,(R Z4458 u96 96),Z629,Z629⟩,⟨(R Z1415 u12 12),(R Z5411 u127 127),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6220 u75 75),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u126 Z3209 126),(R Z7264 u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z782,Z4931,Z782,Z782⟩,⟨Z1712,Z5544,Z1712,Z1712⟩,⟨Z2493,Z6664,Z2493,Z2493⟩,⟨Z3472,Z7514,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3763,Z7751,(R (R Z163 u12 12) u36 36)⟩,⟨(R u85 Z1067 85),(R (R Z5120 u84 84) u96 96),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u104 Z1965 104),Z5769,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2745 u21 21) u61 61),Z6894,(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4179 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5292,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,(R Z5868 u127 127),Z2186,Z2186⟩,⟨(R u121 Z2955 121),Z7096,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z657,Z4582,Z657,Z657⟩,⟨(R u126 Z1535 126),(R Z5430 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,Z6292,Z2336,Z2336⟩,⟨Z3317,Z7316,Z3317,Z3317⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z4972,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1763,(R Z5585 u127 127),Z1763,Z1763⟩,⟨(R u121 Z2551 121),(R Z6751 u75 75),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3547,Z7564,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,Z7601,(R u1 Z14 1)⟩,⟨(R Z912 u84 84),Z5023,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1848 100),(R Z5621 u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2632,Z6804,Z2632,Z2632⟩⟩,⟨⟨(R Z297 u69 69),Z3818,Z7796,(R Z297 u69 69)⟩,⟨(R u85 Z1110 85),(R Z5165 u84 84),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z5806 u127 127),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z2828,Z6942,Z2828,Z2828⟩⟩,⟨⟨(R Z515 u12 12),Z4303,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1349,(R Z5343 u96 96),Z1349,Z1349⟩,⟨(R Z2241 u75 75),Z6032,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u57 Z3034 57),(R Z7193 u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z700,(R Z4670 u127 127),Z700,Z700⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z5481,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨Z2404,Z6428,Z2404,Z2404⟩,⟨Z3376,Z7398,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3663,Z7693,Z35⟩,⟨(R Z967 u84 84),(R (R Z5060 u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1876,(R Z5638 u96 96),Z1876,Z1876⟩,⟨Z2667,Z6837,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z327 71),(R Z4050 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1191,(R Z5190 u84 84),Z1191,Z1191⟩,⟨(R u57 Z2091 57),Z5832,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6990,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),Z4411,(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨(R Z1393 u75 75),Z5388,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2274,Z6136,Z2274,Z2274⟩,⟨(R Z3120 u128 128),(R Z7241 u75 75),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4727 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1677 1),(R Z5511 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2451 u127 127),Z6576,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3441,Z7484,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3732,Z7727,(R u65 Z70 65)⟩,⟨Z985,(R Z5093 u84 84),Z985,Z985⟩,⟨Z1924,Z5741,Z1924,Z1924⟩,⟨Z2697,Z6879,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4138 u84 84) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z5243 u96 96),Z1235,Z1235⟩,⟨Z2145,Z5854,Z2145,Z2145⟩,⟨(R u104 Z2920 104),(R Z7040 u75 75),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z637,(R (R Z4466 u96 96) u127 127),Z637,Z637⟩,⟨(R u76 Z1436 76),(R Z5417 u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2310,Z6236,Z2310,Z2310⟩,⟨(R u64 Z3221 64),(R Z7275 u75 75),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u76 Z791 76),Z4946,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1735 u36 36),Z5559,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2507,Z6708,Z2507,Z2507⟩,⟨Z3503,Z7519,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3780,Z7757,(R u100 (R u76 Z182 76) 100)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5125 u84 84) u96 96),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u7 Z1990 7),Z5774,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u85 Z2764 85),Z6899,(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨Z459,Z4191,Z459,Z459⟩,⟨(R (R Z1310 u30 30) u58 58),Z5305,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2191,(R Z5872 u127 127),Z2191,Z2191⟩,⟨(R u121 Z2959 121),Z7105,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4602,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R Z5435 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2345,Z6316,Z2345,Z2345⟩,⟨Z3321,Z7328,Z3321,Z3321⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R Z4982 u96 96),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R Z1787 u36 36),(R Z5603 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6761 u75 75),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3564,Z7581,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z7605,(R u1 Z18 1)⟩,⟨Z917,Z5036,Z917,Z917⟩,⟨(R u100 Z1852 100),(R Z5625 u96 96),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2649,Z6809,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z305 7),Z3825,Z7827,(R u7 Z305 7)⟩,⟨Z1115,(R Z5173 u84 84),Z1115,Z1115⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5814,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z2837,Z6955,Z2837,Z2837⟩⟩,⟨⟨(R u76 Z583 76),Z4330,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1363,(R Z5347 u96 96),Z1363,Z1363⟩,⟨Z2248,Z6048,Z2248,Z2248⟩,⟨(R u121 Z3058 121),(R Z7204 u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z704,Z4683,Z704,Z704⟩,⟨Z1612,(R Z5487 u127 127),Z1612,Z1612⟩,⟨Z2415,Z6448,Z2415,Z2415⟩,⟨Z3385,Z7413,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3679,Z7698,(R u1 Z39 1)⟩,⟨Z973,(R Z5068 u84 84),Z973,Z973⟩,⟨Z1893,(R (R Z5642 u96 96) u127 127),Z1893,Z1893⟩,⟨Z2673,Z6844,Z2673,Z2673⟩⟩,⟨⟨Z334,Z4099,Z334,Z334⟩,⟨Z1200,Z5201,Z1200,Z1200⟩,⟨(R u57 Z2102 57),Z5838,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z2877 u87 87) u127 127),Z7005,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z599,(R Z4430 u96 96),Z599,Z599⟩,⟨Z1398,Z5395,Z1398,Z1398⟩,⟨(R u76 Z2278 76),(R Z6176 u75 75),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7248 u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4905 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R Z5515 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z6596,Z2461,Z2461⟩,⟨Z3451,Z7491,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,Z7732,(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,(R Z5100 u84 84),Z989,Z989⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5749 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u100 Z2704 100),Z6885,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4150 u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1265 121),Z5261,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5859 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2946 57),Z7059,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z646 u69 69),Z4543,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5422,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6256,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7287 u75 75),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z808 u96 96),(R Z4953 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1741 100),Z5567,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2535 121),Z6720,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3512,Z7529,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3786,Z7773,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1097 u21 21) u30 30),(R (R Z5147 u84 84) u127 127),(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨(R u7 Z1996 7),(R Z5787 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2806 126),Z6918,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4231,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5312 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2198,Z5968,Z2198,Z2198⟩,⟨(R u121 Z2963 121),Z7126,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z684,(R Z4619 u127 127),Z684,Z684⟩,⟨Z1557,(R Z5439 u96 96),Z1557,Z1557⟩,⟨(R u126 Z2380 126),Z6352,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3325,Z7360,Z3325,Z3325⟩⟩,⟨⟨Z877,(R Z4986 u96 96),Z877,Z877⟩,⟨Z1791,(R (R Z5607 u96 96) u127 127),Z1791,Z1791⟩,⟨(R (R Z2586 u54 54) u58 58),Z6779,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3570,Z7587,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z7619,(R u65 Z23 65)⟩,⟨Z938,(R Z5041 u127 127),Z938,Z938⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5630 u96 96),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2658,Z6815,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z310 7),Z3837,Z7831,(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),(R Z5180 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2071 104),Z5818,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2847,Z6962,Z2847,Z2847⟩⟩,⟨⟨(R u76 Z587 76),Z4343,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1376,(R (R Z5351 u96 96) u127 127),Z1376,Z1376⟩,⟨(R Z2265 u12 12),Z6076,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3071,(R Z7217 u75 75),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z713 7),Z4702,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1623,(R Z5498 u127 127),Z1623,Z1623⟩,⟨Z2427,Z6524,Z2427,Z2427⟩,⟨Z3413,Z7435,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,Z7703,(R u1 Z44 1)⟩,⟨Z977,(R Z5078 u84 84),Z977,Z977⟩,⟨Z1905,(R Z5647 u96 96),Z1905,Z1905⟩,⟨Z2681,Z6852,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z339 7),Z4111,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1205,(R Z5221 u127 127),Z1205,Z1205⟩,⟨(R u121 Z2119 121),Z5844,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z2896 64),Z7023,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z621,(R Z4442 u96 96),Z621,Z621⟩,⟨Z1405,Z5400,Z1405,Z1405⟩,⟨(R u100 Z2282 100),(R Z6196 u75 75),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3199 126),(R Z7258 u75 75),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z761,(R Z4915 u84 84),Z761,Z761⟩,⟨(R u65 Z1701 65),(R Z5519 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u104 Z2482 104),Z6644,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3458,Z7498,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,Z7738,(R u71 (R u65 Z126 65) 71)⟩,⟨Z994,(R (R Z5114 u84 84) u127 127),Z994,Z994⟩,⟨(R u104 Z1954 104),Z5756,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2719,Z6890,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z398 1),(R Z4166 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z5278,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2177,Z5864,Z2177,Z2177⟩,⟨(R u121 Z2950 121),Z7078,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z651 u69 69),Z4570,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u85 Z1481 85),Z5426,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2326,Z6272,Z2326,Z2326⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7298,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4962,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1752 100),Z5578,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2544 121),Z6735,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3531,Z7550,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z269,Z3794,Z7780,Z269⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5152 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5794,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z2813 126),Z6924,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4259,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1336,Z5320,Z1336,Z1336⟩,⟨Z2220,Z5988,Z2220,Z2220⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7143,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z689,(R Z4646 u127 127),Z689,Z689⟩,⟨Z1564,(R Z5463 u127 127),Z1564,Z1564⟩,⟨(R u126 Z2388 126),Z6380,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3352,Z7367,Z3352,Z3352⟩⟩,⟨⟨Z895,(R (R Z4990 u96 96) u127 127),Z895,Z895⟩,⟨(R u100 Z1796 100),(R Z5613 u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2608,Z6791,Z2608,Z2608⟩,⟨Z3577,Z7591,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,Z7597,(R u1 Z7 1)⟩,⟨Z909,(R Z5020 u127 127),Z909,Z909⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5618 u96 96),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2619,Z6800,Z2619,Z2619⟩⟩,⟨⟨(R Z294 u69 69),Z3806,Z7792,(R Z294 u69 69)⟩,⟨(R u85 Z1107 85),(R Z5162 u84 84),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u71 Z2021 71),Z5800,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2825,Z6931,Z2825,Z2825⟩⟩,⟨⟨Z483,Z4294,Z483,Z483⟩,⟨Z1341,(R Z5327 u96 96),Z1341,Z1341⟩,⟨(R Z2238 u75 75),Z6020,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u57 Z3031 57),(R Z7179 u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z695,Z4662,Z695,Z695⟩,⟨Z1591,Z5475,Z1591,Z1591⟩,⟨Z2396,Z6412,Z2396,Z2396⟩,⟨Z3372,Z7392,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,Z7632,(R u65 Z32 65)⟩,⟨Z958,(R Z5053 u127 127),Z958,Z958⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5635 u96 96),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2664,Z6832,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z319 71),Z3868,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R (R Z5186 u84 84) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,⟨Z2857,Z6970,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z592 76),(R Z4367 u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1390 u75 75),Z5383,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u100 Z2270 100),Z6108,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3117,(R Z7224 u75 75),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z722 7),Z4722,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z5507 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2448 u127 127),Z6560,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3427,Z7470,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3726,Z7716,(R u65 Z67 65)⟩,⟨Z982,(R Z5088 u84 84),Z982,Z982⟩,⟨(R Z1921 u69 69),(R (R Z5652 u96 96) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2693,Z6870,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z363 71),(R Z4127 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R Z5238 u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2128 121),Z5850,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u104 Z2914 104),Z7032,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z631,(R Z4459 u96 96),Z631,Z631⟩,⟨(R u76 Z1423 76),Z5413,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2287 76),(R Z6224 u75 75),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7269 u75 75),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z783 u12 12),Z4932,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1729,(R Z5550 u127 127),Z1729,Z1729⟩,⟨(R u104 Z2495 104),Z6668,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3477,Z7515,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3775,Z7752,(R Z164 u36 36)⟩,⟨(R (R u85 (R Z1070 u69 69) 85) u87 87),(R (R Z5121 u84 84) u96 96),(R (R u85 (R Z1070 u69 69) 85) u87 87),(R (R u85 (R Z1070 u69 69) 85) u87 87)⟩,⟨(R u104 Z1966 104),Z5771,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u85 Z2755 85),Z6895,(R u85 Z2755 85),(R u85 Z2755 85)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4182 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1282,(R Z5297 u127 127),Z1282,Z1282⟩,⟨Z2187,Z5869,Z2187,Z2187⟩,⟨(R u121 Z2956 121),Z7097,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z663,(R Z4586 u127 127),Z663,Z663⟩,⟨(R u126 Z1536 126),(R Z5432 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2339,Z6296,Z2339,Z2339⟩,⟨Z3318,Z7322,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z851 65),Z4975,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5586 u127 127),Z1765,Z1765⟩,⟨Z2556,(R Z6753 u75 75),Z2556,Z2556⟩,⟨Z3548,Z7566,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3609,Z7602,(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R Z5028 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5622 u96 96),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2635,Z6805,Z2635,Z2635⟩⟩,⟨⟨(R Z298 u69 69),Z3821,Z7800,(R Z298 u69 69)⟩,⟨(R u85 Z1112 85),(R Z5170 u84 84),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u104 Z2058 104),Z5809,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2829,Z6944,Z2829,Z2829⟩⟩,⟨⟨(R Z517 u12 12),(R Z4311 u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1355,(R Z5344 u96 96),Z1355,Z1355⟩,⟨Z2242,(R Z6036 u75 75),Z2242,Z2242⟩,⟨(R u121 Z3046 121),(R Z7195 u75 75),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z701,(R Z4671 u127 127),Z701,Z701⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z5483,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2406,Z6436,Z2406,Z2406⟩,⟨Z3378,Z7400,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,Z7695,(R u1 Z36 1)⟩,⟨(R Z969 u87 87),(R Z5064 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1877,(R Z5639 u96 96),Z1877,Z1877⟩,⟨Z2668,Z6838,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z329 71),Z4059,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1193,(R (R Z5191 u84 84) u127 127),Z1193,Z1193⟩,⟨(R u57 Z2093 57),(R Z5834 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2874 u87 87),Z6997,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R Z4419 u127 127),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨Z1394,(R Z5389 u127 127),Z1394,Z1394⟩,⟨(R u76 Z2275 76),Z6138,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3121,(R Z7244 u75 75),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z739 71),(R Z4730 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1678 1),(R Z5512 u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2452 u127 127),Z6580,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3443,Z7486,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,Z7728,(R u65 Z71 65)⟩,⟨Z986,(R Z5094 u84 84),Z986,Z986⟩,⟨Z1931,(R Z5742 u127 127),Z1931,Z1931⟩,⟨(R u100 Z2698 100),Z6881,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4139 u84 84) u96 96),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1239 57),(R Z5244 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z5855,Z2151,Z2151⟩,⟨(R u104 Z2923 104),(R Z7042 u75 75),(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z638,(R (R Z4467 u96 96) u127 127),Z638,Z638⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5418 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6240,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3231,(R Z7276 u75 75),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z797 76),Z4948,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1736 u36 36),Z5561,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2509 57),Z6712,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z7520,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3782,Z7763,(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u87 87),(R (R (R Z5126 u84 84) u96 96) u127 127),(R (R u85 (R Z1075 u69 69) 85) u87 87),(R (R u85 (R Z1075 u69 69) 85) u87 87)⟩,⟨(R u7 Z1992 7),(R Z5778 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2766,Z6900,Z2766,Z2766⟩⟩,⟨⟨(R Z462 u12 12),(R Z4203 u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5306 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2193,Z5956,Z2193,Z2193⟩,⟨(R u121 Z2960 121),Z7119,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z679,Z4610,Z679,Z679⟩,⟨Z1553,(R Z5436 u96 96),Z1553,Z1553⟩,⟨Z2346,Z6328,Z2346,Z2346⟩,⟨Z3322,Z7344,Z3322,Z3322⟩⟩,⟨⟨Z864,(R Z4983 u96 96),Z864,Z864⟩,⟨(R Z1788 u36 36),(R Z5604 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6770,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3566,Z7582,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7614,(R u65 Z19 65)⟩,⟨Z919,Z5037,Z919,Z919⟩,⟨(R u100 Z1854 100),(R Z5626 u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2652,Z6811,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z306 7),Z3830,Z7828,(R u7 Z306 7)⟩,⟨Z1116,(R Z5176 u84 84),Z1116,Z1116⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z5815 u127 127),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z2838,Z6957,Z2838,Z2838⟩⟩,⟨⟨(R u76 Z584 76),Z4331,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1365,(R Z5348 u96 96),Z1365,Z1365⟩,⟨Z2254,Z6052,Z2254,Z2254⟩,⟨(R u121 Z3059 121),(R Z7208 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z705,(R Z4691 u127 127),Z705,Z705⟩,⟨Z1614,Z5492,Z1614,Z1614⟩,⟨Z2418,Z6500,Z2418,Z2418⟩,⟨Z3386,Z7414,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,Z7699,(R u1 Z40 1)⟩,⟨Z974,(R (R Z5072 u84 84) u127 127),Z974,Z974⟩,⟨Z1894,(R Z5643 u96 96),Z1894,Z1894⟩,⟨Z2675,Z6845,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z335 7),Z4102,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1202,(R Z5207 u127 127),Z1202,Z1202⟩,⟨(R u121 Z2112 121),Z5839,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2878,Z7007,Z2878,Z2878⟩⟩,⟨⟨Z606,(R Z4431 u96 96),Z606,Z606⟩,⟨Z1399,(R Z5396 u127 127),Z1399,Z1399⟩,⟨(R u100 Z2279 100),(R Z6180 u75 75),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7253 u75 75),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4908 u84 84) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R Z5516 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u64 Z2464 64),Z6600,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3454,Z7494,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3741,Z7734,(R u7 (R u1 Z100 1) 7)⟩,⟨Z990,(R (R Z5101 u84 84) u127 127),Z990,Z990⟩,⟨(R u104 Z1951 104),(R Z5751 u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u100 Z2706 100),Z6886,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z387,(R Z4154 u84 84),Z387,Z387⟩,⟨(R u121 Z1268 121),(R Z5267 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5860,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2947 57),Z7064,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z647 u69 69),(R Z4551 u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R Z1471 u21 21) u30 30) u61 61),Z5423,(R (R (R Z1471 u21 21) u30 30) u61 61),(R (R (R Z1471 u21 21) u30 30) u61 61)⟩,⟨Z2322,Z6260,Z2322,Z2322⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7288 u75 75),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z811,Z4958,Z811,Z811⟩,⟨Z1744,Z5570,Z1744,Z1744⟩,⟨(R u121 Z2538 121),Z6725,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3515,Z7537,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z247,Z3789,Z7774,Z247⟩,⟨(R (R Z1099 u21 21) u54 54),(R Z5148 u84 84),(R (R Z1099 u21 21) u54 54),(R (R Z1099 u21 21) u54 54)⟩,⟨(R u7 Z1997 7),(R Z5788 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2807 126),Z6919,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z472,Z4239,Z472,Z472⟩,⟨Z1325,(R Z5314 u96 96),Z1325,Z1325⟩,⟨Z2204,Z5972,Z2204,Z2204⟩,⟨(R u121 Z2964 121),Z7134,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z685,Z4630,Z685,Z685⟩,⟨Z1558,(R Z5440 u96 96),Z1558,Z1558⟩,⟨(R u126 Z2382 126),Z6360,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3326,Z7362,Z3326,Z3326⟩⟩,⟨⟨Z878,(R Z4987 u96 96),Z878,Z878⟩,⟨(R u100 Z1792 100),(R Z5608 u96 96),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2602,Z6780,Z2602,Z2602⟩,⟨Z3572,Z7588,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,Z7627,(R u65 Z25 65)⟩,⟨Z940,Z5045,Z940,Z940⟩,⟨(R u100 Z1859 100),(R (R Z5631 u96 96) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2660,Z6816,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z314 7),Z3841,Z7837,(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R Z5181 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5821,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2848,Z6965,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z588 76),Z4350,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1378,Z5373,Z1378,Z1378⟩,⟨(R (R Z2266 u12 12) u36 36),Z6080,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u64 Z3088 64),(R Z7218 u75 75),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4706 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u64 Z1625 64),(R Z5502 u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2428,Z6528,Z2428,Z2428⟩,⟨Z3415,Z7442,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,Z7704,(R u65 Z62 65)⟩,⟨Z978,(R Z5079 u84 84),Z978,Z978⟩,⟨Z1908,(R Z5648 u96 96),Z1908,Z1908⟩,⟨Z2684,Z6853,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z340 7),(R Z4119 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1206,(R Z5222 u96 96),Z1206,Z1206⟩,⟨(R u121 Z2121 121),Z5845,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u104 Z2907 104),Z7024,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z625,(R Z4443 u96 96),Z625,Z625⟩,⟨Z1407,Z5401,Z1407,Z1407⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6200 u75 75),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u126 Z3204 126),(R Z7261 u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z774,(R (R Z4920 u84 84) u127 127),Z774,Z774⟩,⟨(R u65 Z1703 65),(R (R Z5520 u96 96) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2485 104),Z6648,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3469,Z7499,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,Z7739,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 Z1054 85),(R (R Z5117 u84 84) u96 96),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z1955,Z5758,Z1955,Z1955⟩,⟨(R (R Z2740 u54 54) u61 61),Z6891,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4167 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5282,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2180,(R Z5865 u127 127),Z2180,Z2180⟩,⟨(R u121 Z2952 121),Z7080,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z652,Z4575,Z652,Z652⟩,⟨(R u85 Z1487 85),Z5427,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2330,Z6280,Z2330,Z2330⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7303,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z4964,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u100 Z1753 100),(R Z5580 u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2547 121),Z6737,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3533,Z7554,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z270,Z3799,Z7781,Z270⟩,⟨(R u85 Z1103 85),(R Z5155 u84 84),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5796,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z2815 126),Z6925,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4263 u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1337,Z5322,Z1337,Z1337⟩,⟨Z2226,Z5992,Z2226,Z2226⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7154,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z690,(R Z4647 u127 127),Z690,Z690⟩,⟨Z1566,Z5466,Z1566,Z1566⟩,⟨(R u126 Z2390 126),Z6396,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3353,Z7368,Z3353,Z3353⟩⟩,⟨⟨Z897,Z5003,Z897,Z897⟩,⟨(R u100 Z1799 100),(R Z5614 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2610,Z6793,Z2610,Z2610⟩,⟨Z3579,Z7593,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31576 ok31576)
