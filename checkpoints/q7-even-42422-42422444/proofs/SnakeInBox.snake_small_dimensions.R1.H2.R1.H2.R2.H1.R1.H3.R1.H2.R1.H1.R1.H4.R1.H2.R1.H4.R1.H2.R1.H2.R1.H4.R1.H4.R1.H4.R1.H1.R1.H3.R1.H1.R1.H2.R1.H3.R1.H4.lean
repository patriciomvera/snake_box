import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s32043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960223064088) (lf 57349) (lf 57349)) (node (lf 4228128799) (lf 7969624018563054534664) (lf 4228128799) (lf 4228128799)) (node (lf 125908377215173) (lf 7305793443383040573466) (lf 125908377215173) (lf 125908377215173)) (lf 13208364209916567371814)) (node (node (lf 79791760533807327459983364) (lf 704519) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11678310534) (lf 936823496263729160) (lf 11678310534) (lf 11678310534)) (node (lf 58829174317131) (lf 792724800862027814) (lf 58829174317131) (lf 58829174317131)) (lf 1933532)) (node (node (lf 5435957261) (lf 1080966175619760156) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693907596) (lf 792710507210866700) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972619) (lf 972878681561825336) (lf 14966972619) (lf 14966972619)) (lf 3195173)) (node (node (lf 18143619768329) (lf 13690830902) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339772715033) (lf 6051225692985136201750) (lf 31339772715033) (lf 31339772715033)) (lf 14564360392) (lf 3211601))) (node (node (node (lf 1335429) (lf 9060532264) (lf 1335429) (lf 1335429)) (node (lf 14966579351) (lf 675614717875765256) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 7305766425083811184672) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 131407546245291)) (node (node (lf 1400971) (lf 15704580202) (lf 1400971) (lf 1400971)) (node (lf 57728185999397) (lf 7453151215494289850380) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634058124478159274122) (lf 7674737338654227218470) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3178761)) (node (node (lf 14027202705) (lf 12080021544) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 5682272796012252938260) (lf 12819243183) (lf 12819243183)) (node (lf 941365585509941392) (lf 7969930297422576746566) (lf 941365585509941392) (lf 941365585509941392)) (lf 3457325)) (node (node (lf 84628054252200188107210772) (lf 12483084346) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 34638576148527) (lf 6272640665065582018582) (lf 34638576148527) (lf 34638576148527)) (lf 122060489179290) (lf 3391835))) (node (node (node (lf 4630585349) (lf 12080021511) (lf 4630585349) (lf 4630585349)) (node (lf 93469629776035) (lf 6494001586253917896712) (lf 93469629776035) (lf 93469629776035)) (node (lf 44535120453641) (lf 747687705076613156) (lf 44535120453641) (lf 44535120453641)) (lf 15906676909)) (node (node (lf 7527046280383705464964) (lf 116553870016536) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884532267569981440010) (lf 675616916899020812) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 7453313361573549899818) (lf 112713566560397) (lf 112713566560397)) (lf 3293455)) (node (node (lf 83417800140907063963435012) (lf 704552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 7305631310497920057364) (lf 11879702701) (lf 11879702701)) (lf 1531272257522401300) (lf 3277113)) (node (node (lf 120409073868947) (lf 1026932872072429644) (lf 120409073868947) (lf 120409073868947)) (node (lf 12752191664) (lf 882787997316579350) (lf 12752191664) (lf 12752191664)) (lf 6376071249) (lf 3408231))) (node (node (node (lf 13221798021) (lf 109960223178824) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682631049378) (lf 7674674271766769500168) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 110514274869385) (lf 7453340379872779288612) (lf 110514274869385) (lf 110514274869385)) (lf 16040943791)) (node (node (lf 1433745) (lf 131955086163992) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 7453223273088327909388) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 972874283515314224) (lf 1695823) (lf 1695823)) (lf 3162395)) (node (node (lf 30238650343447) (lf 128654404042796) (lf 30238650343447) (lf 30238650343447)) (node (lf 1387137825643986964) (lf 7969822183543728963604) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 12617996333166656897046) (lf 3342661)) (node (node (lf 88521223397517) (lf 125358956118106) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 7969714100451206758426) (lf 55530505183301) (lf 55530505183301)) (lf 1603338648727339076) (lf 3359091)))) (node (node (node (node (lf 548869) (lf 1138712) (lf 548869) (lf 548869)) (node (lf 6375596059) (lf 6124985639985762959368) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 7305649331493499338784) (lf 125908377182341) (lf 125908377182341)) (lf 57731273498665)) (node (node (lf 79174032212100) (lf 131956025802763) (lf 79174032212100) (lf 79174032212100)) (node (lf 22542605918217) (lf 1071931485487693832) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385855918090) (lf 7453313359374526644262) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16040845503)) (node (node (lf 3288604689) (lf 10469687324) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 7969822179145682452492) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 891817186803892286) (lf 16040845519) (lf 16040845519)) (lf 3227943)) (node (node (lf 48929945346057) (lf 1053967664244621366) (lf 48929945346057) (lf 48929945346057)) (node (lf 1531963) (lf 693636812966674454) (lf 1531963) (lf 1531963)) (lf 1558297154224275530) (lf 3375445))) (node (node (node (lf 1597575) (lf 1138728) (lf 1597575) (lf 1597575)) (node (lf 10625473221738958618640) (lf 7010456377123196321800) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 927851487757353094) (lf 7453376406470775062560) (lf 927851487757353094) (lf 927851487757353094)) (lf 130857723322538)) (node (node (lf 42334217707533) (lf 1966091) (lf 42334217707533) (lf 42334217707533)) (node (lf 57727649128457) (lf 666609717644263436) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 909818391173873702) (lf 42336231399437) (lf 42336231399437)) (lf 3293449)) (node (node (lf 1812111379) (lf 954873077803057192) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 6789077440436839301140) (lf 16040452267) (lf 16040452267)) (node (lf 1080978823225868432) (lf 8191327257303536304202) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3244337)) (node (node (lf 50031738724379) (lf 8412670170690432434248) (lf 50031738724379) (lf 50031738724379)) (node (lf 1432179319744348190) (lf 747680008495218710) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 14832804045) (lf 3539291))) (node (node (node (lf 2483200005) (lf 16106569739) (lf 2483200005) (lf 2483200005)) (node (lf 55528894308389) (lf 747672311913824264) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852101) (lf 7674611236765148987428) (lf 48933703852101) (lf 48933703852101)) (lf 61030076833871)) (node (node (lf 253969) (lf 6845431832) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 6789095450437302304780) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 891806191687614506) (lf 130306155323589) (lf 130306155323589)) (lf 3227925)) (node (node (lf 99516339626131) (lf 15704342568) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686381) (lf 7453223277486374420500) (lf 16174686381) (lf 16174686381)) (lf 121510330671253) (lf 3506491)) (node (node (lf 8043618171440365453450) (lf 16107798604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 7969903249436533407766) (lf 1597507) (lf 1597507)) (lf 778273) (lf 3359083))) (node (node (node (lf 319495) (lf 13422878792) (lf 319495) (lf 319495)) (node (lf 1026919682631049348) (lf 7969849198544423469064) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119311039013061) (lf 909817291662245924) (lf 119311039013061) (lf 119311039013061)) (lf 132507191877809)) (node (node (lf 1695883) (lf 704536) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 6272640659568023879692) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 7453367412465659838520) (lf 7449747535) (lf 7449747535)) (lf 3293467)) (node (node (lf 84022336846697872777953286) (lf 109963242962996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12349513876) (lf 7674728321559367811092) (lf 12349513876) (lf 12349513876)) (lf 48934106603545) (lf 3260743)) (node (node (lf 88521223348365) (lf 15301656676) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926090784102505085681668) (lf 7453223280784909303834) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 130307497435301) (lf 3539315)))) (node (node (node (node (lf 548875) (lf 10470088732) (lf 548875) (lf 548875)) (node (lf 10805829787) (lf 666607518621007880) (lf 10805829787) (lf 10805829787)) (node (lf 8412670170696942895236) (lf 7305658338692754096160) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13282128667113555558440)) (node (node (lf 109960827576454) (lf 131956696973323) (lf 109960827576454) (lf 109960827576454)) (node (lf 57727649128487) (lf 6051198665889813790732) (lf 57727649128487) (lf 57727649128487)) (node (lf 129207314784459) (lf 828753597881057318) (lf 129207314784459) (lf 129207314784459)) (lf 3195139)) (node (node (lf 10805715085) (lf 128653330300956) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 7969876222341210996748) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 7674737355146901635140) (lf 114912858317001) (lf 114912858317001)) (lf 3408169)) (node (node (lf 48930482233365) (lf 1966134) (lf 48930482233365) (lf 48930482233365)) (node (lf 1414164371814629402) (lf 720658410730946582) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 122610379350219) (lf 3539285))) (node (node (node (lf 1335443) (lf 1026915279751708683) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 6125057697579801018376) (lf 1335331) (lf 1335331)) (node (lf 113263053914246) (lf 972865487422292000) (lf 113263053914246) (lf 113263053914246)) (lf 16175177963)) (node (node (lf 81000833945388945089052676) (lf 918820090991050776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 89464347826477860678565896) (lf 6124994649384040972300) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1495237412451287052) (lf 8781587019075087368230) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3244301)) (node (node (lf 10403094675) (lf 1053952271081603112) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 8781325800401094754324) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 972891875701358672) (lf 5839151171) (lf 5839151171)) (lf 3424565)) (node (node (lf 87421711769747) (lf 119860189937736) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564859) (lf 7969786155846221561878) (lf 1564859) (lf 1564859)) (lf 1826911) (lf 3514795))) (node (node (node (lf 10000343173) (lf 918836587893719098) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499043) (lf 7969759126551875895304) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166948361) (lf 7453277329477995986980) (lf 48933166948361) (lf 48933166948361)) (lf 1648378493627121710)) (node (node (lf 385035) (lf 12080021528) (lf 385035) (lf 385035)) (node (lf 8633859947400709554314) (lf 6272613637970259607564) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793800333) (lf 936842187961401386) (lf 121509793800333) (lf 121509793800333)) (lf 3211543)) (node (node (lf 117108525670533) (lf 102266124582956) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421747) (lf 7453232284685629177876) (lf 3691421747) (lf 3691421747)) (lf 120960574849172) (lf 3277119)) (node (node (lf 18143888236557) (lf 14227914836) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 972859989864153110) (lf 13356277955) (lf 13356277955)) (lf 663585) (lf 3506539))) (node (node (node (lf 1368199) (lf 131955086163979) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 882780300735184904) (lf 56628540203047) (lf 56628540203047)) (node (lf 972891882211819716) (lf 972867686445547556) (lf 972891882211819716) (lf 972891882211819716)) (lf 1085498367919390896)) (node (node (lf 1433759) (lf 15704342552) (lf 1433759) (lf 1433759)) (node (lf 130303739125925) (lf 7453232280287582666764) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989319) (lf 7969885253729721565240) (lf 6375989319) (lf 6375989319)) (lf 3473693)) (node (node (lf 86871553228934) (lf 119858847760436) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638441930775) (lf 7674755343157132083220) (lf 34638441930775) (lf 34638441930775)) (lf 5973385241) (lf 3195211)) (node (node (lf 720662262378037388) (lf 1966182) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111478853827) (lf 6494019610548032061466) (lf 117111478853827) (lf 117111478853827)) (lf 129757741613220) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98959536488459) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 7231799291609604079624) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 7453250305681208459296) (lf 56630687899719) (lf 56630687899719)) (lf 1630363545429098538)) (node (node (lf 352267) (lf 1106022) (lf 352267) (lf 352267)) (node (lf 31339370061861) (lf 6789068428839538032652) (lf 31339370061861) (lf 31339370061861)) (node (lf 8043708269824413548682) (lf 855775195645329446) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3318163)) (node (node (lf 11879456905) (lf 1026915279751708712) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 8781559983183671934988) (lf 7449468967) (lf 7449468967)) (node (lf 114912724066449) (lf 936856481612562500) (lf 114912724066449) (lf 114912724066449)) (lf 3244331)) (node (node (lf 31338296188937) (lf 116560715481146) (lf 31338296188937) (lf 31338296188937)) (node (lf 12752216218) (lf 6789140491931134230550) (lf 12752216218) (lf 12752216218)) (lf 122060556427466) (lf 3490135))) (node (node (node (lf 1089541) (lf 918833285130780683) (lf 1089541) (lf 1089541)) (node (lf 87650737709102135901454371) (lf 7453223270889304653832) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 57729259987013) (lf 7231871364596804927524) (lf 57729259987013) (lf 57729259987013)) (lf 16175177957)) (node (node (lf 112710479093893) (lf 94560953106456) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827831877675) (lf 7305586270103599759372) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323595) (lf 7231916403891613597738) (lf 130306155323595) (lf 130306155323595)) (lf 3162383)) (node (node (lf 29139004497941) (lf 1026932871938015272) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215841098488869093392) (lf 7969687075554907602964) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 48933972254741) (lf 3359031)) (node (node (lf 120407060603027) (lf 16107765832) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819308721) (lf 855766399552307222) (lf 12819308721) (lf 12819308721)) (lf 12913148743045081579550) (lf 3457381))) (node (node (node (lf 11074117765) (lf 12482723851) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 7969786148149640167432) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 7305739405685070168100) (lf 57729796874249) (lf 57729796874249)) (lf 132507192090799)) (node (node (lf 81605370723245044590002182) (lf 131954817695768) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 6125057699778824273932) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 7969876242132420296752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3326231)) (node (node (lf 954848892909928580) (lf 11543429164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1482805) (lf 7969759133148945661972) (lf 1482805) (lf 1482805)) (lf 48934106488855) (lf 3178821)) (node (node (lf 1279039888305635340) (lf 15301640278) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1613893) (lf 6493974574551758274586) (lf 1613893) (lf 1613893)) (lf 7181492323) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 14228185172) (lf 40133852209157) (lf 40133852209157)) (node (lf 88859811120685952419553286) (lf 7674755336560062316552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 972891882211819656) (lf 765703203097755686) (lf 972891882211819656) (lf 972891882211819656)) (lf 811059)) (node (node (lf 1187857) (lf 10469310492) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 7453250294686092181516) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 7674755362948341383224) (lf 14027448519) (lf 14027448519)) (lf 3211553)) (node (node (lf 18143619768341) (lf 16107601972) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437233557518980268054) (lf 936830093333495828) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14564360392) (lf 3457357)) (node (node (lf 990879889489035404) (lf 6493884492663606050824) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377182403) (lf 7305676349792728727578) (lf 125908377182403) (lf 125908377182403)) (lf 61029942616103) (lf 85770966892555))))) (node (node (node (node (node (lf 90117) (lf 9060401176) (lf 90117) (lf 90117)) (node (lf 6375612447) (lf 630578721601978376) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853765) (lf 7969876230037792391194) (lf 117111478853765) (lf 117111478853765)) (lf 13208337187768711561254)) (node (node (lf 79791760605864921497911300) (lf 1106006) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95668720124038) (lf 8191327221019652587528) (lf 95668720124038) (lf 95668720124038)) (node (lf 58829979623499) (lf 7010591501604692099110) (lf 58829979623499) (lf 58829979623499)) (lf 1958111)) (node (node (lf 2214731785) (lf 109961632350236) (lf 2214731785) (lf 2214731785)) (node (lf 1062944631225090188) (lf 7231952416195958210572) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714443) (lf 999900279326097464) (lf 16040714443) (lf 16040714443)) (lf 3227941)) (node (node (lf 31338296188951) (lf 14227767350) (lf 31338296188951) (lf 31338296188951)) (node (lf 31339638497305) (lf 6125012669280108625942) (lf 31339638497305) (lf 31339638497305)) (lf 1794139) (lf 3244369))) (node (node (node (lf 1597573) (lf 16106455047) (lf 1597573) (lf 1597573)) (node (lf 14966841503) (lf 6051225685288554807304) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 855771897110446112) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 130307900137643)) (node (node (lf 1663115) (lf 15704342539) (lf 1663115) (lf 1663115)) (node (lf 57727112224777) (lf 7674512144379207122956) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 7969885243834116915238) (lf 1679437) (lf 1679437)) (lf 3211529)) (node (node (lf 7674638256168252833928) (lf 442408) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 5903633724897170210836) (lf 16040468655) (lf 16040468655)) (node (lf 8855378520966094717072) (lf 936857581124190278) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3522861)) (node (node (lf 84628054252200188107194376) (lf 128655343566906) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638576148511) (lf 6789149499130388987926) (lf 34638576148511) (lf 34638576148511)) (lf 14832853205) (lf 3440987))) (node (node (node (lf 1409392645) (lf 12080701492) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 6789149491433807593480) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 8781397866791225835556) (lf 57730333745223) (lf 57730333745223)) (lf 15906480301)) (node (node (lf 7527046286980976582794) (lf 5771690008) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102816082665643) (lf 6051225687487578062860) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849485) (lf 828755796904312874) (lf 121509793849485) (lf 121509793849485)) (lf 3326223)) (node (node (lf 83418980732527781374738436) (lf 14630469672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849709) (lf 7453205263087864905748) (lf 132503030849709) (lf 132503030849709)) (lf 121510599237829) (lf 3359035)) (node (node (lf 6862900449933387776138) (lf 125358016593996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12752191648) (lf 7674737329858134196246) (lf 12752191648) (lf 12752191648)) (lf 6376071201) (lf 3457383))) (node (node (node (lf 1105927) (lf 981894679258415176) (lf 1105927) (lf 1105927)) (node (lf 1026915284114751620) (lf 7969822176946659196936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013063) (lf 882795693897973796) (lf 119311039013063) (lf 119311039013063)) (lf 1080995317913600174)) (node (node (lf 1695889) (lf 13690830872) (lf 1695889) (lf 1695889)) (node (lf 1351106279510458404) (lf 7969732107153134878732) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 7969849224932702535736) (lf 5436465227) (lf 5436465227)) (lf 3195163)) (node (node (lf 47832447000599) (lf 16107536428) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387139475112755220) (lf 7453340371076686266388) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1777753) (lf 3162439)) (node (node (lf 121506840682651) (lf 14630568026) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042054213) (lf 6125057707475405668378) (lf 55531042054213) (lf 55531042054213)) (lf 1603338648727339044) (lf 3391859)))) (node (node (node (node (lf 155655) (lf 900805696709787676) (lf 155655) (lf 155655)) (node (lf 4228112407) (lf 6493920521460625080328) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167502018) (lf 7453223284083444187168) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 57731273269289)) (node (node (lf 900799099506311300) (lf 14630838362) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727112241189) (lf 5534689831825006821388) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 7674674288259443916838) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15973728446)) (node (node (lf 5436088337) (lf 119857237147676) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 7453340366678639755276) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 7969903271426765963326) (lf 1712209) (lf 1712209)) (lf 3260711)) (node (node (lf 48932092846103) (lf 15301640246) (lf 48932092846103) (lf 48932092846103)) (node (lf 34638576050203) (lf 6789122477532624715798) (lf 34638576050203) (lf 34638576050203)) (lf 1558297154224275482) (lf 3424597))) (node (node (node (lf 1204363) (lf 810742494416699403) (lf 1204363) (lf 1204363)) (node (lf 10805829789) (lf 6789122469836043321352) (lf 10805829789) (lf 10805829789)) (node (lf 927851487757353094) (lf 7674737335355692335136) (lf 927851487757353094) (lf 927851487757353094)) (lf 1071986469458493610)) (node (node (lf 42334217674757) (lf 1966219) (lf 42334217674757) (lf 42334217674757)) (node (lf 57728185999369) (lf 8781316788803793485836) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 8781559997477323096102) (lf 44535388872717) (lf 44535388872717)) (lf 3326217)) (node (node (lf 1812127763) (lf 109956934729768) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 7453160227091591118868) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 972888577166475338) (lf 5839167571) (lf 5839167571)) (lf 3309873)) (node (node (lf 85231410240267290920763402) (lf 8634031099575349706824) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 6494019608349008805910) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 14832803997) (lf 3318163))) (node (node (node (lf 4630683653) (lf 1105974) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 8781397851398063046664) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874309) (lf 7969759141945038684196) (lf 57729796874309) (lf 57729796874309)) (lf 61030076833839)) (node (node (lf 385041) (lf 128649974317080) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 7305604284502109274124) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724033677) (lf 7674755355251759988778) (lf 114912724033677) (lf 114912724033677)) (lf 3277077)) (node (node (lf 117108525670547) (lf 1966120) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833297) (lf 6494001592850987663380) (lf 132503030833297) (lf 132503030833297)) (lf 120960776315076) (lf 3522875)) (node (node (lf 8043618172539877081226) (lf 14227783764) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 8191264178321450680342) (lf 4765294659) (lf 4765294659)) (lf 729169) (lf 3391851))) (node (node (node (lf 581639) (lf 13422911560) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 7453367386077380771848) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912455598217) (lf 7969930278730879074340) (lf 114912455598217) (lf 114912455598217)) (lf 132507057660081)) (node (node (lf 1302663) (lf 14630469656) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 6494001588452941152268) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 7674728341350577111096) (lf 5302214727) (lf 5302214727)) (lf 3326235)) (node (node (lf 84023517438318590189256710) (lf 112162266251316) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148048020) (lf 7969876226739257507860) (lf 12148048020) (lf 12148048020)) (lf 5973401673) (lf 3293511)) (node (node (lf 121506840682645) (lf 128658162139236) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681079912863791333380) (lf 6272640667264605274138) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15839568068) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 10469212171) (lf 286739) (lf 286739)) (node (lf 10805829783) (lf 5682272789415183171592) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172895966150788) (lf 7453232291282698944544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1925227)) (node (node (lf 109960827576452) (lf 15301640199) (lf 109960827576452) (lf 109960827576452)) (node (lf 31338833174537) (lf 6124985642184786214924) (lf 31338833174537) (lf 31338833174537)) (node (lf 129206509461699) (lf 8781478932684030279718) (lf 129206509461699) (lf 129206509461699)) (lf 3227907)) (node (node (lf 11879456909) (lf 16107405340) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 7674737324360576057356) (lf 4228243499) (lf 4228243499)) (node (lf 132505178595533) (lf 7969885260326791331908) (lf 132505178595533) (lf 132505178595533)) (lf 3522857)) (node (node (lf 31337759285257) (lf 109963645616186) (lf 31337759285257) (lf 31337759285257)) (node (lf 1414162721943142426) (lf 6125057705276382412822) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 122610379350171) (lf 3359063))) (node (node (node (lf 1597587) (lf 131952938418187) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 6493992579054663139336) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 6272640672762163413028) (lf 1646665) (lf 1646665)) (lf 15906726117)) (node (node (lf 81000834017446539126980612) (lf 954848888546885656) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 6272568601973985820684) (lf 1400875) (lf 1400875)) (node (lf 1495239061920055308) (lf 972868785957175334) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3260685)) (node (node (lf 10403111059) (lf 131954817695784) (lf 10403111059) (lf 10403111059)) (node (lf 26941189365801) (lf 6125012668180596998164) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107586627) (lf 1071971067906293840) (lf 6107586627) (lf 6107586627)) (lf 3473717)) (node (node (lf 102815008792731) (lf 125357748158536) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564847) (lf 7969822184643240591382) (lf 1564847) (lf 1564847)) (lf 6376087639) (lf 3375461))) (node (node (node (lf 11074084997) (lf 1053944576715079738) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 765686710423339016) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259970569) (lf 7969786163542802956324) (lf 57729259970569) (lf 57729259970569)) (lf 1648378493358686254)) (node (node (lf 385031) (lf 442392) (lf 385031) (lf 385031)) (node (lf 8633913991695816810634) (lf 6789122472035066576908) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130305886822541) (lf 972870984980430890) (lf 130305886822541) (lf 130305886822541)) (lf 3227927)) (node (node (lf 117110136348821) (lf 109962706092076) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 7969741118750436147220) (lf 3959857203) (lf 3959857203)) (lf 990910679573102740) (lf 3309887)) (node (node (lf 15944730714125) (lf 128657088397396) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 8781623039076013375510) (lf 13624713411) (lf 13624713411)) (lf 1585318751787155488) (lf 3539307))) (node (node (node (lf 1630343) (lf 13691314252) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 7674737322161552801800) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7969930299079227113608) (lf 1071946878650482724) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507124760752)) (node (node (lf 1695903) (lf 1966104) (lf 1695903) (lf 1695903)) (node (lf 130303739125901) (lf 747674510937079820) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 8191246182614638837816) (lf 7449731143) (lf 7449731143)) (lf 3490077)) (node (node (lf 86871553228934) (lf 125356405981236) (lf 86871553228934) (lf 86871553228934)) (node (lf 31339772698647) (lf 7969903248337021779988) (lf 31339772698647) (lf 31339772698647)) (lf 5973286937) (lf 3244363)) (node (node (lf 990879889489084564) (lf 16108044394) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907571876035) (lf 6789167515727921758234) (lf 125907571876035) (lf 125907571876035)) (lf 129757741613220) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 3624206347) (lf 1106053) (lf 1106053)) (node (lf 12819095707) (lf 7305586267904576503816) (lf 12819095707) (lf 12819095707)) (node (lf 56630687948871) (lf 7305703374689027883040) (lf 56630687948871) (lf 56630687948871)) (lf 1630363545428901930)) (node (node (lf 614411) (lf 835595) (lf 614411) (lf 614411)) (node (lf 26940786647049) (lf 7010429357724455305228) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 7305793449980110340134) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3350935)) (node (node (lf 14026940553) (lf 94564845453352) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 8191291194421656813580) (lf 7449600047) (lf 7449600047)) (node (lf 132505178579089) (lf 972885278631592004) (lf 132505178579089) (lf 132505178579089)) (lf 3309867)) (node (node (lf 48930482233353) (lf 12482953274) (lf 48930482233353) (lf 48930482233353)) (node (lf 104466155389082) (lf 7231862349700968775702) (lf 104466155389082) (lf 104466155389082)) (lf 122060556427418) (lf 3178841))) (node (node (node (lf 872488965) (lf 1026919677798285323) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 7969732104954111623176) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 7305658340891777351716) (lf 40136939708425) (lf 40136939708425)) (lf 16175177933)) (node (node (lf 112711552966797) (lf 3624206360) (lf 112711552966797) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 7453160222693544607756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 7305703380186586021930) (lf 114912724082829) (lf 114912724082829)) (lf 3211535)) (node (node (lf 46731190542357) (lf 13690830888) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369121227842879504) (lf 6051252713483388846100) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1531272257522516036) (lf 3408183)) (node (node (lf 120409073885339) (lf 116561923440716) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819308705) (lf 7305793441184017317910) (lf 12819308705) (lf 12819308705)) (lf 14967070927) (lf 3506533))) (node (node (node (lf 13221601413) (lf 12483387450) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 792708308187611144) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 8191183121224739258404) (lf 57730333745161) (lf 57730333745161)) (lf 16175194319)) (node (node (lf 1187979) (lf 13422362648) (lf 1187979) (lf 1187979)) (node (lf 26941055131685) (lf 6272631652368769122316) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 7674737344151785357360) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3408153)) (node (node (lf 954862087519248530) (lf 119858310889516) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1387139475112869924) (lf 7453277320681902964756) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 47834326425623) (lf 3195205)) (node (node (lf 1279038238836817932) (lf 835670) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734143692867) (lf 6789122479731647971354) (lf 46734143692867) (lf 46734143692867)) (lf 6913024035) (lf 3309935))) (node (node (node (lf 22541666230281) (lf 14227767307) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 7969903241739952013320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211803272) (lf 6789194543922755797030) (lf 972891882211803272) (lf 972891882211803272)) (lf 679987)) (node (node (lf 1140957193) (lf 94568469331996) (lf 1140957193) (lf 1140957193)) (node (lf 130303739076749) (lf 7969759128750899150860) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 909828286778523704) (lf 14966989007) (lf 14966989007)) (lf 3244321)) (node (node (lf 13745439023113) (lf 981886979388424246) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 972858890352525332) (lf 1515577) (lf 1515577)) (lf 1777876) (lf 3490125)) (node (node (lf 1302559) (lf 7231754255613330292744) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 7453250302382673575962) (lf 117111747322053) (lf 117111747322053)) (lf 57731273252903) (lf 112159246352395))))) (node (node (node (node (node (lf 155653) (lf 1105944) (lf 155653) (lf 155653)) (node (lf 2080595991) (lf 5534689829625983565832) (lf 2080595991) (lf 2080595991)) (node (lf 125907571875973) (lf 7674737332057157451802) (lf 125907571875973) (lf 125907571875973)) (lf 13208364209366475784230)) (node (node (lf 79791760605869319544422404) (lf 704523) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786663461) (lf 972852293282758664) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 7231952430489609371686) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1958079)) (node (node (lf 3288473609) (lf 112160655638556) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693858444) (lf 7453313345080875483148) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 1071957873766760504) (lf 14966972615) (lf 14966972615)) (lf 3162407)) (node (node (lf 48930482233367) (lf 704566) (lf 48930482233367) (lf 48930482233367)) (node (lf 11511025036863824265240) (lf 6272586621870053474326) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 52232909840411) (lf 3293521))) (node (node (node (lf 1204359) (lf 16106455051) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 6125012661583527231496) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 7305793446681575456800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407411765419)) (node (node (lf 1155085) (lf 15704612970) (lf 1155085) (lf 1155085)) (node (lf 31339370061833) (lf 7969660049559096819724) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388921925) (lf 891803992664358950) (lf 44535388921925) (lf 44535388921925)) (lf 3227913)) (node (node (lf 1204243) (lf 12482723880) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 6124994653782087483412) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360118928) (lf 8781587036667273412678) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3178801)) (node (node (lf 1269787) (lf 16107651130) (lf 1269787) (lf 1269787)) (node (lf 11732412989545260630046) (lf 7305658333195195957270) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 14832853197) (lf 3473755))) (node (node (node (lf 2483134469) (lf 12080021515) (lf 2483134469) (lf 2483134469)) (node (lf 29140078370853) (lf 7453232278088559411208) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964745) (lf 7010528450110397169700) (lf 48933166964745) (lf 48933166964745)) (lf 8855504637150434525356)) (node (node (lf 7527046286980775231620) (lf 119852807553048) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129204361732267) (lf 6125012663782550487052) (lf 129204361732267) (lf 129204361732267)) (node (lf 130305886871693) (lf 7453340383171314171946) (lf 130305886871693) (lf 130305886871693)) (lf 3178773)) (node (node (lf 83418980840616371454885892) (lf 15301640232) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16174686383) (lf 7969714097152671875092) (lf 16174686383) (lf 16174686383)) (lf 121510599237781) (lf 3440955)) (node (node (lf 8043492070650799079562) (lf 13691043916) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12752126112) (lf 891795196571336726) (lf 12752126112) (lf 12752126112)) (lf 778321) (lf 3309929))) (node (node (node (lf 73735) (lf 109960223309896) (lf 73735) (lf 73735)) (node (lf 1026919682161262724) (lf 828737105206640648) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912455614601) (lf 7674737337554715590692) (lf 114912455614601) (lf 114912455614601)) (lf 132507192107217)) (node (node (lf 1302667) (lf 1026937269984591896) (lf 1302667) (lf 1302667)) (node (lf 1351104630041640972) (lf 738667311682322444) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 855785091249979448) (lf 5436465223) (lf 5436465223)) (lf 3244315)) (node (node (lf 47832446984211) (lf 12080037940) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716973625493) (lf 7969849205141493235732) (lf 101716973625493) (lf 101716973625493)) (lf 5973401685) (lf 3211591)) (node (node (lf 86322065875085) (lf 128657491050586) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 6272631660065350516762) (lf 55531042086981) (lf 55531042086981)) (lf 1603336999258325028) (lf 3424627)))) (node (node (node (node (lf 155659) (lf 954848891969896476) (lf 155659) (lf 155659)) (node (lf 6375596055) (lf 6789068426640514777096) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 7969732118148251156512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 57731139051561)) (node (node (lf 900799099506311300) (lf 14630469643) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339370061863) (lf 5682263784414951669772) (lf 31339370061863) (lf 31339370061863)) (node (lf 120410416455883) (lf 7969822193439333613606) (lf 120410416455883) (lf 120410416455883)) (lf 3162371)) (node (node (lf 5436219409) (lf 125354795368476) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 7969849200743446724620) (lf 4228259887) (lf 4228259887)) (node (lf 5436448841) (lf 7969930293024530235454) (lf 5436448841) (lf 5436448841)) (lf 3309863)) (node (node (lf 18143619751945) (lf 835638) (lf 18143619751945) (lf 18143619751945)) (node (lf 32439015923739) (lf 7305631311597431685142) (lf 32439015923739) (lf 32439015923739)) (lf 1558297154224209946) (lf 3473749))) (node (node (node (lf 1335435) (lf 900814492802809900) (lf 1335435) (lf 1335435)) (node (lf 10805813393) (lf 7969714090555602108424) (lf 10805813393) (lf 10805813393)) (node (lf 109964519030918) (lf 891800694129475616) (lf 109964519030918) (lf 109964519030918)) (lf 129758144315562)) (node (node (lf 42334217805837) (lf 85765531074584) (lf 42334217805837) (lf 42334217805837)) (node (lf 89464347826477860678582308) (lf 5682272791614206427148) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1495239061920104516) (lf 7969930279830390702118) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3178765)) (node (node (lf 5570224147) (lf 1026930672914726952) (lf 5570224147) (lf 5570224147)) (node (lf 16040452263) (lf 7969669061156398088212) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 1071967769371410506) (lf 6107603027) (lf 6107603027)) (lf 3375413)) (node (node (lf 85232590831888008332066826) (lf 116561655005256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325103) (lf 7453250300183650320406) (lf 12819325103) (lf 12819325103)) (lf 14832738461) (lf 3342687))) (node (node (node (lf 4630814725) (lf 1138742) (lf 4630814725) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 6789167505832317108232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120437257) (lf 8191120070829955956772) (lf 44535120437257) (lf 44535120437257)) (lf 1648378493627318350)) (node (node (lf 647185) (lf 327704) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 7453178237092054122508) (lf 129205167022243) (lf 129205167022243)) (node (lf 121510062301325) (lf 8191264189316566958122) (lf 121510062301325) (lf 121510062301325)) (lf 3326229)) (node (node (lf 117110136283283) (lf 98967589650476) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686353) (lf 6789149498030877360148) (lf 16174686353) (lf 16174686353)) (lf 120960776315028) (lf 3162431)) (node (node (lf 1286173) (lf 119860995244116) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 7969930271034297679894) (lf 5033730115) (lf 5033730115)) (lf 5973352481) (lf 3441003))) (node (node (node (lf 1122439) (lf 1026932871938015243) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 7674728314962298044424) (lf 56628003282983) (lf 56628003282983)) (node (lf 119310502109321) (lf 936838889426518052) (lf 119310502109321) (lf 119310502109321)) (lf 132507124990160)) (node (node (lf 1433735) (lf 15301640216) (lf 1433735) (lf 1433735)) (node (lf 130304007577771) (lf 6789149493632830849036) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 882806689014251576) (lf 6375989323) (lf 6375989323)) (lf 3375389)) (node (node (lf 84023517546408279848181766) (lf 116560312827956) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101167217803412) (lf 882786897804951572) (lf 101167217803412) (lf 101167217803412)) (lf 5973401625) (lf 3342663)) (node (node (lf 121506840682637) (lf 16107995236) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115941660810297348) (lf 6789149501329412243482) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15839568036) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 10470121500) (lf 548883) (lf 548883)) (node (lf 12819112095) (lf 5903633718300100444168) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172896167501956) (lf 747685506053357600) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 61030076604459)) (node (node (lf 106507) (lf 15301927012) (lf 106507) (lf 106507)) (node (lf 57728185999399) (lf 6272559594774731063308) (lf 57728185999399) (lf 57728185999399)) (node (lf 129207314800843) (lf 7453340380972290916390) (lf 129207314800843) (lf 129207314800843)) (lf 3252619)) (node (node (lf 14026940557) (lf 94561624227880) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 891789699013197836) (lf 7449468971) (lf 7449468971)) (node (lf 132505178595529) (lf 891820485338775620) (lf 132505178595529) (lf 132505178595529)) (lf 3162411)) (node (node (lf 48929945329673) (lf 112162668904506) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911211163) (lf 6272631657866327261206) (lf 105015911211163) (lf 105015911211163)) (lf 121510733373595) (lf 3408215))) (node (node (node (lf 1597603) (lf 11543830572) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 6789140484234552836104) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 6494001601647080685604) (lf 44535120453701) (lf 44535120453701)) (lf 15906726093)) (node (node (lf 81000834017453136196747268) (lf 85768752300056) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 32438613270563) (lf 6493929530858903093260) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912724082885) (lf 8781623047872106397734) (lf 114912724082885) (lf 114912724082885)) (lf 3293453)) (node (node (lf 84672462880915) (lf 13422362664) (lf 84672462880915) (lf 84672462880915)) (node (lf 26941055115281) (lf 6272586620770541846548) (lf 26941055115281) (lf 26941055115281)) (node (lf 6107586579) (lf 1071975465952804952) (lf 6107586579) (lf 6107586579)) (lf 3506485)) (node (node (lf 120407194837147) (lf 13422608456) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564831) (lf 828744801788035094) (lf 1564831) (lf 1564831)) (lf 6376087631) (lf 3391845))) (node (node (node (lf 13221568645) (lf 131953878056971) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436579) (lf 6789194527430081380360) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333810761) (lf 792723701350400036) (lf 57730333810761) (lf 57730333810761)) (lf 16175194347)) (node (node (lf 647199) (lf 131953878056984) (lf 647199) (lf 647199)) (node (lf 8633913990596238000266) (lf 7305631306099873546252) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132676) (lf 828759095439196208) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3277079)) (node (node (lf 117110136283269) (lf 112161729380396) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959873587) (lf 747678908983590932) (lf 3959873587) (lf 3959873587)) (lf 52232775721031) (lf 3350935)) (node (node (lf 18143888187405) (lf 16107864148) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 6125039693076896153626) (lf 13624729795) (lf 13624729795)) (lf 6913040483) (lf 3162479))) (node (node (node (lf 1122313) (lf 13691347020) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 7969885227341442498568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 936859236700815496) (lf 6789167522324991524902) (lf 936859236700815496) (lf 936859236700815496)) (lf 132506990543024)) (node (node (lf 1695919) (lf 900805692213231644) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 6789167508031340363788) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 891813888269008952) (lf 7449862223) (lf 7449862223)) (lf 3522845)) (node (node (lf 10134634630) (lf 12080431156) (lf 10134634630) (lf 10134634630)) (node (lf 34638307581975) (lf 8191264177221939052564) (lf 34638307581975) (lf 34638307581975)) (lf 12691760790363645214744) (lf 3342667)) (node (node (lf 990879889489084556) (lf 5460866824533992112136) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289283) (lf 7010528444612839030810) (lf 117111747289283) (lf 117111747289283)) (lf 57731273482311) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 109955994943499) (lf 1138821) (lf 1138821)) (node (lf 14966579355) (lf 7674521149379438624776) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 7305739403486046912544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1630361895557480490)) (node (node (lf 1155211) (lf 1138790) (lf 1155211) (lf 1155211)) (node (lf 57727649128485) (lf 7231790286609372577804) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634058124478226456714) (lf 7969876236634862157862) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3514795)) (node (node (lf 11879587985) (lf 131952938418216) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 8191327223218675843084) (lf 11879702699) (lf 11879702699)) (node (lf 132505178546321) (lf 909835983359918150) (lf 132505178546321) (lf 132505178546321)) (lf 3375405)) (node (node (lf 48932092911641) (lf 119859250413626) (lf 48932092911641) (lf 48932092911641)) (node (lf 12550750362) (lf 7305649325995941199894) (lf 12550750362) (lf 12550750362)) (lf 999920078253801626) (lf 3342681))) (node (node (node (lf 1409359877) (lf 1053941275965161483) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 738665112659066888) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 7453232293481722200100) (lf 48933703852103) (lf 48933703852103)) (lf 16175177901)) (node (node (lf 6346382602072256233604) (lf 102258474024984) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 7674521151578461880332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793849541) (lf 7453277332776530870314) (lf 121509793849541) (lf 121509793849541)) (lf 3244303)) (node (node (lf 46732801155093) (lf 1026937269984591912) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369121227842846736) (lf 6125039689778361270292) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 1531272257522515988) (lf 3506487)) (node (node (lf 102815008776339) (lf 13690912844) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819243169) (lf 7453367393773962166294) (lf 12819243169) (lf 12819243169)) (lf 14967070879) (lf 3539301))) (node (node (node (lf 11074183301) (lf 918844284475113544) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 7231952413996934955016) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614661) (lf 828752498369429540) (lf 114912455614661) (lf 114912455614661)) (lf 16175194287)) (node (node (lf 1187975) (lf 954875276826345496) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 6789140486433576091660) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 891809490222497840) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3490073)) (node (node (lf 954862087049461892) (lf 125355869110316) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1387139475112869908) (lf 7969786154746709934100) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 52232641372183) (lf 3227973)) (node (node (lf 1279039888305586188) (lf 15704342614) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55531042021443) (lf 7010483408616565243930) (lf 55531042021443) (lf 55531042021443)) (lf 1876069) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 14228217940) (lf 40134926082057) (lf 40134926082057)) (node (lf 95668720124038) (lf 909801898499457032) (lf 95668720124038) (lf 95668720124038)) (node (lf 1663051) (lf 7453277330577507614758) (lf 1663051) (lf 1663051)) (lf 203416228479026)) (node (node (lf 2214731789) (lf 98966515908636) (lf 2214731789) (lf 2214731789)) (node (lf 792728653582860428) (lf 7453277316283856453644) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 936849884542795832) (lf 16040730831) (lf 16040730831)) (lf 3277089)) (node (node (lf 31337759301653) (lf 12482723894) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772813353) (lf 8781623037976501747732) (lf 31339772813353) (lf 31339772813353)) (lf 14564360392) (lf 3539277)) (node (node (lf 2214846491) (lf 7453115184498247565320) (lf 2214846491) (lf 2214846491)) (node (lf 125907840344261) (lf 7674611231267590848538) (lf 125907840344261) (lf 125907840344261)) (lf 61029808365639) (lf 85763786211335))))) (node (node (node (node (node (lf 286725) (lf 196619) (lf 286725) (lf 286725)) (node (lf 4228112411) (lf 5903624711100845686792) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 6272631663363885400096) (lf 125908377247941) (lf 125908377247941)) (lf 57731273498697)) (node (node (lf 79791760605869320014209030) (lf 1138774) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833174565) (lf 8781623031379431981064) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291179273090748661770) (lf 7305739406784581795878) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1827007)) (node (node (lf 5435957257) (lf 116558702215196) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 7674674273965792755724) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 7674737351848366751806) (lf 16040714439) (lf 16040714439)) (lf 3211559)) (node (node (lf 31337759301641) (lf 14630469686) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515700) (lf 7010456384819777716246) (lf 1515700) (lf 1515700)) (lf 50033349713947) (lf 3342673))) (node (node (node (lf 1335431) (lf 1105960) (lf 1335431) (lf 1335431)) (node (lf 2214830105) (lf 6272586614173472079880) (lf 2214830105) (lf 2214830105)) (node (lf 113812943986883) (lf 7969876233336327274528) (lf 113812943986883) (lf 113812943986883)) (lf 130857723322570)) (node (node (lf 42333143965709) (lf 1966215) (lf 42333143965709) (lf 42333143965709)) (node (lf 57728186064937) (lf 8191020978444014092300) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535388921869) (lf 7969903258232626429990) (lf 44535388921869) (lf 44535388921869)) (lf 3260681)) (node (node (lf 1543675923) (lf 918844280247222312) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 6272568606372032331796) (lf 12819226795) (lf 12819226795)) (node (lf 1080978823360086160) (lf 972886378143219782) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3211569)) (node (node (lf 32437673631771) (lf 112163608428616) (lf 32437673631771) (lf 32437673631771)) (node (lf 1432179320012783646) (lf 7969741119849947774998) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 14832853149) (lf 3490139))) (node (node (node (lf 4630618117) (lf 12080734260) (lf 4630618117) (lf 4630618117)) (node (lf 55528357437477) (lf 7969741112153366380552) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259986953) (lf 7453250307880231714852) (lf 57729259986953) (lf 57729259986953)) (lf 1957999)) (node (node (lf 139275) (lf 125351036780568) (lf 139275) (lf 139275)) (node (lf 102815948431523) (lf 6272586616372495335436) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301381) (lf 7674737340853250474026) (lf 121510062301381) (lf 121510062301381)) (lf 3195157)) (node (node (lf 83418980840616371656237060) (lf 835624) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11879686289) (lf 720657311219318804) (lf 11879686289) (lf 11879686289)) (lf 119311307415701) (lf 3473723)) (node (node (lf 8043618172539944263818) (lf 128656551526476) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12349472928) (lf 7674755344256643710998) (lf 12349472928) (lf 12349472928)) (lf 6376005665) (lf 3342697))) (node (node (node (lf 188423) (lf 1053952273296474184) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 8781478916191355863048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502125705) (lf 891802893152731172) (lf 119310502125705) (lf 119310502125705)) (lf 132507192107185)) (node (node (lf 1433739) (lf 14227767320) (lf 1433739) (lf 1433739)) (node (lf 1351106279510409228) (lf 8781388846397831544844) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 7305793459875714990136) (lf 6376005711) (lf 6376005711)) (lf 3277083)) (node (node (lf 47832447049751) (lf 102266661453876) (lf 47832447049751) (lf 47832447049751)) (node (lf 12349513892) (lf 7453367392674450538516) (lf 12349513892) (lf 12349513892)) (lf 48934106603593) (lf 3227975)) (node (node (lf 121506572230805) (lf 16107913306) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042021381) (lf 7010501423015074758682) (lf 55531042021381) (lf 55531042021381)) (lf 1603338648727093284) (lf 3506547)))) (node (node (node (node (lf 286731) (lf 131951864545291) (lf 286731) (lf 286731)) (node (lf 6375858207) (lf 7969660047360073564168) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 6789149504627947126816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13282128667113555558440)) (node (node (lf 109960357789828) (lf 14630871130) (lf 109960357789828) (lf 109960357789828)) (node (lf 26940786663433) (lf 5903624713299868942348) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410282221763) (lf 8191183122324250886182) (lf 120410282221763) (lf 120410282221763)) (lf 3187075)) (node (node (lf 9731940489) (lf 10469818396) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 7305793435686459179020) (lf 7449485359) (lf 7449485359)) (node (lf 12396576851988690042896) (lf 972881980096708670) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326247)) (node (node (lf 31338296188949) (lf 15704342582) (lf 31338296188949) (lf 31338296188949)) (node (lf 1414164371814629418) (lf 7969714098252183502870) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1558295504352788506) (lf 3490133))) (node (node (node (lf 1597579) (lf 918828887084204043) (lf 1597579) (lf 1597579)) (node (lf 88521290514576) (lf 720650714149552136) (lf 88521290514576) (lf 88521290514576)) (node (lf 113263121064070) (lf 7969903254934091546656) (lf 113263121064070) (lf 113263121064070)) (lf 130857655943338)) (node (node (lf 80999653353768227677749252) (lf 900805692213133336) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 89464347826474012186542088) (lf 6051207673089068548108) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1495239061920104460) (lf 936839988938145830) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3195149)) (node (node (lf 10134659219) (lf 109958008471592) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 675621314945531924) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 8191327260602071187536) (lf 6107619411) (lf 6107619411)) (lf 3391797)) (node (node (lf 85232590957989897410068490) (lf 13422477384) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325087) (lf 7969759134248457289750) (lf 12819325087) (lf 12819325087)) (lf 995415378645057692) (lf 3408225))) (node (node (node (lf 9463472261) (lf 900822189384204346) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 7453250292487068925960) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 6789194542823244169252) (lf 57730333745221) (lf 57730333745221)) (lf 13503516619794991923246)) (node (node (lf 253963) (lf 11543085080) (lf 253963) (lf 253963)) (node (lf 6862972516324592599178) (lf 7969687071156861091852) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323533) (lf 909820590197129258) (lf 130306155323533) (lf 130306155323533)) (lf 3162391)) (node (node (lf 99516339626117) (lf 11543167020) (lf 99516339626117) (lf 99516339626117)) (node (lf 1080961229026328720) (lf 7305658332095684329492) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 118761551593620) (lf 3244351)) (node (node (lf 18143888236565) (lf 125358553464916) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 936831192845123606) (lf 5033746499) (lf 5033746499)) (lf 729121) (lf 3457387))) (node (node (node (lf 1237127) (lf 1053954470104891403) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 7969876220142187741192) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311039013001) (lf 8191327236412815376420) (lf 119311039013001) (lf 119311039013001)) (lf 132507124990128)) (node (node (lf 1695879) (lf 835608) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 7305658327697637818380) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 7674737348549831868472) (lf 7449731147) (lf 7449731147)) (lf 3440925)) (node (node (lf 84023517546408279781031942) (lf 12080300084) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638441930791) (lf 891794097059708948) (lf 34638441930791) (lf 34638441930791)) (lf 5973385289) (lf 3162443)) (node (node (lf 121506572181645) (lf 15704342630) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115943860034904068) (lf 7453232287984164061210) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 15369535652) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 94560953106443) (lf 548899) (lf 548899)) (node (lf 14966595743) (lf 6789077433839769534472) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 7305676353091263610912) (lf 1630279) (lf 1630279)) (lf 1630363545429098570)) (node (node (lf 221195) (lf 15301959780) (lf 221195) (lf 221195)) (node (lf 57727112241161) (lf 6493920523659648335884) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314768067) (lf 7969849215037097885734) (lf 129207314768067) (lf 129207314768067)) (lf 3260675)) (node (node (lf 10805715081) (lf 94563771711528) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 909804097522712588) (lf 4228243495) (lf 4228243495)) (node (lf 132505178579145) (lf 7969930296323065118788) (lf 132505178579145) (lf 132505178579145)) (lf 3195179)) (node (node (lf 48932092846101) (lf 1080980471284400186) (lf 48932092846101) (lf 48932092846101)) (node (lf 12752216234) (lf 6493992586751244533782) (lf 12752216234) (lf 12752216234)) (lf 122610245001371) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 11543863340) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 7231862342004387381256) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 6789149506826970382372) (lf 48933166964805) (lf 48933166964805)) (lf 15906726061)) (node (node (lf 86321394720901) (lf 10469212184) (lf 86321394720901) (lf 86321394720901)) (node (lf 58826892337187) (lf 7231799293808627335180) (lf 58826892337187) (lf 58826892337187)) (node (lf 121510062301387) (lf 1071947978162110502) (lf 121510062301387) (lf 121510062301387)) (lf 3326221)) (node (node (lf 1220629) (lf 954875276826345512) (lf 1220629) (lf 1220629)) (node (lf 11215841098488869093392) (lf 6789095454835348815892) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1744981) (lf 3522869)) (node (node (lf 102814874558611) (lf 128656283091016) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325087) (lf 7969849206241004863510) (lf 12819325087) (lf 12819325087)) (lf 6376087583) (lf 3424613))) (node (node (node (lf 10000375941) (lf 12483354682) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 7453277314084833198088) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852041) (lf 7231952429390097743908) (lf 48933703852041) (lf 48933703852041)) (lf 132507192090831)) (node (node (lf 647215) (lf 12482723864) (lf 647215) (lf 647215)) (node (lf 8633913991695749628042) (lf 7969714092754625363980) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8117504253868195217548) (lf 7305766433879904206896) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3293463)) (node (node (lf 810733704834072708) (lf 116559775957036) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691405347) (lf 7453250299084138692628) (lf 3691405347) (lf 3691405347)) (lf 52232775720983) (lf 3547567)) (node (node (lf 1279039888305635348) (lf 14630469718) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 111063963566275) (lf 6272613645666841002010) (lf 111063963566275) (lf 111063963566275)) (lf 7181475939) (lf 3244399))) (node (node (node (lf 22541666164741) (lf 131955623100427) (lf 22541666164741) (lf 22541666164741)) (node (lf 88859811120682653817520134) (lf 891787499989942280) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 972888033719779464) (lf 7453250308979743342630) (lf 972888033719779464) (lf 972888033719779464)) (lf 811091)) (node (node (lf 7600842271574581133446) (lf 131951864643612) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577765) (lf 7231889365801174908940) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448523) (lf 8781541992974418231352) (lf 14027448523) (lf 14027448523)) (lf 3178785)) (node (node (lf 10604437638) (lf 128654940913716) (lf 10604437638) (lf 10604437638)) (node (lf 11437260579666835947558) (lf 7969930269934786052116) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14564360392) (lf 3375437)) (node (node (lf 990878240020267148) (lf 6124949611188743929864) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311491) (lf 7231889373497756303386) (lf 125907840311491) (lf 125907840311491)) (lf 61029942616135) (lf 85771235328007)))) (node (node (node (node (lf 1204357) (lf 125351036780555) (lf 1204357) (lf 1204357)) (node (lf 12819095703) (lf 7969669054559328321544) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 7969822190140798730272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407546245323)) (node (node (lf 1269899) (lf 131957099675659) (lf 1269899) (lf 1269899)) (node (lf 31338833158153) (lf 7305577262904345001996) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634058123378647646346) (lf 7453376409769309945894) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3547567)) (node (node (lf 14027071633) (lf 11543085096) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 972854492306014220) (lf 11879702695) (lf 11879702695)) (node (lf 1080978823360118984) (lf 8781560015069509140550) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3440941)) (node (node (lf 48932092846089) (lf 125356808634426) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564735) (lf 7969732112650693017622) (lf 1564735) (lf 1564735)) (lf 120960977551514) (lf 3359067))) (node (node (node (lf 2483101701) (lf 131953475354635) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 6272640657369000624136) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 7969741127546529169444) (lf 57729796874311) (lf 57729796874311)) (lf 15906676941)) (node (node (lf 7526974222789667537028) (lf 109955994943512) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884532267570048622602) (lf 7969669056758351577100) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871749) (lf 7969786166841337839658) (lf 130305886871749) (lf 130305886871749)) (lf 3260687)) (node (node (lf 46732801187861) (lf 14227767336) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369121227708629008) (lf 6789122476433113088020) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 1531270608053633044) (lf 3522871)) (node (node (lf 120409073901723) (lf 119860458373196) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416589985) (lf 7674728322658879438870) (lf 12416589985) (lf 12416589985)) (lf 122610177917086) (lf 3359079))) (node (node (node (lf 13221666949) (lf 954873077803057159) (lf 13221666949) (lf 13221666949)) (node (lf 810742502000967812) (lf 7453313342881852227592) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 119310502125765) (lf 8781478931584518651940) (lf 119310502125765) (lf 119310502125765)) (lf 16040943823)) (node (node (lf 1302673) (lf 112155958018072) (lf 1302673) (lf 1302673)) (node (lf 24741897609229) (lf 7305649320498383061004) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 7969903263730184568880) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3522841)) (node (node (lf 954862087519248516) (lf 11543560236) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11363446580124630417428) (lf 792714905257377812) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12617996333166656897094) (lf 3260741)) (node (node (lf 88521223397525) (lf 1966166) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412161093) (lf 7305631313796454940698) (lf 46734412161093) (lf 46734412161093)) (lf 57731139018789) (lf 3482023))) (node (node (node (lf 79790579942186610048679940) (lf 16106831883) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11208507526) (lf 7969930263337716285448) (lf 11208507526) (lf 11208507526)) (node (lf 50033081294923) (lf 7969786164642314584102) (lf 50033081294923) (lf 50033081294923)) (lf 1941725)) (node (node (lf 3288473613) (lf 10469425180) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907620) (lf 7969786150348663422988) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893198023) (lf 8191327247407931654200) (lf 13893198023) (lf 13893198023)) (lf 3359011)) (node (node (lf 48929945346069) (lf 13422362678) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772813337) (lf 5903651740395191353366) (lf 31339772813337) (lf 31339772813337)) (lf 1777864) (lf 3178833)) (node (node (lf 2214846487) (lf 7674476113383164837896) (lf 2214846487) (lf 2214846487)) (node (lf 112713432342661) (lf 7969822186842263846938) (lf 112713432342661) (lf 112713432342661)) (lf 61029808136231) (lf 9060139032))))))
set_option maxRecDepth 524288 in
private def p32043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34f2747c06d00a602326e7c04f00da373a746c0531aa93a2e0298d789d13048427c80f69d0f0484742c4fb01ed022601380210111024e02a80928d971f643654e838882143a740c7630d4139a60328e688d771f8c3e040d981b21dc435d4e7f879e39626f5cdeb01b139f61888dba9cf7048473b4e798eca1dc63f887709cef028418e80f6893b028c24e46b980ca036435c87ef0d42020c0038e4e86970d2c07b4ded823a08ba3b3c0d91bda05aa35ec0d90d721af43f787eb0d421d9c04080090839128605184a09ceb01c418f80f69cdf081c04b8e6e9ce70b6419b4e7186ea1c32737c12b06ea384a736c03b016539ae70c87188d2b041427586949cd30a3c19e8d6f1b75399e2718065079e110420f46a58d4a1fac732c7290679398e08284f10bf61a5272fce5f01b139863bf850e9cbf1af470c80828d871b0c06c4e5d8a8e160272dc065030205aa72cc6150915395e70c87828d2b0aa422380650d2938ce0c08e329cab1ae406c4e538e4a0cf2728c38b074d393e6df82748d7f1afc06c47f39ade0cf23f1c7f30fc619f2726c065051200fc03f4e4b8302040c147830b0e1937e6032804108a602026e5c1fb07511c360328df90f561c341398013000e372a6fcc0650d521b5c6fc4deb9bd609e235fc6bf0ea31f643a84dd1803203646e886908e371eac38d4e4980de08840b9475d8fd61d72723c23d06011db63aa876c9bcb379406c4e4580b20bbc721c23d04bd390635d80d89ba70e2c06c8dd3035538fe191866c9c7b00f40328103039e020436381409c37386c1144e3b80ca03ec05780811c7338643584e37825605a271ac52f0b66162a6d7c0711b5d0aee04c82ba9c67019408181ff045205a436986fa9c6301b40288daa9c5301b47144e2f8f0e1d5435b46b58e361eac35a4e0b813a044c17a8e0a84fb0c7c13e4df581be03ac6fa4daf863e36ba3d0c7f30f411b0636080d89c5b0d4c1ae4e2b86a60e42714c1191be9389e1a9835a9c4b0f1c6f1c1111bc51b1e36387f10d45388e27e80f68e0b043c3824db381be03946d94e2186ca097a708c3531c211c5e06c8dd10e2d1c563f787149c3f08dc2ff827a9c3b1fac3844e1b8df638663f586a49c2f073c1144e0f80d20a3c7074e15830208a2709c06701b237b40b74e1186b636841c847438fea1d0a6fbc7171bee0ce2707c03d00fd1abe3f886ae9c1b178c6e1c67d1b861eca705c059017938263f887169bd737ac3844dfd80d237f2703c1fd03a203640588de58d721fbc3564705813a013c05e469b809e01440fb46998eda036434d86c28d1f1c14386868f0d321a843b58de49c0b1af406c469581b21ae435e868f0d2a1a843b38de59bca020a701c0d9083e1af4700c7eb0ecd37fe38687ab0ed537f611b82749bf70f3c2ae84249bf301fc00281689bef1fc43934df580a202226f9c051011537c60518def89ee03da6f4cde901b11b4e3f586d29bdb1b4c6f5c7eb0d7937a635f8d6702d1379e06c86c106761cae34c872a9bcb002420f4de3813a07a46d946cf8fde1b3a6f0c067007e040c0c08ddf80fe36d606c8db50d4137761958ddb80e209f2373c7d90dcd376622e840e9b8f371c3824dd7840a05a26eac7ef0e091b8e3f886e28ec71fbc3b14dd38dc637463f886ba838f027c0e34dcf821e02226e6c12f02e11b5636a87d90e15372e0b4807f1b931b3c6e3c7ef0d4137163f886c69b871fd43f04269814209a26b0c0a31ac1370634c870c8f971fcc3e54dbf8e1a036434c86c084d30c9c169426184c200841344dbd88da023a0e5c09f039536ee11b8272839704cc0e54db9866e36de06c87251b6b1fbc35c4db380ae02f26d8c071065636be11d827c811f01b40474dad804600d412f4d4780aa351a6d5c117011136a604f81ca9b4f0fec39fc5a90a951a7e34f873e9b4336843a14da58352075a397c7f30e5d157e20c855e9b47016413147398fea1ce26d0c7f50e59367e296853c9b3b169434047e58fca19f23cfc51b0ce11bbe377878b8fda1e2a376c79f0fea1bb236ec11f078d1a7634e86dc9b37162c1c88d998f4e1ec43a44d978f1236563fa879e9b27162c6c8c67d0f461fb43f247938fea1e4a6c7c6ef0e631fb43984d8d878a362e1a6834501ed36262b681630ac1361e19382ce8a530c94168451f8a3e038c2944d858bd619fc2a54d838a5614ea6c0c01f006610326bfc399073a028411e832705a135f62828d589af70ec41cc4d7980da04640444d77845e08541e04d4b87aa352a6bac0a309fe0f542504d739ae629fc21f8a749ae729dc540844314e535c619c8d6f8e0a1fbc3924d6d861a0cec1d387250e9b1fbc3a64d6b81c603cc1174a7788aa10f453b408b80da045c04540018012001400084e5087a156420e816b1ad31da46b3c7d90da9359607480ef006d358e03984ff0851358628084a09abf01b408f846f0115357628480f69ab713ec6acc2170b7d355e08b8213045d355608b8d5380da02226a8c1171a9f01b4236808a9a9b01b408c808c9a97028c27f84989a93085c1174d4581460f4c6a2442b89f201cc22e83d10855350e0368d429a8f01b408d846b0115351625a84f70931350e27c84650851350612e8255006d34fe2d686809a7b0ca4169461b8906186a3dac7f30f6934ee241858e850708fc19282829a7316cc69bc52f0b11) (ReplayFast.packedGroup 6 0x3d9e02780be9ecb0c8c33484fd0cc53d8e09981709ec3190c26e4f5f8bee193a7aec37102d13d6e10c81729eb308047594f5784160dd40b44f55826208440ef81c29ea70da41304f5187a23bf27a7c101008e12ac0594f4d8c6618b26fbc2db046a37da7a5c46f01213d262ab816e9e8f19a42934f45877e04746f181e900ae0be417a80bf1dba3c4a595cb2b02f606545e44b2b965606245b94f438b561a027a0c43108e93cfe1ba8eb88e2f026418987170d86005c3b6841c9ba702641898dd28e2f0264189838b0e2d371e6e382749c6f0dd471b86d504e53cf626681ed017d1d0617c87409e771f543d185889d8b013c70582f51d8937fe1198e4d1b8e09ca13bcdff04ed3ce6233808c9e6f3aa41714f358a0a10c2799c02b02e53cc61e88ef49e5f00c40ab4f2d807611342558f2b81023ca671c80b09e4f18d43164f25803e354a791c6550c553a560378e949e4319ac3404f1f862a381278ec38b040e06aa78dc3af01ed3c6619082231d0d3c5e31d8d3e9e2b088c6ae4f1386ce057a788c3cb08393c3e32b80f69e1b18ec3404eb5843e01bc75a4f0b82e600cc2144f0986e6375a783c30b0bf2193a6aec32f1ab93c16282842e9bff37fc2114f038d921ac2780c1d104513bfe23585209dfb14142144385870a39f277dc6e103591ad616f86b48acf386436486d30ace020277cc353071d3bde25580b09deb13e4214401982d6359c00c4ef389f214820f7c11503de133405f4ef18d4a020a777c035081d3bb670881409ae30c2c2fc8d7104e93bae13a87c78e1e1f1c3084ee98aba05ba773c7b11cc13b9629c81429dc71eac3284ee18d96006276fc3d108613b762d486809db738640414ed98a0e3b5e1e884289dab041422b8e689da717ec768c3cb083d3b3e27c84308e83133c06043858e161d041c24ecd865e3b2e28380f69d93145c33a4df7861237dc15e4ec788ca3a3a762c0c10b5a07ca761c63f0bd51e663cc86fe9c37386c0404ec183fa3afe35986fd04513af634f867c9d77045426580c09d3318dc18046b5808a08d405786b50579159e0a1856702d53a26354872b066d3a0e08f822e9cff07b43404e6f80b20bec26980c09cdb0bec3404e6989d2143a731c7390e59396e0288d529cb3047c2904e558302375a727c2791c9737fc20f4e3d80d2393a6f5c0691bd5381e07e8e069c770434741469581361a52710c30b1cc5387e1858e688d1f01ac3474de183fe37826fdc30d067935de04d8e5894ef026c73f47f5862e39ba3f8c06b1c3d1fbe2768dfa8fdb04a471e47eb812a38ea3f4c5ad1aed1f9e0ff8e988fcb01cc74447e183fe396a3efc1ff1c951f7604a8e6c8fb7017471047d988ae29da041c065010501fe032807e810b0194042408180ca0202043c065010d06ae04b81aa84e701a413940b3812a02ca05ac09501690af604c82bc835b025c0d641af812e06ba210c06b0841107e035841e815f025405744878136121a20ec06b083910960358424884701ac211427780d209da13dc06904f509d6034827484f301a413c416f80ce05ba0b5c06702d505b6033816c82d3019c0b4448581361212244c09b091102c604a80b085830264160448b8136122a15fc099057d1f563f687e48f2f1fb43cb47b78fda1eda349c7eb0d251c0e3f587028d931fac36447b18fde3952346c7ef0d191dbe3f787d48eaf1fbc3b7474b8eae1d2a39bc7570e6d1c8e3ab87228e271d5c38946f58eae1bd236fc7570dbd1e9e3d887a68f331ec43cc478f8f621e3a3bdc7b10ef51bce3d886f28f9f1f7c3e747c38fbe1f0a3bcc7df0ef11ee63ef87b88d2f1fd434b42398fea08e23e4c7f50f911efe3fa87be8eab1d543ee47c78eaa1f1a3d6c7550f591e763aa879c8f0f1d543c347618eaa1d823d5c7ab0fb51f163d587c48e831f643a046fd8fb21bf2348c7f10d211d6e3f8875a8e031fc4380467d8fd219f237fc7e70cf91a5e3f0867c84731bfc11c40198d2e0062349c69300311a4634880188d1b1a3400c4eb3820601947594eb98716081c18983a49d6f0c9c32a83b105ad39f60348e7c9baf04ac0338dd69d5f07f4757427d80e209f2294c0a10a51361e0508d868933028c24c40c5813a0312060c09d0181126e051849a893f028c24f427f80e209fa140c07105010b5e05082d6859f028416742d181420b42169c0a105a50b5605082d482ef01bc0bb409180da024205fc09d017d02f604e80bc81870274061417580de05d20b9c06f02e50236036808c838b027c0e241c3813e070a0e4c09f039110b6039842c885f01cc217442980e610a26b1c3d51ac535360298d4c9aa301546a8428380e20a0a75ac32f1c45383e0fe8e0e9b5701bc6d54eb39c3601fa758c2131b9b01bc6e64eaf812e04a40e781aa9c1f04140c681cf1c36383a756c6350d013aae1728ea98e661c863ef87209d4f04147074ea58c6219d2751c1cd045d05c603781709b57013c6d54e37840e01a41ba8e368d7f1afc1d5443180e610c23a7c6d30e9d3a8632a868a8ea71eac3a94dbb862e01a46dd470d86e61c326ddc207071636ec1d587098e121fac3a747758eaa1dd274fc51709a93a7635686e18fde1b8274dc09501fe0b8402280ae9d33049c0bc81689d2f027c10e8e8682e3084c0b84e95842603da749c03508253a4611d82628e2f1c5c1604d3d8142)) (q (ReplayFast.packedGroup 6 0x1f6c42688370146028480c88ab10522efc7a68639114a19b433a82b90662315c5f382e305420a2c63a4c578c8e1c743e486191873176444e4bbf905221d443e8837005e007401688970826098c1f28b9b848e315c5cd837318712af6051809f0b4e167255bcbbf157a129455b4bbf894e12a45df4dd1879e374280cc0e7005a376a80bc34f078d404e323868a9e4718c47914e1187ca331637f8c458f1e14ea5fac78f0dfd2fae31c868097cf330c63c828d050e0b8a59bcb3f166e074454c462b8c6218aa5f1c5e317bb1ee43994bd9813a02841a4901686bb0d4409c835c97ab0d441ae4b9f826e07da5c3c6530f561b025c1c2471703175c2f14b7f988a2e541ba8c328b13120c2c44b3d8ae2367a514c0a3013e28962d1859e908f14ac2b4853c8fb73ccc07380e501b60074016885b108e1f6c40a81a9111e28a42d1887d144a20246a9822f1bb620a409d8227167a281c14b8b469453216c79988470fb620540d4888f0146027c2cf4a25805600740ac47db909a039c0168a251bb628a43ed9013106d1f6e2d3888f0b5a21d4051809d003a0284016809f05b21f6c13181f11e9a0eec45282b909062e046624a25909a039c0168a25106e376c5bf867f0b5616b42d3887d10ea223c5c18b87026e0dac1c34b878a5a14f42b8880897070d5405180a10f121d0c4558f23114a0ae4241838f17032eb41ba8c7696ff21345128837013a027c0fb838702a6202443e8571013a0284443857b02c62afc5cf82df175d2cd645586390c7618c444b8875114a2c862eb82b9158b120c30e4ac38a5a15c409e853d155b0d74509c7370f21211e4238815109a039c0168ddb142620dc51290131453027404f81f706ca0e1a512c09d0142027c17e8303077e288e33f81f4942720a406d801d1426354c5144a139446027c5628a1294470b64051809d003a0284016809f0fb6098c0fb8f4d0b5a169c4528875111e0ae42418bfa94270b64051809d003a0284016809f14461f6c13181f11e9a0eec45282b917e9211e1bd80a3003a0284016809f144a0b645098aad04863844423836504c63d3445282b917ea0eec59a4aad94262894073802d1bb6288e41480db013a0074050809f1012354c5148ac317ce2e045f28a2305ba0ee41dd818117b128a605180a1013e091c44b8f4d114a0ae4513828917d5284e512884d01ce036c051801d014200b404f8aad1bb620a45628247112e3d346a988a514260ae45f54a25906e28945144ac597c60dd45c04a25906e213407380db013a0074050802d013e202455682fd077e354c6ed882914262f5451281811705284e1ba8a1305122e02556c0e7005a376c1cf81cd109a027404f838706ca2e1c1df8ac506ea2c845bf81d515592e1e06d80e5045e0f12514c0db013a0074050809f101228a4180863d115528a61dc83bf170e354c5ee818114513cce0728f32966700ec03f4ac5813a027c5ea8b3303aa2b1280bc63d0601404e80988aaa02b1ee42f04bd7848e3f1259ac09d0142027c5638bd703aa2cd27bcc4eb1ef1404e33f809d01420d241804f238146028479150119a9a0f1a807c52709b5403601d80811c721f72805c1d315ad2ffe5b08bff03a62c2249bc05b018124a649e893707c224a2804c23b1bb5401e0908524a00b01a4119868ca007026c27687b0a0030aa45e98c909fff0c5c1078e049ffb044c17580c09ff7086c1ca81c29ff304747fbc21501ed3fd608e8ff3842e03da7f8c507085d3fbe18e82e91ed308f41674bd397a6296c1498c8097a70a9c14682a514912df62eb85e49663129c2528a9c931317542ec898896573da420e4b2796562c9c0bd819517a618545d74b2796b20624593861516612d665ac861516f93fb6552818915153fae08f811115453fa630a8df69fcf00ec25380b09fcb16142424e579cae143a7f1ce39015d3b960258ee49fc3028419380f69fbb114429c8fdd01013f7e093812b15193f7636381429fb7133c060863d0a4939ae34886a28ecf019c3b342bb9cd60aea7ecc2dd0e1308dc15d43a9862608dc1ba827b0e120ea27ebc309046a0b6c15e4fd589e617dc20f4fd381ea038c6ed802101193f4610c8fcf826605ca7e6c3951b0d3e3605684b31f1a076a17cc2f91f97044c0604fc9878607ac34042fb85f607a41b54fc7991a0dc45d34fc58baa178a7e1c52b0aca14f27e0c7bf0f6538362ea8e0c82bf04c40e1415b82be007c0ad4fbf8c621a027dec7b70f993eee31c8674882b094c2f6440b8816008c20a4fb9822a03027dbc3d308193ed639b835a9f67168c2a64fb18f921c727d7c7c90eed3eb60dd859a9f57025c04d8f8f0a5a1e8c3c5853c86971d6c3c0434386860d2a7d4c65d01ed3e9e0a9836a9f4b04fc0ed4fa3844a07627d0c72305c93e7e1a483c49f3b0b243144f9b85920e5a7ccc3490ce13e5e1a983929f2b08f41684f93813602647c8c5d70c393e3e296858e9f1b1de43784f8b80d21dac7008dc11c0a003c13a4f89813613bc3d84f87813a044407b4f85803e097a7c1c5a50b3d3e061e8845f08511aee35d86009eff016c05f4f7d8d5e1d927bdc2a91ef30f3c2238f77883e3a040414f75842e047c74247ef80ce15743f78d6902dd3dce18683a49ee3010408282a908a6020a7b7c30d0d7d3db607f84a9008e02ca7b5c0410876107c7b4ce810101) (ReplayFast.packedGroup 6 0x71456587f9101a2c3c22983db04d61ac48418b1484d70634081803d00e601bc0318e1900fe2f1436981270fce09ac3494b0f80e62c3c6008ec12105326e07780dd086640e42908bdf899a1a02577c0ef01ba10cc290880100e629cc0388bdf15de132c64d845319492f7e037807300e22e9409380ef01ba1484251818d020600f40ea908317be1ac429b85670aee328a841c1d52105421604c82370d21420e07e80b0a103010c0e98142a0ff1b243724e9d80963a7283ec04301fa2f7a400c06d00e610cc400857f14e9286650c8439144141ee1ba87dea0f30b84059507781de03745b75075820a0a3c18587b10ece1a84002807e8e4f01cc036906d0e4d40de81b8d1308b6345281bc451206d41ce21d8447088a346a838c2371c7941be5ee85e6a0db111422384411a6137f61888dfca0d70dd46844dff851237fa834c20b1ce11c9e6b98a8500e601b46b9843d15011c063808726a0cf418453a4a79850a409a4ffca79095227fa831c63f1a7d41865378439150940de2298d269cbb0dd46834b4f969e115c22c8d26969f348422d8d2294e701b45a7906314e6417c5074a73a0c62d3c82e8e5d00da01cc2198a73207240dc53a4e5d969e10cc72e903901de037429086810b52418252dca5b14914186012801b1a7e056272ed05d00da39748318a7e9cbb01b482e84331cba29b421c8a809c0f025c703503b8ee21c1a5bcc3171ce12d3e5a7905d086603bc06e807316f2418422d84532076344c5b78d20a07701cc72e8d110b0240e481d50618866418c0398d232072349c81bd03b0b012de682e843301de037421d8447088a2de468d8d190a4240e476e858096f311142198b4f1cba111c07780dd20ba2dbc6984b6da0721a025a7d05d086603bc06e8b4f0876111c5bc8b6d16df148481c9036969f01cc0388b4f16de0a5c4134f0383fe2a2a673cce708a610ec67a4ce799ce111c6764bdf83aa3c0a565cacb17be074c56a4acb83aa073c565505da0c2116422b905d086601cc2bf8d26968301cc0378b8d02f62d02832c4910c4d418683090638ae62012830c07320ba01b453a905f886615fa82ec8a7088210fc21e843300da2a142c0806d087e10f42208a85086a29c42a184330d0200a400d863b0c72103a82dc0ef0052415a82cc3cf09093c0e0588f030285415e31d863109353dde00b80071eed286e039806f00da288421f8a1a985b116461650558c7217aa829c041010241461f5904f8eb61a8a826c5d50bc1412e1a483c6a0933df405850478c821a027b5c3cb1ed54116142828914b121861a882491c192006400856d0ae62182400c8010ad6200a821c75b07d1410650a818b145540fe0c18a04967f05e450b4b23964606640c0818d16512c8e81f8b3f030e2c8a81fc17b03262e2a81ec27b0daa05ba81dc5450d0140e607780dd0a4e18ec2904a5b850a296a611c375184540de2638680a06b01cc0388447052e3282519c291146540ce1d883c4a063169c3404b5f827a38b439a878f108d282e5af8a0b052e2d2a817c28f0512313a2afc7990abd40b631d8edca057190c6ce46118ed61f1430850299aa600846ed4f7384023dca813c30b1c791c360c3870c8d1f1a3c13a4e9d820208240e985851dee3a747da50258b4e07e2811c3cb086e1072810c233203f0c6413a4edb9db61e0a5f9c04f17e536f602a8dbca03b138c252848507d21d743b9501b8a0e10a280cc4c11f6f0f4c24c4fb58252074c0d64f33861e03fc7024ecf8b0a06ba1d5c20f06360eaa6e3c205025605ba6cdc067041a1b026c9c3bb072d32e62cb8d4a98af0c4413d4c3980be103c209854708f12fd60f2815e97e7043c0464be78f9e1e925dfc7c90e592eb60378173005603da5cdc3550352364a4e0c5d70bb22702376c58b0dda07625bfc4771d9e11ea33cc051011d0d7e1f185410f1a1e443dc87370bca19e41af4b358bae178257bc2151fc12af633f88ab83ea07cc02b80c0912f1dec3dd48878bda17ac0308fb690fb0b143144875829a0daa435c3f3080a00da42dc05b018921365218c850876321a41bcc75191218546494815805e2f64455466b8bae178c7da87bc8c37100423b44db9b8e020a017c02f10b50e3e09d8846805f21341aa87db1e66028c04e80a1106e00bc514888f09b621d430d88a50572120c5d68af919820dc4056838f102a1d1c2d586810f9e2cd230dcf231155136e2d48f0d115500be455887d0c3619ac41b884d0fb63ccc051809d0c7600bc26d85a50b5a223c40a81a915ee0d54050809f05722ff45f98b850b8a0dc46cd402f8c7621f433580e701460284016851710d615bc6ed802f1e9a22944438c391051221e29d83d90bd520a61aa8bf4805f20a4435887d106e00bc00e802d112e104413183e3173519ae051809f0a5a3e0c447461b906e21345f380e901b6149479188a5057221d443e83550fb63ccc073801d014200b4335861b157a0cc41718ddb0e3e1c743c58743071e0e7c5bf825f110e0da409b8fc2957b19bc31c83c1112e0e7c1f285d7071e17943db87448c370ae43ed86470cd2315c17280ad102a0f041cf8689071e2af43a3888f0f9e186a335c66b15ef3c8c452466b90ea21f441b884d0fb63ccc04e802f003a028415c8bbf0c7219ac44b841307ca32e41708af6977f090c073802d1bb617b45df4be79e66))) (q (q (ReplayFast.packedGroup 6 0xd424d40c79146206442388a90c72031c40f82610136026404a8af90c7220bc42384a3188e033c17c8ccf009e293c1518a56819f026404d8c47012a2be431c882f108e128c65e80cf021e293c14d8a56819f025404c809b15f2025c5fd8003019e030c06081cd03c207940278c1916ae293c0c6829b1d65207e0638819115218e4423809b012a14a441d80e105a20b4c010823d102e044c58b880115c20a2c52b48178c72026c04a88171002289c57048178c7220bc25180970136043c062881f03ca0e5440b483b9032211c29480c7115218e441d8b1904c22bf258cc095013614a44008667162e2c642fc889a95fb025404d8ae1100218e4513cafd050a295a44fc509065203da41dc5290c7220bc25180970136030c0608021009e016402b82d1064e0c7440b881f97de2fa45138a56902f073404d80950132078444f8a27103e205c41d8a57903e092c40b4a27944e28e41478c50944f0a141448a56913f30f464a8b5118fa304c522829b1785031e40c88a90c7220bc42384a3018e000c0688097012a0264280849b093a00d401183d307aa165c133889f158e2f945fb8bf901823ee417c810f17fa2fc4513843505363bc244fc2d510e30b44193839890df025404c872105ca0914412486d8a0a3e02423c63d115120fe1ca83c49073092c172482f905e18e431f8870905f20bc436863b112120be04a8099107220bc31d8635113e20cc7c9824b107b3e843e9482f9072025404c8871105e18c4125886f10770b947d88f92907318f43218870905704f44234819907e18c441e863910763e4c3e8877b0136025431d8839096218f441580990fa61c8c40c85df05c9206631e882b0c7220ec318883d1f261f343db85d70bc6091c40c4b2b8c122f5a388c31f05010abe3048247055e3f143da87108d7b1af400180111655302611d827e980b12647a64c018c6617b25f0c18116f12f16082868e9787063401e8f5897770f2c2104ba5822a030a5c6c50306521894331468f9eee1a3a5b7c23718ad2db667d8d050c2a330a502c3e516f91ffe3ff900b17c1065e0cb8a04969f2d046b947d996822a043ec8a84968341b45a7492787ca0f8c4934b1593a20f944e24a1980762862589c06d021e3572587c46f17e52bc60878f6695df08f41314a1d843a057a50dc3cd094a1212294c23f0a51286607d8fe300fd1b1e026844b0bbe0faa0a3c40f082610cc29b80810d8e051a393ca0f030e2cb2381c023085110ee2ff901e80c701bc393806308661c0c21d8441088e286450d8b6d179d286e0378a1b098e2f0250dc06f179d28662198447088201bc07780dd0a422f3a381c727086603bc06e806f00da2864290870294331c9c037806d00c610cc82e8a1d20721a042638a188e07286c50e424f8d621c0c1274ad58b521542567c1e1017d1c9e82f8726959714b429d4a79846629e255cc4bd0d0129ce2c185be901b165c0e2480384be17c2400c09501362bc23ffc1d5039e2b3a393c72714e605ec402472794e61c9c031817f0ab2200a393c06d00c64184031843320ee1c9a3fdc4b50a411f9e10687e18aba05aa031c0731002018c673880100e6018c21980ef01ba33d422c8b6f19dd0f6e25a8d4505773ecc2064063886629cc400806305760f6a384c20d02d10f6e1df83db02f60eec1ed807300e21c246528d2319ba34241858107051e41a2384c07300e2116481a8ca119b6341c185810520d10f6e039806f178611645e242bb81de03ac06e9039045e34fc290426b851e0c2c8344063900229cc039826b183a018c60d8137168201cc0378b8d00e230441dc87ff06ea3082031ca7300e601bc1358b8d024e01c4608813710022d0407580251d4e0c2c35087150d9e3d5c6108063039a0aec56a8acb1ff6070c60b83891fb10aee539880104d601cc03181cd026e2d040388c111d4e1aa4395830b051e041406e801b1ce602f2031c07300de2e340938137168201c46088ea70d421a8c6e286af020a00f421980630286050429b8359057630ac3848c2507be0f6c058908515aa305c7228c09200a026c3fd84bb18511c2603980290036103425184cb01622b5215dc073185909ae13582bb0fce2004539818d086601cc038806f20ba32845e18cdb024e3a9c35086cf0fc215ac3848d208ff314dc0a147e78fce0ee440087f908b22bbc5398ab9024e0aec4064aef80e601c46524ab980e601bc5e2480d80e641ac71947f9857609ac4008a7300e601c40378cef19422f0c09383b91cba38ca384c127031a00f43518dc5028614dc2bb42bb84d62004539818d020603ac06e807300e201bc012801b039a07540e787f919422f0c5898c0503fe02f40e182d907121c2470582eb18ca331c726823306220aea384c02501d6070c1c4806f00e62f0c0388ca119b62034753828f1ce21a8468387151ff61c2466347f994e60734400844d08b21fe40ea8073162a037400d80bf017a190c07580251b3a0712406c073004a0c2c18b831119ae3fec65d47f9839e073403980dd00362b2c60080bf09a2134c34047e784d601cc82e8cee84d709ac0ff880114e601bc0398071174a0634081803d086603bc06e852109462f142298297177601fc26586a315721abc841426b900229cc0c68103007a10cc07780eb01ba01cc01285212072128c5778c9b0d0216a42d685a5098e) (ReplayFast.packedGroup 6 0xc741684f5d837635ea7acc3d309353d5e11683c49e9309141ad4b9f814a2e7a79ec70508e93cce3d187971b113cb61e9849e9def1e5c3d14b4f969e2ab2767c05701793b2631e86809d8338a4339481f863e19ba261c81f098612742818ec082af00cc01181569d8b044c05e4ec187621a2a261d02d098521c6438839c9a23115422784431a21207e26185a30b3606fc40f86809ce71cc43db83611ce61792759c3d90aa13a9e2d1854b1f660f4c02f840e9a0f341c5be4e7387b204dc2a84e5d8a0619ca71dc5a300c2031a401c6391005304e60982d09ba718e424e849f09ee140c7cc8802997b0b441d78396898732f41d88dd30d16130c71d4c45966a31143dd4e4d8a5a391629589d69c7f18f43364e3b8a0612726e9c3b10d160e5c281865d1ba61282261c63b098530a61f28c289c6f0dfc4774e338f561daa70fc37d06b537ee2b783e30a75374e01a82d09b4302b40ee4d73822202f265eccbd0cfe35ca6cccbbf06b5365e2ae8aa6915304644544d739ae2207e1d8863b20b618f4051868b072e140c32e881f01ed2ab61d883968a832ab42a04cc7998e1eea6b8c1bf0b3535761a886969a130d441ad4d0797ba0d8a67dce3f0ce91b7e2eb8b7d07b2137c3368675014a191c19886171f620b9a0d1c7910dbe068a677c1630f221b7c0d04ce780b2031244bc3e5112d200e01a8023100512c605684b099bb02b4172483d907a3e425fccbf905a1200e1e9880299b7016405f4cd797ba0d8233dc7bb0f7a1cdc3c7867b06c1333601180be8cf719ec29f4ccb822a02fa663c78f0a81225e50288970961306e27b8c1a998709247e24cbd8d0216546bd4cbb89ee126a603c13f180d32961f28d8299370f5427f849a984311c402a8478898730841a482ff0602130c7364c7d81be31f264ac6ef1f8531f60e280e300661282615c7cd0f6e2cd2610cd9d1a7e30846154c3d9b320e4a615c47d187a275448989df13ce30ac4bc4c2198422d3a615c13f18550576019802302b931963e78f9098c3146407b4c579b423be2628c78f0f7530f661e868b064e0b5c01a84a10a263e6261ec503065230f2626c3d30bd5312611e85ec987b0b5c01a84a0985b086409981c4985734e46cb8fc297e3047c2934b4f87622fc23eccb4f0fb130a62968f8f1b2e14ea612c10d1dcd30861a48681096e19d260ec4c30d01306e281867097f30c745fc4c199f2e36847134c178faa1f3430e4c13847a17c2608c5a50b35302e03084de980f1cdc5ea4bfd8a2e0ff423a4bfb842203da5fcc3290cdd2fde11f832505ad2fc65c6868a97d315bc2b289ae97cb15944b74bd780ea40025e1c4eb1ef52d5e1038dd296a3044c762470d85261c3258dc3cd20392c6604a8f32962f043419e4b1380d23ffa1d4c20b07511fbe10687ee961713cc7af4afd862e38da573c2911ae12b7e2748e3a959b041470f4a77813a2c4a52bc1292101293e022907894370a4c81748a9863e40a2451d073206d22461048ece911308347a4487f822a3f6a43ec1011ded21de1908ff890df082c7ae48558c763b22424c1011e59211e0848dfa906713ac53b47f1862a1fc23f6c18d0fd91fae01d87ea9063168c7d6482f89c6286a406c21d101920660219082901f18dc43e4801865a376a3eec6390bd91d0608a87408eef044479e46f181f61f720f7c6330c4d076602b81ee818f01742a840b7816e18c445440b79032025c04d80950132228c05b80c715f22b340ec86f10a5220cc400886f0e8e20ec42a8395161621247e8837515751bc604a809901362be4417864105e222445708f930fa21dec25885df162d076605b80c7012a026c31e8639103207641308ae083b318e431e8830818f02dc40c80c7105e128c33f80970136211c3bb883310de1bc43a387a5107621540ec880f149e22242c7852f10fd076604b809503b2076c09f813710ee289c27b85c90ba22c6a513c49b07a615423bbc777016e025404c8819108e18e4130883115b51dde40c88a3105e026c04a809914ae142c2578a270eed295e40c8847016e295c194831d0ce5295e2948639105e128c04a82d1006a08f424d850309fe20c456f8ae715b228e62ff889a944f1f2444d85d90c39205e2ff868e816f206406388a3144e295c51c8111022602dc419886f0e8e20ec8198854816f28e408a8111022603844518a57105e128c04d8099163202dc57e80e1114614a416882d3047a205a58cc09b0132031401082d115fb333466585c7183128e64518a57105e128c33f8097013624dc06180c100ae28e4419886f0e8e1e9441d885515fa22247c7855110ed28e641786390946030c04b809b013228e46668bfb03c2172460c4a398946030402b8059009e0084061852905a20c9c18e8831039a025c04d8be918a228e45a48c3d18c207841478bc318152bf60dd859c94af20bc33f809b012a0264320863d1cda0bcc4488c471f261f443bd84b10bbe333a513c819018e20bc251809701322bf40718115093a126c01a8023108e207c0628a4f14ae206441784a3018a18e41338a2695fb20bc25180970132211c06180c10042008c02c849f093603d427b82d1149e289c52bc83310aa21bc1a987470725293e33f8fac944f025c04c863910622f946268c4903c2171c603483194ae092412288309077025c04c8f96903f038407182d1019f)) (q (ReplayFast.packedGroup 6 0x389a858c62d0cb20b3a855c149006d3aee02d8eba94ab42ac52a50af89f61482856c6750a4213f4337507580d241d2855c29b050a290a854ca6519aa0a3c64841b1836207c2853c5ab006e052c2a650a5976e05ec5344a5598f6286c52a46bd80d61af25e9cbd305560a9c14a8a40a14718dc340509fa13e31ec14b8a54a143169c2cc509f85220aa45214f1b875a3c6a00dc01b005201b4039841308ed424618e834ea11b141423c508193aa23cc2b489dea0bb12e4340505b86fa0dfc4664f6785c2286279bc95f049625d277bc24b0492247a74fc3d10859387e2eb86169b47181c4f84869890626f2031c06310d1335e1f28cd686bf04f41af4d9992c6092c4bc4d7fa1222b2a69dc3b703660e6266bc3e3134d1586296905a83cf2f9c69d402d83ce00b42b089ea985708f46d14561805a079c2b089731af627b40dd8f1713c2270c4f4848313b2262c2ec8be586a242225ced09306b52b161258cd716f9210630b8be70b1920c61c383c08fab18ec1fd8e9e8dbf0fd42a844d580c2103c0b2c03504c500b6016858302ca15846bd81a509aa1b7c4b0894f12b23d9c2eb852f21411b7e0d2824b0dbe27744c289df0bae0ec41a8902d072e26f4159848311d218741bf8d988dbf38d43d187a50f9e1b7c4c78b7311e11b7e29785d7211626441d8902d072e26041598ac489ab25944b78b7311a100b62b081650dbe27942eb89d71116256c2d5802d0faa092c6bd83b103663f441cb8987056614a481c8351211a0b4426a87cd047a08b430c88eb01ee191c0b1868b172614145ce85ff13c51f560b289710dbf06ec1cc8687106115860b2815306d635fc0dd81b320ba0ec411e839689ab0acc1ca83c3078a0dec1988f3706b50f9e1f28cc7140905960b281e7139e079c6bd81a5037623b44f085710a5a262c77b89d887bb1d5c35643579856421a0b2cd7b037606940e68357210205941ee89d7130a41b447443dd9af606ec0d283dd13ca263c83688f087bb14ac2b285d707ba16cc71a8e1f0f460f641f283e30f6e422c4c0897f129e26442d6863b0a2e092c26a847d0dbd0f76295895b130e0d4434b89e30f662cac4a14357a13e260a0b2c96f12e22114420897712ca2f9429585b31c6a175c77b8e1f0ac21e8c1ee83e702ca1e2c3ea83571f8542066bd81b3037606941d8839720ba15ec294823d06d604dc85188e912b226144a089db0ae2091c84050a39f861e343c487b91b2a3d9c71a89431656278a850d08b0f453bde0b18ef6a13f272c4e68b7311cd427623e8f90a1370d4437f50999eae03da84bc52b0bae331284ac4832111424e5ee8b7ca12331445be50898a5e4222847c4fb0b7d42361a88e72a1170d443ea50899b2234e25d8c17b1761421e2eb8618a10b0b94841c7230f7942061378c3ea0f31cbc36d460184de1802246c5bb091a167283bc1630a5e3bde2d985619c6a3bdc2b04c618a0216fa288c51118c13b2e0398ecaa0e714fc6288b34a0db0d441bf8ac29c3f387c2c5506b834a38d2834c24b1a113cce1238c2e96e714bc2d98f331c69223e4478b72985f0f945658c510bcd2f261f28c44911f2f240bc8c2e83cf223c6bd83b1037606cc1cb905d207208f41b581e703be2fac1e2834f01c6198c80750618a56331282fc0f30a4141761d8839705a240e607a8329201f16fc34550059dee34e2800c4f709393e866e287649dc3053c12e836a9c3f1e8c3c58aca9b130d441228e1e9797407c02d81f6967b14bc2d98d88911f3d7444748a58a02126a447c88f1f4225e21abc3571dc20502447d005114a222c44783b11af6403c4f348a59796418c80288a51f4227544e4852d090640043d1878b11e604f459e4fa18762401431c9055080a0fcc1cd8fa1072d22961d888a1114a40e44f9500f8c722fac81a900ea07318e45f59035201e35ea81ac65b0a2a19b2817c23d1ebd402e31c85f2a00b418c5e59005201625b44b5896912e225dc296902ea00340042c75005a0c6417480289b1130e27944df856f07be0d444f190298bb23914662500f836640e2802cbcb0a5a417c807900506a214b48308483205226d42ec9034a0c30d444db896107be14ec3c8873720c20d6c1bf88f0a0c309144a4500f8a5a263c4bf900f205d417e4e389a7130215bc1a889c50bb21a5c3c4853d027a238a82ed0631796260c4e689d313760d444e885d9206a416e29789caa073078c6c650358faa1e8c81a50378a5a120c2b7902987be14348145035a00234ea817c3df0a1a120c814c53b095a1de43c6458b8a5a162a80fc1f303ee0444060501d804200d420650058ae24012807c56f12fd402e4b4856f12d9401646d856f11cd3fe604e80a301b603a48074fa198923e825f4cbe911ce15b44e54fa19ff23e82016c09f005a21c2800c1a51af53ffe2bf854a9ff303b41684bcb97960fe420385ab17d6100428f857f07623f641cc81df078a38a42168fe38fb226e27edc8cf0ada25621cdc09f01420e6a7ecc5ab0a993eb6475856d13ad3e8601b81b710e13e6607185be9ecf256c71a8958979716ac7b38bcb0b562fac2a883b1073206cc0ef85bf078a3e4e07a80e3069d2f2e6bd85ab0aa2052c0d9817320c62fac5a789e711e627cc4e4899113be16cc0b1848317953e3e1d883c29ef700840604f67906206ec2dd859f20c6126c01a88709ebf) (q (ReplayFast.packedGroup 6 0x23f28ccc0311bb5465e28e8674a32b23bc09e8974a22f012c88b4db7821a36da420c4831081464e1a9919185720e4a672d14b0e2219ba5dacc91176a0dd4672518f842237b28c6c2111af519ae124837d06a219aa8c5c3b107813bbe0108eeea313015c06250e18c8217b2744c117045d32fe2d484070a95320628490e098ab087465f437784de0d541bb4a5b9cfe134c32089368e031c0452d8a3c8e031c04147828918a91c06620829b190109360828309046a00fc16d829b066e1c04126419d833a0a6c74451878b461a0286dc67f0601393e02790da97b701647dc45898a5e1622564ce4f1592074c5ed51858b561542725c36f1c954146050832921c5393e0ea8ac88ad3276c477856913a1392e18b82789a5b17ec18b8e4e902f13cc40b4d1f8ab243b266ac041079a12a48288c4f81f6020a153c32905ad0a6627c842e851b0a64153828d19aa0a1464842a7854e0a741458c7a854f313c1488c3685330a6415382a1052a30d214cc28d050e0a646404a1b97a6286a146cc5518820a3462e4d1d8b52154a655c3e10bc1327e64f8ca91a3a17fc6964c9f9a3e327c2fb8caa9a3f17ec2fc8d1e968b3bd4011808c96732a9459c81d116892b4e54e8a93153e13cc11983cb086e392a564cad3039e2b228bfd17f1295460e4a289210496247a8c0c245048e25ca8bfc9ed22fb18244f8424f808a0b841278a4ea2f70a3c579516f86ca0f1a0cec03f22dd06661548086830706640ce81850306298a0cec199142e067450f4199833606640c08bb2a2f300ec05751778c66433c74351758a023eda597c181165d45ce16e8309066d45c6078834ea2df0a6c03f516d879e13ac20f516b807602028b4c4f71eb1459e05688ce87230d541c85165843a070a81fc22102ed063e0c78225164640fc5154db7861e36dc58b5163937a058c4c0516182f2060c54c515f81320c2416d8db88d6f1d8435b4f4b82363d2a8aec17702ea037c8adc01f0119456627f83d508611f1e2fc87c720413dbe2fd8f6f083d455e7c5841f22ab004400b8e3ca2a70f4c4524e339c66193a8a8c6330c51453e31e82fea29b04bc0ba514b865a0a028a4c21f02ed451e78d83971cee0f028a2c13f17a9450e08291419d12020a749c0611d26099a89fc4e30a1d44f60308266a277140424c513982a63eca89bc9570ae2233a89ac5a909bd306e60d86570c4d44ce24b8598a1f3175c3dc87cf21f2178a898c0611c1d44be2c28bec99eb17fc2fc8cf4978b0c2c5e2512d85960b0c0164def8422027c08f8deea25704342874e5f80ca397a86cc03d0252073c08181ad21b20202894c4a50d8d449e106855719b144962789022a24713942ac90229d0b046c03682231d09448627583cf0839447e22e8f50a23b04a40fe81ac9e5711442548f2aa23704cc4064fdd807a3f7288cc20502d53ba61068ee8a22f0f2c21b853907d1442608a84f7097602fc01184988c0b18148848378a22b195433751138caa18a22cdc5a30b35338e1ba8ce2a2234434716510f97aa44365098fc2a217041404151098ab61a5a883c75d07d54416312849aa1fb06a471a4843a1fa210a70dc1031c35440e1378826a1fb43f4038806f11060e1c8818ba31096058c4025103904e212c1378898a203225487fc40120a943f6425837d104d43ee643855d191d28be0bd8179145d3f061a986969cd73f0430147cb9cd6020a3dac7b50f963f1487cd08704860acc17f50f78caa07ba87ac63d069219ba879c5910c4d3e7631b8f9ca1e3159443c4b17861e2c5a876c17921d912362d2848c8fab16a43ea4a77844629da527c0ff149d06e62d381b8882b190420a50ef8b46152a0a3c03d028d159e0bf85668e2f081c38b4dcb8636372a7b7c2a10c2137a60338de889b308047b744d789b219fc26b4e4b8bfe392c21d50ed83fe3362875c44d008202021a0c347068203da874c05f1b020562873c051011943967b2868aa1c7047c7114da59b4a363c7164fa98cb63ea2377c52d027614f43778da4a1c30c8c7fa50df876a0ecc07b4b6183262d84531817b17650c0e182830306820b5a86ed0cf069d419e04e80a309b9228e4519066a1b7043c06050d98dc61a8a86bc4f70a4143561088da8836f00dc0db8398a1a731c4542828919652cfe15c82e294572c8c5158b3f14192efe15c90b3177e186272ec3f90aa10e7604f80a10739383e0518e0e997f088c1cc4afb8a263972571cae3197e2bfc16f8c5295c72b8c16d82e115f52b8e57182dd189506e60dc859aa1a30c7416950cf863a0c8c31450c5a18a1f72866c31d059d432e02a808ea0bf037c82f487d808e21f2864c23d05a9431e1c0838312c91c9e1dd839883271c9c0c9817d143d431631c888721713e1615c8c1899bf00c47c2486993ae21a44ee4ca7994e29ec1478cdea18701842f54e0f87a600da601c3d318361262596cc03168a283c0c08b2c99b3049c0b54c2786920c12601cc03143e06345c74c0382f205ec5164b6b984e32745378cd916d6383c60150c186920bfc1e290bf864e0b5a85ec615057942ee2968cc4a17318e40f7862d047a42c26b2c5a703723594722c8a50b3d35962d390a10b36126c0dc8d648ac3158472289cca16f06d42cd50a5983612725b2d0a516c942d66a0814906d1295631c82d5216207ba50dca55146a286c61b50b3848a) (ReplayFast.packedGroup 6 0x1b5c6e0920b046609cc1458aa881172224552846701164836011901a9d9b46fc2fd85f9153e3b34555520b9d1a2a4281ec20b00ce0dd40068e051c263874009827a801b0034007903c9b8f09ec36a8dc6a4131574903c689154d481654c920387722a6a900c1810d8d47fe18482db033947f62ae86c6a3f70834104820315162a347b18a8ea3f3111c55451f78e1a47d61dc8a98a3e736c454851f18c260b5a8f7c5f9155147b6036811901ed47ae1c481cd03854786100830d0f61475e04c83131c09474e272912989c62a7c73dd1591541365e1858311152e39ec54a491987aa350a454c435153a01548eb47c58bf62aa2363c1731515022629480888c232a545488a9705fa0b6c3634529804200d4294811702361842363c29d123118465528aa30c1f1734547452988ce10a4071808c869713c48e98aa68543007c045404d8796479427291bf054222a42ef8a97021a18442fd8a93065a013420e85290a062a845a5834b225114a608b806d1d2a03dc54582171b2d01362ef804d07961d943ad91290d8e2a84251876d0d561dac3e291e51ede27d415088a90a062a5c294860e9edf041c04145298bee2aac2fd8a93065a01c43b686ab1c0246fc272806b021a3dc429489f5022e03dc0fd82151c0a0c3454d46118c22107a454d1e7154a354454e83cb23ca13947458a9114960efc54c8f6f11522a4a150d1e7154a354454e83cb1556004454b8e8b1522478415091e9877e2a628f3c117082e142c2b191e708e202428f3c0551aa94796220843d086a27d48f1caa51aa22a72294c097151a026c5508099152a00442fd8aab1526140c3128b8d093a14a42ca8ec8a3c317dc54e8a4b087218447ea51dfa0122a428eec3cf079a2a7c54e91d988c2024a838c09920e1399608d8e6508663a3a732ce6502123a345474e658632476c8ec8e64a3b70a4455451d98bfe13cc7008e1d083e005c21d51d78866023a40bc10d06320a3c2208816a2d312d48b44ae78212080c57351d5a37e3c528e9c4eb09ca2a8455180a31d09472e8e58a951bfa1c3c3aa864f0c2618545508d758b2e35d28e5c505044601b47f08117151e07fc8e54b23819217e41488dfd0e1e1d543f986130c2a2a848e98d748fe70a448df830b1e0e13a427a8aa3154e1fcc0038237152a0c9c7428ef113e91fce2fc829106161fcc13a4ae78bf20a441858b230132025c0078a95151a2b9c13a8395064e0b6438782d30eaa184c3274b23861601a471e86c11b7208c411b87ab05b22a543278fcd1b0e184c43844db8bf2136c59151d383f603548e9850b1d8e3fac54781fd04064752763c4ff00e617e4148830b1fc22a5411b8dfd15ce1c3c6ea82db0eaa1a84548864f0c26326c25a8a9d1ee23b1c4fa51d5954e165c54651d3954600448e8d159153d136e001800f09b5473e04d84e30d71473610591cb9fa22a2a738ca8b1fda39c28bdc28315292c5e0088aa896170a6c5484011861e0434272806b087e45ec58b82a905220a744fa8a9315223a346d88a8f153608048e58fd5079200441e786c31dce2a843aa85c709462c2c55386131149472e8bd8b17053a2a4415489f51d1a2a3c1488a931b622a6c100810d061e0cec16c84e500d61dac70087ab1c0a2c2c04c86130a522a528bdc5f7061e1394392876f0ca541063b586a91faa00240414e159552307e1458e8b15212af631d8abc971f01740ac4b378ae22662564cac9166d2e2e154829b18e128b65c58a2d183e061c5c74b8ba08206240cf8b8a972f040c70a4ab5972e0b7c16d8ab4972f2abc16e8b96a16f169c85b4b6996622da2873d0e716e212a455150e78956129455050cf8ae2274a76dc1071db62d2a854c3cb1fa941ce2838801006a10c2806cb1513d138be0ff855902d930d62959072984701842094c1581f640325e9c4a5169618543c08771090d2d2e252913e96470c6414b86b8960338bc2874aeb89463bca520c4bb193528d60df83989463005420e4a0393f23174648828914c927e64fc8297051628d24fccc370546290a14fc29f18820aac518429f853e0a8452449f7940629044fc829113ed290614b82a915d5280e580917b140528ce5e9909f215128ae10e8593038d282e08a84cd215d28265c88c231829281e5058a0714220a3c5aa4a0796960a4450447018e02281c61a8a32942b046c87349a98bbe26a2503c701053a0a8c1458a40831f18c486786590cdd05f65918a2b031e281c0be8a149a43112c69051c982320242443c88708152ce625e859122e92b1e056813f03b9214e15c80a3013a028404f80ad15f22b1c24181a910a51ffe3ff8b38a38f10c423851c58b4e167a5a5c29705522d2a8e1c6431a7d470605684b2986b0a5c15482a3186937462758dd09d5342cc7548b3ea0cf18fc7fc83fd20cd46fe1ce881494972a442ef8a9c946728cc5184a3f947e185452551bd9c02107a8ddc63f0bd946e62d58beaa2cb00cc7c191650b3120fe41f8300a10702840518f4c8e0b0bac38242e785ce420c2f251b79d160f1a8dac1171d1d09960308264a367165c6ac479b8ec61e6a8d8ce3f005942661a09098a35f38cc2114e819d0244828d6c5d52357370c2f051a98d5e20628d3c6a100fd46963b18758a347132c7bf5049820244842539048a343082c66c519f820e43aa8cec8d1049623b28cdc907027a))))) (q (q (q (ReplayFast.packedGroup 6 0x27d40268a8f04362a2c1108d2c8437486c549806904ee2a8c6e4821b03f60c5c7028e1d08422a7c1ba827b0026485c6f48e2f830a2a9210dc277154637242108a9f24362a4c079809b012e03445508a8d07aa086410d821d15162a6c553903d0aae10a42338aa48d73013454782771546372490d8a9315520a5c5f08d2c809b09dc5518dc904da486c54981fb009a084410a89f5151a2a6c04b83171bae1ae26e4c107021648823f0c611151d09b62108a9f04ee2a8c13689f50c222a3c3f08c1f88ce173455247e188422a7c07980df242909b62108a9f24362a4c0fd80f304da1f842148d6307a22a8454e809b0082375c72f426da4362a4c18b827104da2a6c7b28dc922f51f8690d8a930fc22a949078aa9052e4464001922a8fc3108454f921b152607ec22f8aa9153a0a5c0208e5f013639ea210d21b15261084545821f15360c5c13b8aa304262a3c08587e113ea11042728c1f0d1e375e14b8aa88fc31f8457e4bbb886a3c423f0c277154613942108a8b04322a3404b81fb24362a4c0348213151e042c10f8a9b062e38147008221154e372c2e08aa4884309dc55184e524362a4c03481fb08422a943f08a8f02162eec2ae8aa70446087454d8a8d1fbe0c5c1ba80971c0a37a4700818113ea2bf46e5c43308da2aa47698a9c977709dc55187e1151e2eec6a1ca9b044634b62e38aa6983f486c3e28a92977709dc55187e1151e1394085921b15260c5c3e2903c8fc309dc55184e524362a4c0268211042e08544fa8a8d154e2a6c083855d0fe9108613b8aa309ca486c549855908422a3c0268211042a27d45468a9b020e1fd2210c2770b9a2a8a13bd21b152609dc4fa8aa908422a5c60f827713ea18445478dd7154a2eec36c8d2d15161f8454f84651b951f860c2921b152638bc3f092269a5b108454b827713ea34b4554921b1526037c10f8e8b15362a446a983170466008c6a182749baf108454b827713ea11bc8e44d2d8e1e2eee3b68dcb155209dc4fa921b152610cc237846508d62a9454f8a9d0bf62eec2aa85591a5a2a9a210caa904ee27d43088a8f24362a4c0fd8291061604246e5843308de11942358aa5153e2a742fd83cb22ae48a4278870f154e1db411084210ab22a2a6a1c5fb1a862a7a6e5c27715fa27d2696c22115152bf606f809084ef2aa490d8a93052e3b1c0818a8f0426084410a8a8b151a2a6c1ba82771bae2bf46b380070d4e487213bd21b152648947638103151e084c5458217154e085454d8277153e041454b80f301be372c9078aab08c63d1a13bc375052e17ec223855d1a5a005c13b4ec7a44a486c549829703f63b1c54f85fb088e455c18b8a9b1eca1f846e4cdc9010d3b1e9168ec71b963fc45554f65842a087c547818115153b1e9168f651542026c90d8a93052e2f84553922503f603cc7638aab22322a949178df91f022a72917d21b152601a40fd80f301be1a84801830b1e8e2a5a88cd21b15260a5c5f08aa708b64462916cf651542026c90d8a93052e2f8455392250866118c552920f2233021c3508e190d9e2c4c54d821f04362a2c54685571fbe44627b2d21b15260a5c91281fb1ac610cc231845d153a010426d8aab24560c441858a95152e18947b2522ba41e486c549806903f6377c04b8a8d0432086c91544db852e0c6426d5225a4362a4c14b80cd17c22a9c2789225153d2f8690d8a9303f60884111821715162f8454d522b9ce22a6a914c0d724362a4c2fd84f104f22a9c11082231516489e1ba8a9aa44b033490d8a9303f6489c54d9225154e088410b8a8b17c32f84547522784462a9c912c4ed1cf5486622c9218a44704240829221951e18444fa47e183f6087c10d822315163f7c3f08aa6a43f0c3c19e521d80fe02140838453088e2a8c54e842b153d375e10982111516375c546517b842a087c10d8a8f22f62a2a90dc0f1050148662738e5ea42f03cc06f8467242b1c0c046521395220a8c55452119bb62a4a907caa51fda066c1098a8e9b972aa49078a8f0426372c7f6520f83362a946e5d20b01e2372c1408a92a41713cc27484ef153e2a8c55091e788c6358a6e5c5f9052e0c640fd8dcb1516084c547810309b610cc223845308b22a7c54e8f311545372e18c8181151e085454d837504f21c2c3a88dcaa297452c555517b9caa2a320cec9f515360c3408190091522067416d917a9bc33784783c28301322a52766c2e9069d3b1e03283190bf238f43d88007234d2c8e03991bf01ee3f84183832b06422a545498a97013208dc7668275020a409c3878b230eaa11647838aa30c2a3b1c55051e3863213843294eeb820e397a525cd5313e9247628384308f8f138c1e684868c233554010827f0099022e2328b44809b2a4c554811701162aac0268a971d1602446a98a91086601541458610809b013454f8aa90522045c0488e8d08661184548861194961f1a045ca931552045c8f18a970522013454f808b152a024474684611522292c17e82db0c2217cc31c891c809b2aa4148804d154a479c5518d47088617ec1858e8d1522292c1198eea809b2aa408b8f4b01223a3455184671522013454f51e395262aa41df83bd15322a6c1b782951245013602691e723c52226219845308520f4454e408b8a0e045c03680a115ee0ca454d80f71d2a0c5c10b821115162a9c1ba8fdf0116) (ReplayFast.packedGroup 6 0xa9a2dcd22311522a2c10684db153e1574068834b8bfe476c1a54489835e2a3426d8a9f11522a2c0928389072a2a6c1ba8ee90e9e3dca21dd22311522a2c10684db153e1574068828f0f8a0d2a0e0c5030c4a0b5c0e084a086973e2c8aa8424835f06bc21d8aab23322a4c4548a8b040a025c26d8a9f01a20494012802b009a0c8c598834b01ee47b408e812113ea2a3c551870d0302139454c91d71bd10d2e21d8aab11522a2c102809709b62a7c03380d109c2140c28484fd0d862a845538aa30eda12220d7c43b155622a45458205012e136c54f806701a22a5c911834b0d861db40d785030a1213f45508aa7154612261e7855d01a610720d7ca97244622a4545820501a2025c033834b0d861eb48cc8a93035e0dcc54c8375153610ec5558689154e136c54f88a91516157421d8aab040a00cc2dc85830b0a2a8425084990c3e0eec54786810b8e12dc551434b91522a2c8cc8a93035e0dd454d843b1556136c54f84f1240d06be54b81af23322a4c26d8a9f11522a2c012802b009a122454d86bf09c213941a580f71fd627d43ef8a8e8d7f2a5c2448a9b244610ec55588a91516081404b84db153e034409292091c2512260d7922308762aac8cc8a9311522a2c102809709b62a7c03380d1006201343748e410fea1f8435f86e30ee2157454a8389154e122416b86130c4a2a841e78a7309151ba626d8a9f11522a2c012802b009a138427280f71546046c7f589f520f62a3a0d7d22308762aac8cc8a9311522a2c10284db153e049401980f5065e0ca454d8a9506ea0e2c37487e1035e13ac2c18aa10cc2128221dd199152622a45458205012e136c54f80d10bfe13cc21d87f1152e488c53c91bd13ea0dd479f8a9a8fe310ec07a84db153e466454988a915160814092804d063a0c8454a8a9b046e0e2c1ba8dc70fe22a9c38386e314e606ba21dc4db153e466454985ff11522a2c21d92230fde3d9454b443b89b62a7c2799199152617fc4548a8b040a025c03380d10d821b0c6e0876d237a478c54b91db14f210ec4fa8017000e10940b18ddea3c722a4545919915263d948de51d786ea480a8dec4db153e13cc4548a8b040a034404b80670d861db43608dc123322a4c2ff81251bd237ac13d91db002e08cc54b841f152210cc03e8d4d13e91fbe26d8a9f11522a2c09280250056013407c8dc901ee2a8c27d84f7154e1fbc5505199806209fa88cc3bd151d1afe4548a8b012e081406880670d7d1f864548a8b012e081406880670fc13cfe1908327152e2a54911828f20e138be4548a8b004a00ac0268e2e89b700cc26d84309c5f3c640908a9b1cea0dd454944db9e7e22a454580d1024a007c01880f501c6138428284ff09f2141c6ed8aa715422a8c5558a93041a026c6e4837506e62a6c54c91190ece136c04683bb13ea060454744db951610cc71784db13e9446627c8aa31b9222a4545806709c21414553820d01a213fc550809b0f621a8479f803302c6155c2168aa508be119c54e90eb13e93cfe4548a8b00ce034409280332232138428284ff09f22a9c5508aa3041a026c6e486c31c261e1c2ab8aa5085a10cc22f8b4b15393b1e1478ec7000e09ca717c61108ce38bc54746d58daa2dba374c6e90ea63cfa525c28f149545ee1548aa894f3488c2ff8a7915222c5c7328aa289b7136c5545119806610c2885ca9311233ae4554448989c2049401885070a12140c54f8aa71542161444883cf09113ae60268291052e2a5c8f689f498231284608849a9ad31a0c5534b31804a00ac02680f91b9203dc27e8aa2915301340bb47e18d821d4c75c448989160e248f840d181a20c1c8cc416f82de35a489040d3888222a44fa40d1860e00940158031009a2a4c18c830b06222aac54b8a9501a2034c16883430cc5034e549831715360c64555920715260c4454a8319155618945508613062e2a6c0698395151a0e241858a97009a00ac18380d123da27d40128877151e365c55180d7024a00cc2c288910dca1bac70c87750916122400483cf16622a7c7c0901b154a10cc5f040d395260c2c54b804d00560c1c06883171536009407b8311152a00c41a38d8681a32a4c18c8aab0a062a842838a9f079e142455380251b2e2a8c1888a9506162a5c18b8a9b01a6034418381250062197c16882d705d20e241ca8a91151a08cc44886e50d2600fc4fa85c70fc1365e18c8aab009a13f46cb50bd87722a5a81ec3bb151d3f7e2fc8319052e09d4387875523c53d961b983752409371e18c855d0bfe371a769c4e906363812763c28f221539ee54e8a9f0796139403580a30866372402685011cf62aac7638a8f1da601b408c91ed1cea39dc1908a93152a2a6c2ff8201237a475a769c50b08e93b1e54f84e5086637240268611023a27d473a8a930bfe0c64347829323d139ee280850b009a0c8c8f684749c47141c0268323237e47b26a1c3231c452f86081819b01012bf63878dd50eda1a8420f800901091ae618a90bc8843046c0484277809a0c1c18791ed152d09b63448a9a809b09b44fa804d08662bf2136c04d04ee2a8c10dc4591551013613b8aa31b92486c549804d09ce2a9c10d89f51bae2f8210dc277154601342718aa108422a7c10d8aa508ce358a10dc277154601342738aa7042e183a026c277154601345478d4304ee2a8c6e4826d0d72)) (q (ReplayFast.packedGroup 6 0x2a441458ad285fb09dc5518089153e13cc5548d47153a10e41e5841f0ed63704210829d1526046c036804d1cca2a5c17e8a951c2a37f217ece77063a0ba428a834e853b0a0c54a8aa90e22302454b82fd15220a7416d891a8c1f0c3c702442184ee1084551427781122a7c5548011152e47243078aa501122a7c5548011152e10fc6e48611151e11b454e874f0b8e380455387831cf609da307c6110c1d09de5a58aa08113022427c8aa30c222a3c2828d2c81132aa40448277152e0a4414e8a93074b30245484277811246fc02681191cea38545494089a37e013413b8a9301122a5c08c8e74811309dc54980890c222a3c6ee8a9b0402022c55184e90749022e08d808a874b0cc43238aa30ce620944118db684ef46fc13b8611151e0e9455382030e162a6c3878a9724461c1c423470f874a2a9c27a91bf04ee01b402681191cee2a546fe870f0eaa194a385c4f5155246fc3088a8f009a2b9c54b832123d90e968df82770c222a3c1d280d5040207f454d91cb15190e968df8277074a2a5c911833d0e0f01a48df806d001a1ca43928e1d1f1209d48108aa104622a441ea8053006d0e968df827700da013408c8e7723da2a541908a9b074a0dd44548a8a874b37f438587510e0e1dc408c800d009a36ec1d28a8d071236a42c18597154213bc8ee8d76867b488c19e47ad8c222a3c00685c71c922a9a047c053011d1d3e27284351da1034e54f8a93061637242708b171556142455380d323f61f148ab46e9841a1b1a36acaab0a062a842848aa701a60f3c04d806b1b921384006804d047e2a5418491fb1c0a38048fe841c8b732a5c911850709fe2aac5508ddb047608fc5488a95053a3fa226dc5050862136c55284571b9200d41e483d107aa2a7455084e30506200454a8bd31555136e436821b153a45640208aa115521c4454b82a91db512268ff8a94864f0a3c911800d009a386404381731fd90c7e545820b1ce1033618f91bf24462a5c6e48aa3009a01d400287e5153e040c54780cd01f20ef41df8a9b15320c9c54980711a863a1c34543278556111c2fd8afd1c950c7e5458103151e488c54b818723d100164fa9223152e372455180cd01f2003402680f506460c7c18e8aab15262a542fc82971bfa1c3c3b68005153e111c13c8afd079e0f2c5508a9d02e612d47f6827b88d21482002c9f51152040c5479223152e2a2c8f49223152e0c7c549829706462aac2fc831d152a37f46ea86a10e16359c1908a9b1b922a8c0c3886f000a021421984531e622a7213cc4471fa909b602680710d521cac8df80f71cea0cb454b8aab24460aa490f41c18406400a0d7c45d153a010455491bf086613e4039850b009a03dc3f2851101f23fac54b8c9b01062a3c30986a10d521dbc39587f3108e2a6a0cec0d7154e13c454f84ed15422a3c4fa8181033a118c28f8aa9096a2a7422988be833b2a3c2e18aa4830b04846a140d7951e27d40c080cd01aa035c0c28071033a2a4c54b870d0cd22a649018073153e13ac55080cd01ae01c454980ed01ba13841ba8dff15220d3c17b8681096e14920c2d1bf009a06141918e86833b01c40d78a92830b2a3c4fa8a97035e2a4c34489f5030a06040ce41afa0f609b20c2c32d065e2a4c83d8a9a801b136c54f800d01a313cc2788d69155500368cc8a93001a2a9c26d8a9f009a03446e49223030a2a8c54b80f51c5e0c8c18e85bf15562a542ff8b6f20761222068c4db153e22a45459199152600345538025005603440ff820b151e2a6c308868913ea2aac1d98f751546205c1de8a9681a3466454984db153e09ec54d80d106420c9c1978a97152a2aac04c82370bfe476c81340d181a207042dc8aaa81a322a45459199152609e41b98a9904f62a6c26d8a9f0f8a03448ed90bc81a3466454981af151a22a4545806701a200c48388e3d152a08cc1ca8fcd15223fbc16c8db9152d09e626d8a9f23322a4c0068279154d09ee26d8a9f11522a2c8cc8a93001a2a9c1ba827984f209ec55581c10a121f140689199152600ac4488dea84f709e48cc8a93001a2a9c0d78a8d09b62a7c4548a8b00ce034401285ff0b7238146f58e011c3a476c13d8a97002e08cc74b841f15222a8c2208e8b13e916e626d8a9f233228e45494279a3322a4c26d8a9f04f2026454a832914722aaa13cc5b9152e03848cc8a9311522a2c03380d1003e381470e827915560ca454a8a4b1cf909e626d8a9f01a217fc8ed82788b73466454984db153e22a4545806701a20c8c18e8aab152a17fc04c8dbf16dd12260d78a8d09b62a7c2c1859710662a8221dc50123650616012802b009a03e46e480f709f62a8a006c00d23322a4a006c8a9151600341ba85b9153500360c28a9709b62a7c21d8aab0bfe12244548a8b041a157406881250fde003470945b9830a2a5c4548a8b06e647d2244c4db153e22a45458125063a0c8454a8a9b06ea1b54774443b830a2a5c4548a8b041a136c54f855d01a204941918b310382384c21d8375151e0ef454d41c1835e2a3401980310132026c54a81c1154110ee0c28a9706462cc44548a8b041a136c54f855d01a204943b38e1323ae45820c2c8a91516083426d8a9f0aba019c0688125003e488c21d89f50c222a3c2dc8aab09121d9c36181850eda2a946e5808e891300c404c809b152a2a8424486bf8c4a) (ReplayFast.packedGroup 6 0x34e1368aa301a600e454f8073000a0044549830b00d227d41479223001a01341928a95063e2a74020844d0632397c350809b001e3754550827309fe3f8417e431f864a2a5405080d300722a7c039800500222a4c185806913ea488c032804d07a20c7c702809b154213fc07b83291556004454991ef11350c7e01c8a9f063e10a403489f500ca0014911801115260c2c01c8a9f09fe2a841478505154e400c729432584da2a8c0698039153e00140088a93061601a44fa828f2446019404c8e051c320c6454e83d1063e406c6db8aaa863f01a44fa800500222a4c147826d1546386418c8a9d00722a7c219845f064d0c66020844d1edd09b60698039153e01cc002801115260c2c03489f52446019402684f904da2aa48df80f706522a5404c83191c0a38647b8842b15390c661368039153e01cc27c804d237e03dc1978a9b040e4734546428b83fe2a3a136caa9051609b45508aab00722a7c27c80d3000a0044549830b00d227d4147922300ca013459183191f121c9490f43199536083c7828aa685172aac01c8a9f000a0044549806913ea0a3c911843308c60c9c394921e84db00e48e840d380722a7c039800500222a4c185806913ea0a3c911804d09c222a4136831f1fda2a6c7f08a9501a62a8c1458aab08562a74020807f0d422aa46ea85f91bf90a2e1458aa7000a0044549830b244601a44fa828f115209b418f8a9b00722a7c03991d4851700140088a930616488c03489f5051e22a4136831f153600e454f8073009a139c27a84ed15462aac550832f1be109b69058aab00722a7c0698aa308c63fc2069d1290073003402680d301aa00e2073c00d009a058436340d380d227d4002922300222a4c185828f0f8a034c554403982e62a2c002801115260c2c03489f5051e488c0328039155617fc279834b113638f46f587b1000e058c8d34039951600e4551800500222a4c185806913ea0a3c9118331009a2aa427e85fb088e226c5e286951c422a8455380d701ce2a546fe8dd50d42021c7b88fed153a11a43fd40e7a0a22e34312802910ca21544524039800a0044549830b00d227d41479223088213943e2868e802300e4008832d000a09b4551833100d227d4554867305521164499403980220cb4555800504da2a8c2748325152a02641958a9b060e039c038922300d227d4219828b152208ec18c8b17153e2aa401c827789b62a9a01cc06913ea0194006820f24321ec401c877f04ed0c6603489f522f60012136c011000a01a44fa826d22f60c1c1968aab064a2a5418c92230672394c19ec76f0ca10ce6183832d155601a44fa922309e62a7c22e8aa9153a1a947b8431980d227d491184330c2618545509169153a0104778428b807e0a6c16d914084db00441928a95065a2aac002922300d227d455482a904da2a446fb828b0c2618543948aa11c3245a47b88a9c84db0014008832d15562aa403489f5055201c4911800d047609b48988a9d1ee20c64354426d8476001403489f5055200441928a95065a2aac07a80e700e20034550861504da3dc454e8061006e0f4454f862f088e24c2008c00500d227d40088a9f22f60ce2008c011154601c402684f9237e03da19cc06913ea47e40088aa300e22aa4002922300d227d402691bf01ee13f4555904106331cac90f401180e20014198804d155246fc07b85b9153e004436a8dda85170c241454005952e001455442fd95360dd436342378082113476d4233863a3b32066c4411edd022e9008a8e800b022400291bf009a17e42fd8aab153e0c8c765400580d227d4002807115260a5c410400580d227d4045800501131c44549400581122aac8df806913ea013418c80cd1cee03dc54a80051bfa37543508233153e13cc069423380d227d4444806913ea021c041804111522a747c08fec819b0c648df806913ea013407a84e1019a034c54f87e50a0a13fc5518aa7154211648e78fdf0412083c11b8a8d15362a541ca8fef04662a42069c4470d1d033603489f5001a01340b980cc811346fc03489f5009a06141918aa301ee372422c84e10a0e140c2848a9f15422a9c733809b1c021db435580d31ef200fc5488daf01122a4a069c06913ea022e14b82a3152636bc548408980d227d4006804d052e2c4c0438a9b24024462034c069153e2aa48df8611151e022c54985fb0112038407180f90232046c75c8a9715460c2c272843f0f5a3c0c8ab40898116022455591bf0c222a3c036804d01a62a5c0c28323154603dc2848d2c81a72a4c034808915562aa48df806d009a0a4417e80f709fa034c55142fd95520a440348a9f0bf602245558611151e0ca41978a95153637f46b78846853b01546a9408b8112452a034c089155601a40458a930a522002045caa901122aac7118a9706160a4404587850e560cf2045caa901122aac7118a9700d2046c55192230116247213bc03701170f441ea8a9d1542112c5a5406981122aac28391bf00da013407b8611151e0224555832f153608041948a950132388c54b8aa9065a2a4c1488069060e488c0458aa3108e1c943d884e315420f5448e4089955202242fb8a9f0bf22a4c13b80e10a52376a13bcaa9011217dc54f808b154617e45498611151e307c13b428b85b60ce213bc08d1fa61c0a044caa9011209dc5518d471e962a9414e8a9305fa))) (q (q (ReplayFast.packedGroup 6 0x13f47a3416d81f600ec03f86a10d9e1d8c04a8065041a13c43f3855d1bbe00540b6827108491f7e2cc867f0c4d1f161fe90548dab1b5455a8ab28f5b09bc0b183788843058c210477f981e2e8c0c08a428eab31d41c58c828ea3120c0f386168e5318d469f47258c6617c2387c3550fc51c36272850e8d6f011c1f486b701610cb6035832c853f15946524287853e0a1a385c6670d0106460c88ee48e0f063486c47038baa19f2374c1c3039208742cc46e794da129c5354699956e2ef234ac6950d3224e236ac0a5156a2e541708baa808b00ec0228047146d1b1e010803102b11a9601a901d2376104234cc9290d2a0f7c4964695924e24a2347c1110185128626f85a50942135a328c11715ed18466a5860f08e50a8e15185df010a413c1f6460f89ee12622f0c1291fb90a2618b82891dd516e62768fe48a5307d402b81f28a47026c6e844db8c7a461a091c2590245136609881c4892304c410881c48913044402b80be884304e41bf81a120f22f5220fc0ad05720e961378ae8853f280c14a829e869726e46d189ec850f280c14f8293050e28f219cc63520c90cb685484f30d310c9e31e8abc864b00c400f826285fb053c17e431f8c7a0d2433a43198cb23c3a188c3e50bc10c2e321830485fb095c1b5428b89ee12ec24e4277814614047f94275922604e44bc42738ada15c44e5426d84223a2211fc8e70aca23a210dc21d18c106be5b0804d035e2ca40ca8a16835f06240bf8a0c833b0d241e041978c7a190c2914183830628b20c9c3530496464c15c883903a60d820c5c54906d5059e1fd8d1c824719042f840e78d92050a06ec5ab1ffd035e2bf854c81a716ac2a68469230903461ec824316f9033611581e302ee04d2045c01f0292407a044c637059218b203cc1551c760daa034c4911e4d01360c9818b033e065a01cc32f1fed00460898059018234fc705400f80da11b4853400d8212183a004c0511e71001e2738101094e16140d686eb0dce1dd43598485001202c2002c05b1c1d000e0038089001e000c006804d062e0c4454d8a95000a2a341ca8ffb204a36a2002c8a9151600e454c8003000a03746cb8aa3002201a44fa800f151e060407c8f091ace1a9c10d80868073000c18b8a9b061642f2008c00501c6038406d910b0006004454d830d00f22a5a007c005023a001e54b800306122a5418582831525000e0028003001e001c8e98fea801f003c54b806913ea0a3c01c8a92800f000c034800f000a048c0038aa1151e034454f88a9151603844fa808b1526358c28e81af033a2aaa003c8a9151601a427784ed000d022e00280e123be22a4545806913ea06040078a97000a03e414184888073003c54b806913ea059c585400f800603544548a8b000a03e407180e101b601a44fa8121023a2a8c547800f03022a4c3868a9907722a6c4488b78801f034454f806913ea139c13b40079556035c5534003801e000c5498007002301a44fa8db12425001e00788a9151601a44fa800711522a2c045828b000a022c4548a8b040a2a340078003152600e40088a9701f201a44fa800d019a2a548ff91f2819b08b47fd408b801e000c5498039000a03e403489f500ca09b46ef4039801a013404c809b012e2a545508a8d047e0e547e68bf71b5218dc2ca86808007003c03489f511522a2c0018007830e2a640c0903c800700e400280f901162a5c3528039000a03e403489f500fe03340018006819b00144548a8b03fe2a3c7f5820d154e03e403489f521d6021c54e91e508ae2a7c4368aa4800f022c54b803911522a2c00280f901c601a44fa80650f6238146ef90750d423874003808704ea10cc20c842f153d022e00788a91516001407c806913ea047454781ff23ed00464548a8b000a047454781ff02422a8c07c80e300d227d403287b11bbe1a84020808700222a742208aa51f022a7a01cc00501c6038406d8890801f22a4545800501f201a44fa8a9b0416003c54b811d151e060404580391525022e4548a8b00d227d4002800f152e04745478daf1522378403cc06913ea36bc909400f80d227d48bd800501f201a44fa806511522a2c54d820b001e381470e86d30f621bdc35080e301162a740738a9306ea2de476380d300f2033476f8a9e81cf01a44fa80e704db00fc1d24167847600140708dda81cf22a45458a9b041601a44fa8065000a03e400787b10d420384006804d1bbe48045478feb2012039c548408b80d227d4020808a801f2a6c4548a8b000a038406e800d0132026c001800f152a2a840b38a91047a44c454e826d01161a846ea827320122a4a139c37504e509b600280e100d227d414792108117001407c806913ea0034026831900fe3fac045416791522a2c54d806913ea0a6c7838a9306ea206a073c06913ea0a6c00280f90436020a069c8a91516082c00280f900d227d4032800d009a2a8c7f58121151e2a5c72a84d9151a47ac5cb40399bae2de2008c4570336021a002c00d009a00e454f80d3000a14143748aa6800b034c01c8a9f00e60044549800500d227d402688a91516082c54d8fe1152a059c0738acc82cf00e454f806913ea00140088a93051e034c4548a8b04162a6c02680731fc22a5413686a11baa39f40b388c284db09b45518039153e01a44fa800500222a4c14792230632021c54e84331dad) (ReplayFast.packedGroup 6 0x4262640c01b22ed0d0600d834098f3006c86f4c658036438a630c01b1bdd317e00d914698b3006c7d44c51803632020dbc01b036d313e00d8e0e9857006c85a4c2980363c6a288c01b0a2121ae00d886a95ef006c57b4bfd803639da5fbc01b1fe92de600d8fe090ef006c43b434380360d0a592c01b1f0d2c4600d8f74959b006c78a4aab80363c624fdc01b1d2d229e00d8d8a9143006c6a040f7803603da01bc01b006d226632a8f9c912b1f04300402987ca32946288028910718245e448118b4a3c321c6c9b9102218ec6ce838c9053195419c4811935a20a4441840b137219543188be90aee225444c89a71022254c48180ad162122665d280c3022619c244ac65521e9220e1c689b9111620a64c989b3135e26dc441897f0a56175c414488b8b4e3efa441c9a7053e26ba43cc6471c3d21865ee8b2a871b26b44d88993071a2182439c23d14f10e361c68f171371218648186ef11b5215e41c8fb11f21212e32a866c90872e045bc87bc871b269c4c989b1136626b41f2852d136a25fc2ea83550c0e46aa139c5d7090614b41f28273194a33143c6838d18c920d631886550c4d0c4618883551b85209e062885b00b21c92408c9ad19ae26ca402c01b226600da310c6210d151f462d28eac8dcf2b34555461b8c6244520fcd0d503f1053e00d814f2155186637389fa81df0f2c1f440ed84b24382075c259060901ce6ca90fc80e3058c34c406f9f7e00b2031c15906d5009e09d8b248037006c42588050702209a012c5d520c1006e03188990036229c01285d52201009600d88a71132220c40280ed00e201bc01380251d923efc41a82d111422ab442b82b91096058c8818ba0803715ec00d406d8c122182014c6092099006e44c806300e601b4453802901d6006c5fe847708f221cc1ec850b10221f4430d878d0ef212cc256884b10f2229c07786470caa22842ec86190566220c878852b198a0d5455688568c3701cc036847707b2186c43c481190f21e3c30dc88321e2360a077c47d21ea07bc41a88a1015a120c40890311115006e01488a700c601cc03684790a2e006a075c63b0c72006a014c8a71132018c077807300e201b40148bf70a16145c439861b01d619fc31e863120ae199441a88a1193e11dc24183d911163ecc2cf8137034a3e3440891391085186e039806d0c3503ae44c88950baa1a04012c88301d600942d585a3102207144458d7b0b6614bc42b8b9b10952fde5fb80629763168c2a84b5d97622d72613cebd06f130963208f42983f054c5dc430b81760c2a60dcc7f052e33825fdc0c901012fde039806d08f12f5e3c685d520292f4e0a99184978f31642ff8c5e86e30dc41b78ba896272c4c64c4bc58536291a0c9c7b30f7a1d0c391873703252f0e2dd859a8c0f181c5e189e90c1a26d25e1c60b0c1226ca303c935128a181c4a34bbd98f20a4c5294bbb88fa34e25dcc5ab0aa52eae5c8827e972f398c1bc4b91847617b25c6c4a70de12e1e04f8bfa96f31c8c59f4b6f815a000a5b0c1f1005a36a25a3c4391a412cce68d8d27086a34c2598c4ab008e10d41e5874f234a0faa55dc4f30845194e274830f0ca505be2ae816e84e7120c614423f84e608fa55bc06b09e6380a1f6c53900960fb234ccab70d322aec2558bc689a313447bf408381062a4401e800296530b2474c4b238a06441244fc0a1113d2c7606f80f30a4d2c5e2618a6a96270dcc5dc4b0b80aa104a328c215022e19441174afd815a2b0234dc4e9184919460d2865100da045c2d38b0b238a028c01c86290c6e1a6c0348afc8ca3169c3288b0b892a167a57ece31203d2ba610f821307852b9e6c383c080ff00f4081818d00fd2b4e04c83091c092b3e0908526959b15b446d4abd953639e48904ab58c8217ac20a886a95670f946638310955723a42b989ae944f29ac24d8157144d1d4629781a90ea11e2e30385d51955157e2b5852f0b66157a377c2270ae21bba2c5c21d038d075e3a287490f161bcc3d38d9f03ae170c2c54aa981f62cca553caa7233604ec09c896c954f239c45b813f11a109d613a88f2954b2d1c5178b90862f0c5c1898c749427284c1b04aa39a5234bc58e8a831043129c60a46e98dd2167a3f8c11f0fe11ca639488208e0f07f4383448f891e4592550c0ff22e506660828198953f13a48954a9d8c62306a516c0311459285e0788a16941b0a3c5064a9b89d64162498c463126109c609082708ca301b43284a9989ca2eea54bc2ef18551b7e2d486de952b03ec8b54a938692453a548c03b189d2a3e0bf9126951b15548924a8b839e447253cc631222529ce31e8c2694d7168c2cc448983d2122250ac46f142912460ef8490949718cc2f541cb8432072a51ec115234528e631e90c08acf049c2b3471780d61c5a51bc631216128b600f8d64942f0ecc81c4a0d86622f5a501c105178527d62de8d7092730f442a8493189f23962496c1111efd24a622e8ef2924f0444567421b8b2e086a008c2f50021246e16e9178881f016c1e984c1081d22a62cb8d6091230ca43128f949113118c779486f887242a2432c20f170d20ce1958280904b0f446ec48238c7a3d0a410d1c30059206e1a68639232d11ee23d8edf08f11fee0d2859e8feb190c34047f38baa18023f8c4fd00711fbe1f28ca5202a1e323f0c3d320ad075e09f81d684e3)) (q (ReplayFast.packedGroup 6 0x284c1b44ed182c62502766c16313153b2e4e58163130533be49d8483128526b65f489af120626b446d897f044e0e3c09d8cee83472fa44a589b911e6244c4ef89d500fa089c09d81a3071d3b1e15c89569d7b14344e44d058646198a300c39f2026180267eccf7192617ec6824ceb9ad62fc2530ccfd14c2114c6754e7b9cf60db2559c5d5156539c672283d30b3d38867d98e71176125ee713897a8a7f19dc29f4a678bb214b47104a5f8c8240c2526ca5f14ce18545264eb984a20daa759c5d723553a9e3e285ae9bb3376445091ba9c8b39142cd41238802048a74cc05d15dd3a5e1248d08922f058c48b4d619cca0d9c1b4887104ba269a261cd6109851eb61aa87ac9d1336c414183969d0f2f440bb914d22ba084c5bd8a85031a30c249cc939085935c607d8e86837b00ac0de43918c760e42516c3b11ae1246e07d891a86bb0dfc1ae448f8b4a123a144c033145907ae0f5854502b500fe01f82889bbf01946ef40cd83d603323e5c0650f950a8e01f82a28a4701ac291400f80aa003a34dc30f0d35317e1ce8c5e9d0f011c7954567807a159a352c0210d4917860ca85e09cfb04248f040078412001a52dc11114b532068418c80985730ac1b34e7b80be3c4a73cd14d06d122ae6cf849b01e6057c4554e7780be104a73ac52b179139c61fd857e9ccf090c1b28eb30bcd0e166698d01070a32ca732c2551a5906d606f81b49cc70d548c84e5585ea3f2a729d0e50789392e61481bc9c7b100480543438a3a14541a14de187320e5c0d9912d01ed0d0e8df834318f237820dec39707320b0c0de80f6868718f48df834318b219ba71dc5150cb619ca71ac5bd14d538be06f83b504560c9c1e2821d0cce1a2a711c3c1078608ac4534e21890630f270fc86b20a9387664d916908ed137e31d85170b520fec3ea84df22b23cf2031c0350066008c13180629c37054c1b44e1585222cfa709c14f06d1383e12a88a1029e06c2432c4f510c92e3e1b38369064a2e3a61ec3551879380e31d91869b830d2466b42ff9b820bfa2a0c13f0a8137fe08883009bfb054c2a64df78c863b726f8c11519b52be615c80ad15f137be31f8d9c9bd7056c0014de9870e36ea6f0c22b1f3d04be0978e489bb30fdc7614dd7a2a23d3432f84989bab354c08d80e3238d03ae32080ea9ba303c406f834e9b9314446e484749b97038407a85248dbb401c36e852490030a0c400862894133f44504481f9bb6200440f4dc9a2b2135a6e3c8a50985370666d83009b7f0b4418e80e1215936ee8258db9a37e43d418f87f10339146e28d851301ed36de01a802304c5368e27e86690a3a2e1c1e248ab8b3614046cf41b58456169c0da88aa9b3f168c6c6c6e90262167a6c5c0e31aa534be11681f299d3145428e80f6987330e423a4c219fa20e625f3c4791842354a509c15514252f0e33f866e95e7088c07b4a2582620722509c14d006d282609787fe936714ac09f8a130a79269e098815890f30acc549458f86aa0ae42c747e18c623b721c6c5b3173503765908be70b1101be06e87e113720ec41c68d7b12a640b44d3806f120602b44da8aad11b63f444bf8283126a181c113826f14121a3c57947e193720e346c680dc8f3f0d6c39987cf10f243d21c8c34d0f3d037606e89030722254c4c989b313720e3481689a70fc225a46978a25136e2f0c4bf4a2586a602b42eb82b905ca1d1c38e83930f9206940d4861d136211f45124bc3932618c48c389b1136a26bc41cc5d50b6614bc5cd47e181ba240c4c9838d11b6362c4bf89b103522dcc4d740dd8722254c4c989b313720e342d58f43205a3efc4d389b719d225a4697897f05721d1c2d583550726069441c89b11786167c3f080dc9073175c5908e730f991d1e2eb87450e8e1edc39087cf0bca20e4254861c8723264c4d989b9071a136c41189b1205a25fc4d389b50baa0e443d389b7090626bc1aa90888f4f3e7c32a8ea11ab638fa1c8c9931362240c0d4839f07221d243d389b11c6a26ba6cbc2e505662ab26c6c3b11f3e208c8168d6b1cb20c7a3fdc47d0ff5362e2d1857f1f663a9c0a686e8987b0ae460b41e7835214bc0f3458f890614bc0d48c3d0b1d35de411806f8b5601ba67cc57f1f65079e0f38b2099d3054c2bf8fd88843089c2b68420960b06a483b4b03854e0c0255ec21302ed27fe2c28abc93fb1a6430c818719f227f425384a5160527f667484ab1609186630c89ff094a12ac4fe4cf9960e33e42548cea9ae300bc63c4d6f830207fc0208e1a9ad3198c34541f983f207da6b2ca85030e2f42697cd2f12d135061a58d009a5f092c4a9416f841a049c0b74d2181e6198a1c6c38d137234bc690918d070e3e3a690c38d137234bc69083b107360e1c8c58f8f1ad6229a697cd2107622ab41cc8d4101e231541088ea11f3e34ba6a0c3b107322ab41cd8d41069a0d244538c591a52350e2dd868a9a830f1430d822f023e038418f8d2f9f2a0b44696c6c706d534a60e284d9064a0daa690c3b119ae0d240168d1d906a3a8410d8d7a99af3d741d8839b078a3d5c1158c59201e1a2c27d8a9d2361331e5a78598913f044c061401b8036227a5c3c01b170d2ad600d8ab48fe3006c3f84277803609da655c01b1b190c6600d8318994b006c6f840058036001264fc01b2261061600d81848073006c01c4c998036) (q (ReplayFast.packedGroup 6 0xa0c659892306ea2af45e844cd809a34b45f4857d005630041a5829b1cf632a40378d1b11820f8c46342a58afa01345f4802b18020d2c5428d2d05360224135c2a5119902268a68bd103022332031cc870882322a026c02b009a0224744857d17d205641b280631b260eec1df826b14963a7c026808902b215f439382111d060dec4d642a5996e2a12135c34b152e32cc5428bd116f62c7c6708d0f150e03fc135415986d201740ac81311af50226026802b0afa2fa4152836500c62cb446c84cd1ac602245258ed903dd02265f4857d069622dc6188b7b03aa2c7c02c8a971e4e022406244cd80560134152857d06ca2fa40318b2d099a1f644518a3d00c22ca40b2863311461f6434084c716d513362be83b9072e08cc09087d911b10a967c7804c80c74524610404d80560134152825504b2018c15582ce854b0a945f4804d077e0d942be834b150a33845bd8a87119a0a3c65982ab20110a96026802b054a03b412a8633065e2b9c031432f823a4372152cbe90afa0d2c6808a8519522334152829319c236bc659404d805601341b2832f04aa096403190cd1b0e0f12031ca4b0c66018a197cbe90afa0d2c0378a8518622dec54388b703aa2c7c02c8a97065e18b4793863701890cbe6b1840f1145013602683c70056292c3198fef00c73d3455c8886809b15f473c818317d20d2c54283c71a020d647f78daf03460a4c659402b8056013433c836a809b00ac696804d065e018c1b3836b1b2622ec15582d080c70cbc015804d107e018c31c8fbb099a17ca031c04d005634b419788bd107e1c045f4857d00c601ba433c915122e22e241fc04d005634b4197883f117a1f7443348bd8556376a41fca93054e43d2197c02b0afa2fa4696804d065e20fc1b3836b117621c428d8131078a1c040ac839500ae2b8c48f48bb863e29cc0ec8ec8907f01340158d2d065e2fa42be8a3905aa22ec037807d10ce018e03186750c76102c34a882c80c7013401588bb107e102c0318f0c907f15f45f488bb107d219e015804d069a219a45dc02b0fba0132433cd2d05aa2fa42be806f00fa157c3ec8e9f0fb2358c41686950c76135c336920d017920b668d8d1708b229ba2afcf21105a0a64451407da1a618344cf89eb12ba23b415c807d14a1146e1a283b905a20e5a197c27d1bba0f1212bc257208a28ec1478c5284af31fc5e28c3e811f232445e88c3119622ec46285d906aa157a031c4c721d20daa015c08f009a00ac12b8579065e0efc28d86731f76018c80d885d8fb201ba28dc02b04ae013428d90550056095c2bc8be9009a146c41fc2990fd3228c037451b80c20594266cbeb1d06131c82f436f842a3a0a197c257009a13341978e79005615e45f4804d0cea19b41de8daf06de3fc43ec897e865f095c026832f099b18e45c7432f8056095c3408e8320be131c7618b8e84af00ac0268349063e094412b832f1d910e161c2828f16b90e165a9817b174d0cbe3bb811f1d0635ac15590db0a42084416b87270fd100ae026802b10ba1f6c2be8be9107e0f148a48db1165a0cbc1c28fbb0ce6018c80d8a3e870b0134015885d0fb615f45f4883f078a36c48a48b2d065e0a6446d88a300c2059431c86850cdd0cbe1e2831f04b2094412b863d1d9243d419784fd070a42fc18084cd19950e1631e83af1852146c08a8384907f2fa42be883f0046018412e842d80de10b4451483f907e21745f4857d06f600ac4338b2d02ea05dc01980f3085226b63ec89ac90cf20fc02683490afa2fa443386390cda3fc451f483f90ba013479082990cd20ee41a6857d17d20dec41f88a3135920fe26390af0d150e1641f840b070921761b4802b809a0d9402e916f1cf2412c5c78159006604c401583c30af2060c5f5842d10ba28fe3ec88da90bb0d34555885d0b4216bc2898a2c90cf0594431c607116201ba429cf210cd2217451f8853106e0a5c526485d896e435a429ca3f16d9213e5db8a46905b131c205480b90ce2174427882d1016214c4314bb7993a11346564373986e2bb416f8c7486df325c1b78ce317650dbe1b9836f176d325e7e38c9685372a1463890d3053609f4670404d809a27ca65bca8716f532a673c8d651a0105960b28410977b36bc6d883c096d7103428f83d10fb12a1e0bd8e869167185469a48b1950a346c451844d053234c2457c033004605623ffc44d1dea34c21c2c7ff16d622bc45983df11610aae07080f1045d068e1558d0081d3147c0748dd8809b068c1bd804d06cd0aae5e88cb306e60e12026c1a306f615f45f48e79150e03b412e8d611e1243244798183009a35940ac803317d215f46b58ceb129610a415587d914a2254c15c8992950f068c1bd8a8711e6068c1bd8e7917d215f41a58d6495130ba48174a7da2e208ba51fca8914fa0a5451f4a8985560a4c5de8cb70c2a32a2543d1b5202129ee01e803b000529165288a870c2a29ea51fca3f14890db602f806106d929f653e8a530c2a2a223edc39d0fb529963228ec509ad01c64668941124601c449d4a618d0e0f1252eca6114ca11642258a5c94cb29942268cec8ae73ba42b5c5730ad623a2074c0db01d2149a784c679011e0db2783c4070a3d18fe31f8edc9dd315fc7744f038cf2023c1b54ef189923b72774c8f313be26444f8894b02c6182c7434edb81ea038c6b590169daf) (ReplayFast.packedGroup 6 0x3c465e43f596ca0fd2047c08f0c3205ec34c457d87e2284a09dc901132e04ec46a4573877223ca044c0890cf2284226ac5a91d5913267e8903f0b3511ce4cf82b912b910fe0b1803e885b274c76389988823046c292440b8c4a0b521fcc40b1a220fe468c843d1a29102e5998b471a2e10fc68943f9889210dc69143f7892e0f5a1facb0d1a1a342c4108a68877326440b189de875f18c451b862683cf23c445b88e911d6235c47688e303ce233a135c26b13be15b4479436d892e367a1a5c43108e50a962be89fd02c626f214dc3e513a90a661d78398852b244c4ea89e7134a1bbc479427393aa27b44d289e704e627ca135c91313be23cc4c889a5160a279a0c1cd2b1166334a0b2ccef12910226552818d165d01f6044807d08b6113c22a8a6c82b30ec485f40e984de22d2047d0e716d22d9a044c07d011211442248a80811329c422b8d1880d33c0c2bf80690056023c07485ad02ca02241fb906718550226047808900c200ac07481651c3605620b2c08906ca00ac074808f2386418c03081650b5a1532044c0e92376023c044836d00563e9c0748159882201bc1e887d9099234fa044c0e9237600ac7d38be9011e1a94074806906960a6c1358a85229a022461883bf03d20c2c1fa40e9811e01a428f8e9f1fc5023e015808f183e2fa40748069137103a6034807d11463bd401980e8811f00ac60f8be9011e060c0158159183e2fa42d687f500d20d2c6db82a500dd060e0348b1d02b200ac60f8be91a7e133c2d687f500de05dc45184f9159e0d2c1fa41598056307c5f480690a3e023e037807d905a01f4225844d150901f653f84531a6101a62bf80691d3e00ac03e8dfd17d601a4786840a80fb01a4015867f0b56169c2d6901d081601f412c83491526300c66b8a1721ee0b5a03ec02b0b5601a42d6840b1b0240742d3867f0abe05d40ac836d189e01f45de88351b7e00b40478fbb0cda0d3432d8c791c45023e0cf834d0cd242bc34583bd0306236c047885311e1067e5e183c70fe20f020acc02b0b5601a42d68d8102ea40745f485a700fa0d9464f883502b22cb446d87d91d76417c5b041598b5a19fc1df815880fb00ac2d580690b5a1f7420540698afe0ee403e80690056067c5e98be90d0218ec6dd8beb00de0a644168a5d177a36dc34a884f052a0a921dcc02b00d22f4c5f48beb0fd1067e015806917d601f41b28bb917d23b246db842c80fb00ac7d380691f7e2fac764868100de2fa4451863b005a0a644168695033e19cc868871100f9067e69e907300f901a601585ab0af24154034418b87721a2a0acc22d215901a601585ab17d2218a015cf030afe062c034836500561534034818b06ca00ac0cf81590fb619fc2d4841b09aa0fe412c88a10c6a216c2b987d90cea0efc46d8b2d1412240a2b9c02b033e01a40c5815906ca3ecc2d484d50cfe0fe43ed88a104b2095482f860f02ee04d40e388351b7e2ab226aceef09aa43d418f834909fa28f486d8e591d6e3e7a0c5c02b00d221d40ba819f02b21f6c2bf841b205a15cc0c5854d17d63b24509885b07a22174790860707e9062e015818b033d19e65178a208c6b3bd480d866c8ae740b4777836b0a922faa25ec8cd1da2248a1facb1f19c231c45428bd105c22e2c43343759d3e1f62152cd1b11461ffc542425198f2394a0acc573137101a6784836704a200ac0348fbf097a067a034c2510056067c152855f07ea01841ba84d5069636dc577863500d218b40ac841b00de35145a08a848c5f135c4c089fd11a5018e0318a428afb1a64482899512aa26fc15c81a9170915ae47889fd138d157e1ce802e899b0b4416a80e101e203d462f44c79c163892128c25106cd0dbe467895b129e25444ac8b0511f509461b7802b205a09440cf84d517d612f62a48368833f00ac2bf819e86df15fc015825106b2067c0308e9f06de095465f83f90a3e3b5c3ec8a29073a202a1b7c41b0c0e0c940378d4115de3a445428cb30fb20a4c58e817306dd067e6c2819e883715ac37341a3834634021fac25507f23b5a1bac5471ea50946128836686df35040d1cd650345094612882a5069218f4825819d042a0aac6b5822f164a047c1808eb70ce10a961288259005615fc0cf8e9f00de1f6428f86430549067e303819e854b16a41fa8ff91dad067e037856b1161062628688e0830f061c64681891745061e0cf8187174d09f67758e5f01f62c1a126cb9317420b7c55841599ac6406c317404d809a17e42fd8cf6809b321c2fb8c92807f2f3c5e084ab158100ae781802b009a186c026815906ce1f6c5f4857d1a5a00ac6008631069a09f41dc824d0cda3fc418c86070fb207ec542829b18e2349c6988cb31a1e24ac40e892f083600fa126cbe90afa0a920acc02b009a3efc318824d02b20efc2be8be9178619d432b82991cb2131c52587e882b30934015804d0c62056433a836f078105661268159009a36e40158fbf0c623fbc314857d1fe219a43ec84bc849b00ac0268fbf049a2f0c34283c4849b00ac0268349068a09341dc865506e912f60378a4b218a12f485c43758c6219b41ba839913f63a821bacbe90afa3da48a882a58abe01ba126c04d00561954026802b0c6218a47c78fee809b00ac1ac804d1a5a15f45f48c0106962a1414d8c71054a30c426683bb077e343c670824d19a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c1268069065609041b68811075e0eec2b1823f21de0fc445543bba3120d948a681370ce21b1c2bd82d507760efc264895712aa257c4ac896107ca182461a44c9848e132462582b90a9119c68c48365229a0dec09b8699115611f401a82d507760efc338894f12be254447d8959119e0d54137822702c60de40d0869d0e7919c612385490bae132415c861d18661f343e987b70e4638545c044c9934225f446b84c91335152648889dd131e23c44e380ad02c62aba1dfc9e913b2262c476847304de058c5d043bb897a252449d891f124a23e446686d5015a0ae411383bf15a10ebe3189187115e1b1c2bd8e77075e145428e84311cb611da1b6c06906ca0db481685170af608fc1b783bb091a091c63585c50ba231bc606848f9ad63562246c72713c2267c0d4890c8777231446643af8caa19c21b6c37b06da22bc363823f075e1eb21b6c06906f60db40f3885b01121eb47ed856d13b6277459587930f650db67df85450c6219547df86270c52152450b82cf006a12643088e2915390a161dd8d6b1ab21a2a120c027049a0d94195914d22fe09042bd823f17a212f46598c7121a60a147148ce084830db4013824d06ca223c24787d102be12342188d9d065601a43ed83fb0d32284c25c84751c6238a41e2826904810db6126802706ca0cac03487db10d60db4457857b1cee2dfc0288dd486db1a648c386450fb20db2195c71105020cac0e1488fa2fe453451288d490d7009c512824d22fe453446a4701877e0aac14087008dd3091c374882c8ef7242c05689be8e4b3ef459046e99656403213fc4bd1276247c57e88f8849b009c1b2824d0fba1b1c11f857b229a09fc2c7c2d50b1d057e0af8a1d118d163e45989a484ff0d94600424d804e0d94034914d0c7e38f420091890e4a252c3f488ab006a09fc16a89f11322258c2b9824c8993058c126c26f04990226044891e88230a0c53c41359282159449f40899286252447c8941124624942c7893a804f0da4013836b026a2044044881500d215ec0bb8db718462dfc74580531c76354c218851d08e109767b48fef0766070a0bbc0691036095412e8def0c722fac6a990350af631e423d81771c3a0d3c07885bd0d16368c2d0434f98b2229c5e141778caa232a09ac02706d6022409a832522fe05d409dc57b047e0d3a09ac815004e0dac04480691bde15ec0bb813522b204ec14ac47108ee13dc208413b87e645a424d80e317cd04d640a802706d602240bb89f30ffe432411f857b026a23cc09d85eb164e19fc52285991d1a3a2c530413b8d0a0a547c98d6b078904d640a802706d602242bd823f02ee1ffc03489f3219209541f985e910d61a0409a8a2b09621a2c1dd88f3111e2d64459813a8963247414a80e309fa2f9a1a7c57317a10a5633186851a0a070e15583c482ef0dac12a88cb0c66198434286811ed23d3424b8595114204d40bb80df0426062e1a783c4811301a42d18fb31762461c45e84c907b2100423683fb064a1ba40448fbf20ae39c407981c2811311f4604917f03160224479418b99ce0efc0c58e670f761dec4e489630962244a0c5c90d128a25744e180ad13ed009e1b4836b06f6090c604806911860a5446c83251b6e05d4460857b047e21cc28b8a791192009c47088a307b20d2c0c548e1847e2384473418b8c76062a451cacb1afe1e244cf8d95114523864cc898313962c144834027804e23aa464c8c911e121ce6db88730f5912864f786091291062e25084d715f6196c280818a8697373c02c834b017923660348ea717d50a56461829491ab26944f389130ae606a45c44821904223b2013c9cd1286261c4f189d7121609bc0b18026919745447b48fef1b0e03843458d490789230e1b4806906d630241bd88c304d640b487f83251b6e072424f87ad03ce3eb42b6894113b62614484899b10d209bc0d48bee8f5b0dbc0f3885b118a23243c987b31656276c4d0890f131a2c144f147938e721e4c4c389e3133a1eb44eb47938f921e4c4658b2113022cf44de48cb92fa2cf44cd48c9934627744c78911160a27923ffd149207e1ffa463c0f101e60ed46b448c59286250449188f9160a2492461c36b118229e413548c1942e3da206bc5510802035a439c873075d22f672e8db691770edc51a48b9967a25f245ac39909b203cc62a8d689167258c2b989f305722eba458c90f13b643f44f148a3921a278487e89d8910f241c7e1890890cf423423d48639342243c4ed89e3131a27142c7895e90bb276c4e8829f13890a6e14d89c888e711cc4f5485b938627ac4cf890d131627844ae858f13b118b631686270cc23da2429c6c70cf1213e1f285d52175208641088d2907f25f44c5894f130e2c844c7482191ae0d54410482d8bca2df42ea89ee9043238c47788e911ce20762ea852b1c21202e4c089bd16e626fa34ac8350d2a29e23ffc1770d1603c469047f19d9a27623f4c9f3139226444ef89631226279c2c789a484e7272413989de8fb3188c120472793c227644768b7313151bbe2018bb08dcf16f485b44938926197c313434b81c60d2a352ca01157e05ec00143af8c6219541d786718ce2433453c460f9b0e1a2a1d7c60f075d0db61b68a128d33168c0a98d8c8d2b18c432a861b0cda433401a860e8c4318841cb467990e2186426c46358c76145c1fd91348c33) (ReplayFast.packedGroup 6 0x252c7d38eb913da090c60482f71cda00dc00785e7140e27dc09287bd00861c4c0a286c90d6202bc03d80ff056107e601280890c6e3d0c0768069102a079c8bf80eb134a07e44e28981137e26ec4e188e30baa0d54137852d070219f434f916306f107e6012808901da01a440a81e722fe279c0fc89ed07ca27c431b8f43209a1eec3c7823f159507e601280890c6e3d0c034881503ce27520d8c9830ac20dba075c923124a24ec49f8943128a0a944a34089804a06c40fc83110112247c4aa895712b6258489b895d0a5a2f24304895e81130c440fc8025036203ac120838d075e0f9c04489c50c12270a044c483071e262c4f48089139d0f9e4f0860913c50ebe25089ea871b0e341d789c5130226fc4dd89c313822cac1ddc3550a5a370a1d7c38d057200ac241838f131627a44e783550bb214b460b438f8e4a1ba2015c02b13c10e3647889c713a627ac4f290cf1e650c46012802f036207e40a4899112c626944f389f313aa27c453389c883f3009401781b100d20c4433f81f9029219542bd86270c52285c1678021006a095424c8d8b0c2107e601281b103f201a45258c0107e623046eb4311804a06c43408fbf0c6607e64c8894b22fe07e41aa89e713da0c444aa8957226e213c4af431186aa091c4ea852d139230bc1f291ad0ad107e64ca88d7133226744cf8951166e3cca045cfd1011605d20d8c1530b560c0c0d881f90622037c6d48d2e86230c4406043478b5a01a40a983fb0aa10c9602c8e54862301647d341b1864a21d20a4c06910362fac31c90350bda3b841a783af018208ac0a481b08607054c2d580d6854b17542968310853709bc3048e6b165509762d883e684b326ec2b888e284ab39dc611836a81d7251c4918925129224fc4a18165123e02262ec852d187900ae2b089e513ae273414d89be804f28a4877857d1f6500960138255005601a440a80251d9218f41a480eb04ba191c11f808904b20a9442a8303130626144c6898f13020f94295860918890c0e1aa83030bae0d1c30489db13a240348304347a1f209ac3c6885c8607274c4ee89ef094214ac1814089928a0224491892520560d541d2430384de175435d42598776267a075c3490c7a01a412c881b083e03aa012c991004e00ac18189a5004a190c6ce838c804b4204012432b86aa09bc2ec870f0e7615cc1bc4303871e00ac12a80270c820964823857b047e0cac73283031b9e095c1a3841f89a217c21f3c5d90c020dda1c7c02b04aa25244a38923124a250449f88f90bb20d5429586970f120e3c466429b8aca2f22120c9a11336268c4cf8999132a14ac2b2888280570954013802b05363b2431e902d0b4620541a4825d091a191c12083bb083e0f9c4c2898d11fe263c4c0898713121d4220fc4a10c12175c48789db138a1d444f143e787760f9c13590f90f4a22c21f3c8f113ba15b446443bb934225f44d1860904d50906120892485370954013802b22fe0cac3ff894b132227c41378573175109ae2eb87b5112909760348e3f053614747cf8d490d150956013863704aa09747648f230caa0a6c13543a5928e250449f8135103a24ea14dc12300d109ae32a90f31d41097612e9081134a009c12a825d04d62644815802586aa27544f689f113be0a6c012438d891a26942b089131322277c4f385b3173617544f8436f91ce274449f8ecb0e0609bc1c0869f06f10a964e78945121a27a44ec898b11da09bc1aa838f07021fc43c4873906f109ae12c8c008483248c120894284bb009c31b918704ab009c034881503ce09aa126c799167909064a38941107223e20f3c7a70caa048e1d983b519d238fa015c123005505de4d0826f12f9057e4ab895512be25644b083e50c1205362958eb280e745642384027848201a40398027205a1f145c74089928e248c4928941127e23e44a489430bb214ac1c6402780e609040138367098e01741218bbd005e04dc044814d15de29e40af813503ce05dc304856882ef107c5c087bb0f7a1bcc3c78723110e09342e78fc303ba256405689bc82bf057c0f38177094218244e883e7138905de0bb8b810f761ef43c78723110e09341f3853d0a5626f2126c957085a33744dd41e788e6270c48689e91316257405683a482ef274c4f78ab3138d057e49d8945127e0f9c4a4414d97d605dc2d7408980e609040138367098e00bc034814d04ba0ebc6db8a791156127c0f3808902be3f6c2b68985137a266c4ee8381057209320afc24106ce01a4017802700e605341d78db704ba29e44558089091a079c439836f11920e044318981107e3ef459540738482057c5c7825502be009c09b8def21022754726853d13ce26944ef891300e61e2212ac15f04822e3c0af8241004e0d9c2638bbd054a095486483bb1295107e4ee856513a50eee4e489f312c626944f88991083e244a152c5af0d0218cc3f4425586ce095431986810c5a0eec2c8840b0c1d057e1208367005e01a40138edb0a92057c31f83fb1b6e1324218851908e9057e013824106ce152476d80690dba057c6db84311871057e1208edb0dba009c1b3854904ba4534263806908020eec0af82a50d32456423a42a5893a23cc2b582a50c5d152671891b689933b6c63c83c114fa0f0a1ddc63322a21a141e0832f07850ebe12a8e1e86db18cc5d5424d95ea3304241877a8483)) (q (ReplayFast.packedGroup 6 0x20a013c3b1155a009c81688111a3a285c4298f9506d5009e6bd8069004e01cc1b589a7115e15ec1ff805116fd01ce01383b11af62ab4034857b008a01e40398f95205e070a039c39d0fa20b2c69483fd00e501e61d880df231a08cc1e24073838a1444019834b09ad011610d8b4e804f0ec46bd8aad00d20e7426a863f07f63b742d4802702aa011407881bf116901161d884d9198e165c02283c5063a27ec53240459bc638c41558dc8804f01a41fd8ad4804b003c55683b1004a009c17882e923160f148c68e83063e0112038ca59143e082c6b64057994e0e145078a7514b2287c541816f02c235b2022c681155a0b0c16483b11af601142d78d6b0b2635a2022d1871ad6198c1424027804a003c1d8836b004e3e7c2448a72804f003c1b58aad004a0b1c16182c91af63f4414183b100d20e7401f88bb008a009c4d3823f115e015c028805f00e616ec2cb8341078a095c588807080e70ec4258868a808b003c012836b007e0d9c55682c7058635ec7e883b100d20e742bd857d230e168c17682f3198e0f142cb8b111c621c04038403f955a0b0c16483b1116900960078d7b155a009411e803f00ba0d9457789a71f1e13343199187092100fe012800f07622ab403480451d1640bc68e8f93200e11ec022800f155a00941d8902f1a3a08cc06f8f93200e3a2c673823d1af63f440d280690af601cc3198401230e16fc5a7803e80e7098c03c8d28808b003c01283b100d20f148c68e8d1ad608bc08f847b001e00946b5918d1af62ab42bd80450b7e164c03c80d715dd011600780251d1a15ec1d88aad047a0aac1688d1d231a08bc08f8ce71af63f440d28b4f0c4229ac3408543007f23cc047880a804b003c1d88aad06ce00fc68e80251a5a146c0e182d0804b003c01f87dd076201a41b58d7b073a009445d85a300e60f140228d6b055638c45c3811f08f501ee47c893b015a247a039c8a70e16350a022c00f06d6151c01f83b100d234746bd8aad078a35ac1558e31170e047c16880351e8100961d880691a3a35ec1ce84d90922009406f80f318aa37d41e2803508621a2c128870b0a8a11e201fc00f00d20dac6bd803f134e15ec457805100be2dfa01fc00f06d60ec4556803f008a19148c38a171169011603484010bdd00fe007836b02aa14dc03491891af604c41d88fd1155a10cc1ce82cb059a300401b857d22fe01cc2c18027092e0fdc2318467008a09fc01f8247129e25644aa843f119d00fe4e188ed0fe200fa022cc6d15ca318c6348045163501ce26c849101be062a015c9c313c2120c4f5402590e21864694400f8056003c815807b004a00ac78b800f06b237bc3ff917f01124324604807302a60d942bd823f0a9234046598a850526068a039cf171bde45fc6db80690b4e1a04710857b047e01cc6698cb317a2166479a86870d06349c6878d350bfe0ea2044c025001e00ac03485a70d020dac0a9857b011201ce25c84bf00e50226012802b1e2e003c6f7917f00f60dac0a9857b047e31c4850808919a6073434386831f06343c69a818303be079418d8c31163e03f435a408985a609a418e83c51eaa3e0a03dc02b0fa2003a03bc6610cbe03da015c025001e00ac03d828902ea01dc2d38ec922fe01a440a80890af608fc5e8806700d210cc2d386811d921b9c04590a11a561a1c2dd86830136343c1a08c991a6a082c67083c51b960bec6988b1f094e1a6a045d159052a0f4c12a408982a6154420183f11d7200da03dc025001e18dc8184077804a003c2d39047005700940078069036a00ac044808b051205cc069823f0482208403b83af00f6262c304898c80f70d5403d89e9201a276c84b89d080f70e04304826f0bb2048a03bc0771302260c4c5898f1cea261203bc35500ee27bc4f4900d13b605344e8407787020d5413780eb0bb2048c0af85d904de0e041aa82b90dd20abc123829b0f6601ec03b884304721ce43e4869706660ddc1bc8f91025a0e8c2914123939e27643f8852b184d03ae4e389eb13ba20744e940d38b4e07341ac815322722ec45e580d307b2100c1f8846d08be06947d38243181243241df882d0f661d0c07583af0c1226844c68e6312bd03ae1ec80eb02ee048c4a7898f0572210c1ab8cd114a6205c664412386aa09bc4af919113dd022e044802b004a003c2d38069111645fc045813b0b4e022c8bf81cd06b2054c89c8bb101a6100c1f8846d1f4e3024075899104de27c2075ccaf17522d54524810702f6051a044c02b004a003c2d38923124a247c4a28355011225241d282b902a62ec41ec8bcb034a3e9c1c982430e8a1edc4164089804a003c445894a8057009400785a70d0206d40178149060618cc14481730af608fc4a589a500560dec61580350b1d00ae4c889d513e627c44ef852b0655003e012800f238616b47568f1720c645fc1a389ed134a27544f985d71296258c4f3899107762e0a007c025011207e40768069102a003c015917f06860c7a015c81501d609040a2863d069206c401589c51302270c4e3826b0c8e048c71f868b1f3e14546ac402b805614b412e83e5047e311429d8bd713dd0976476898b13d227ac1aa83810bb2120c3f18f3b0e761f0412e41b19306273c1aa81b0828b08fc139400f85b201a40e683590a6e054c2d58f431c36208c2a888f306f645fc1ec840307e2) (ReplayFast.packedGroup 6 0x3c1a340ed93e203b40eb814d121e19044c6800f12ea06fc4e88df7230e278c0d4838f06923e5c13f8e2a837f26340768947001e25d41be890f027e44444ed40ed83ae05340df80ed12e906fe0eb814d0c8226347a18a5f13a2278c83688ee829b27c41d2826913c6075c0a681bf1046274429689e9131a22744a381770e6a1e3c6fd81e713690536487829113a209a44f181a9037e075c0078975029a38ac1cf87a713e109a60eb81bf0c6e09a48c389d084d30e944f481bf13e21f444e28537131a0d5444583a304d106fe4f883a513d227bc14889d107261f344c68355037e0e8c0eb8349131a0d541d4885516290ea64c68e37173906fe4f481d7136a0f8c6dd90f506f6191c5ce81bf210d0e4e1d2873107522632148c9f113d20a441d281d709b6278c31e8349131a0d547a1890f03520ebc715839304ff0e7c159827e875f26343a28731075305dc4a342919bee075e14889f103ae40b44e241d7874a26340eb890f12be02b447781dd82720d7411381dc85230e944e881d7121e257c4c6835113b615a41484269894627441348b1506c219ec39a85e50f1e14fa1c7c8ef0e8a1cc41ae4291871e26ca0ebc1d713d20a444f841d7931a075c4e8895f075e27bc007897506a20ea458a919515890a464c6895f075e27bc01689a10572003c4ba83a9138a18e481889e30116374c241894719ca333c1be825b052231da1d7c3a9027627c20ebc5ab03ae3efc4f841d78752271400789750b5627bc01689a1131a0d444f88beb13d2175c0eb89db212a278a1d4c5ad1e1a27c20ebc95f057225d41a885d71e6e39cc3a287cd03ae398a1d2c00f12e90e8e1248946871f09144a3438d91fe04fc4c143858b2e44ea1bbc4fb15e500860108f2e8133026478f4371976a0dc4589436f86de460a1bacef706cd0dbe1b391811dee25321b5c57f21fe15ea1b3c945230225721b2cc571c590d5e1a8826f172e36221a5c139044e36921a3c38703390d0e2ee806e84b70914754425388820caa01bc25b04a600da196c1270e110cae53d8080862323fc4a78da113010c0e7f7866e85a701a41c341e58c72079475086550a02292c336866f1f6e16f464041e58c7231340f2427f85363e7a0f2c49b114a140c34541b380d6026c2758e0482c300b416940b98606023c31d851701721f14577414f93c6261c1378942811f08f4181808f15de017402c82ff062244b431880a1029e07c47e681b3195633a432b866c829f08ac11681e4811f0c0c11e80a10622292c03083f3029e2f6c28e851505fe44b40478ce915ee058412f414f86060c44525823d0142053c0478fef04fe19ca0a7c311060618e4050823d14960fcc0308fcd0cda195c33a832510ee07c40a7825e86070c0c188c02d21910c0e18185ad1f7d0c0e11e82ff005a35dc1888a4b06050c466c08c9f10690c0e034826085ff08f41678fef21921964318866e85fb0f945028243063e43d45498a730a16191c15980a5210e3ebc25942fb84960d4c2eb81a5232639cc3a242f1919e0ae446b42ef8c12175430142cd80b237c443f9030859303fc56942c7886a1c32161c757105d0ac636787630aba13c451887e6855f12dc82e407d86ea01f2013c027215d03a607488ac8557467446742a5990e13c464742a39fa23ac4511427384e6238a12ac255129509ce139893a84af095c1e1429b9bfe0bfa14acbe9154e16040ad8b768527233c471815b154e030c5b788b683cb33a40f2428580b235ca13fc40b14a909ce1c1896a84cf3a7c2f5423b84762002063c267227a031a0f2c63103c909ae835897083bb363c0ee426993a204fc48742638aca26ca12ec13f127d095e6f683c084ab25e41c188f284a306a44b8424782ae1b7a0a8c15108064612120c5ab039637345e591848473054437741f99d7a26e20a9c2b902a6464a0f2c3190cd902e62d680b91815048e2d381b90245076e28285070d15075e3fd8f90837f090c43c41b787623e6a0dac6f303b506c62dd84950fbd068e30487f28317168c73841838b4639120bbc37d1d2d05be2d18a2682c30394707415f863621920aac4390659054e12587468247048c402414d827e075a0a4c4530545051e0078386828b15ec11f8d00827720d430d86550c620d241a2834d0cda32941da8ea113f616f46bd86948263412c0ce8d6b02222bda096c11b2159048e04f80a30b3903ae2958fc081af08845d640d380e62ec2047c40507e606da045ca1705a502261378ad8810702b46cb407987623472039c157115501c610e80f680af27644f089eb0b12270a022d08300ed009e06f8f98804b23ac24188e2801f003c1ce8069155a0ec40128d3b004e0bf416182c7193206dc0718427007e37046bd8069008a0f5c1f8857b17cd00fe27e84fb0d15009e00780250e52003c01283b11a762ab4034839d225a00b468e80270af600fc8198f93200e47b423d403f955a0ec469d80270af635ec0168069073a08b40ef8de100ee0dac3458e8d09f6219a013c06902a60c0c7d3918508062bba012c00f1af63f44556828307620094013902b1bee15ec11f8057007e12447cf4057955a0b0c81582c905b2128c0348433076235ec1ce838906d60bbc17483c5231a3a346b58d59170e071428880f918fa00cc1fa843100e2015c5518c15041e35b457f405780e21a9402b86f11c72))) (q (q (ReplayFast.packedGroup 6 0x2fdc63d81171486045402e8c8b0946129c2558c89190a454c309827f192613a41878237152a0cf43504237822e290c07c8c8d030e065411b8b4c84ff128c08d805d1916129c64484ab190a454c59c861f0d0108de06f8dcc8333017408cc5cd1915045e07c8c8d00ba322c08b810f8b9a303a07cc11b00ba322c07c8237190e01ac272810f15da066413f8c85095604646418c91058e1e0c700874f0d12013208cc117181e046463d8095022a017464580f9061a0804773427f9b7a06660878aed00ba322c11b8c8709ca046c07180e101b6290c0c68c0f17ee31ec09184a30236043c576805d1916129c64484ab190a454c06d80e301c206346078bf71d4a28cc4a5418d80ba044e2e88c8a821f046c08a810f022604445218c7b031a09fc0cc8c9084ff0174645811b046e043c0888c0f022631ec35086a90ede1cac6488a33108e320c3448c93009a194a0c6cc0f031a290a11bc11b00ba322c4368c8504fe2bb40878113046d09fe08d886d190a045402e8c8b01f212ac1648c7b023a0464521827f1cd21a0c649427f981e1e0c3c08e190d5e0ed413f42c9823621b4642805d19160cc47828467046f290c519823702674564644411b80ba322c07180df01c2323c27385c7181e045c592811d14862bb463d811b0247045402e8c8b01f2395c1d7411b8246321c06f80e101c601746458c8f0b8e303c5928aed0b823234255811a8247037c07080e300ba322c64785c7181e2c945768117148600ec08e8c7b022a0b2464483bb094612ac0998c8519260f4c7db830f0936048c50691428247322c2558c8518f60b8416e80ad186e31d4030823d024628cc33988f687770b2464480df01c2038c02e8c8b0b8e303c5928aed022e290c08e8c7b09ce0eec16c82e105ba30dc63a88911f2a324c309830f15be3b8c3c243bb81be0384071805d1916171c6078b2515da045c521811d18f6045437883c50d610b2602e8c8b0b8e303c08e8c7b01be03840718b2515da045c52184e7022a0f3c25382c9171a1ac43568e010eae44842d984848593017464584a7022a03e407082d905c20b7461b8c751f2a184c24387571cc104ce08e8c7b022e290c04a806b00ba322c273811501f2038c06f84a309560efc6428c7507a60c2424d86130266382438d8e411b3608241dd413385ba0c2403582bd1fae08c461b8c9f078a0b24104820d17da04cc5d143c59c320eba1dfc4a309562c8c1e98c8487772fb47e78ba2876b01d408a80df152a37343bf43af941a2a420e8cfd117d9045602e8c8b022a3234090c4551921045602e8c8b01c60454648844b02373e046424115886601746458063190e10d403fd0cb190901760908115023631ec5768a4300fe01745068aa880bb046c521805d075210ac0e843a99486321c19bc44719210746642811f88a63242059c45b1921017602e8c93023e303c1d186a70dfa01fc08f8c0f022a2bb407c80b3074a2d32059c0b30d461abc03f805d1926046c521811515da047c607812118f603e419b83a9075e128c1da86a30d5e3864521806508ee38746a2862518ea2b4c48d82a503a2165c5f643b58242046c519807f117d0ebe60a8a4f05b20b7461b889118e90ea66b183d50d521cac02e8c9302360454576812118f614645198b23154231d219bc6a30d5e046c521811515da048463d8c89066e321c1d4845d146632142548f6d19aa293c16c82dd0bba30dc74c8c748753322419b83a9190d0cde0598c8d0d421d8c02e8c930236290c032811515da025408f8c0f024231ec27591211cfa155419b43a980ba3fc464940b381f2048408a8aed023e303c08d805d192601fc1d183a9169a02cc2318a33117d0ea635386fd074b075411443a38406080419bcc8f03371a2464140b3990e1a9c37e807f00ba324c08d8a4300ca047c607811515da048463d80f901be02cc27582a51912086c7808bec81671a8404a8e7d19061a2464782b11b9a2e8a03fc11b023e037c134405d8236290c08a8aed0076047c60780f900fe066c647805d109a02cc040818d8efe06340978b4c8167017464384f30336323c0908c7b061e046c5218065022a2bb404a811f181e03e435080b30f6207f45f6405d80ba32340cd8c8f0397118c782419b80fe32140908c7b0236290c032811515da047c60784f504062c6470c8f711921017603f8c85024231ec187811b1486019408a8aed0076025408f8c0f01f211445f086a100ba323c27a82030f61017607c812102360454576811f181e01fc6428a43007611445f083370d461abc0cd8c7b01c202cc5f681d11ae2246c05785e1191231d416c8b4d1f2a017431185eb15dd02ce35186af0d4201fc642812118f60c3c08d8a4300ca0454576803b012a047c60780f9074639f43d88c8303fe2e8c09980b3095232242cb911b0396073448d839518e902ce05980b105ba07347fd8c74874713cc2778c87191232e428c8d62866f1aa43958c7b061e0cda1c9cbed04ae2e8a19bcc3705c2286c19b42578266392203fc42b190e13cc0908c7b061e046c5218065022a2bb401d8095023e303c07c80df07262c6470c8a0d1bbe01fc12b877e8727047c607838f83fa07fc1a3cbed05233f445d1427f90322d32134cc0f14861dfc0c682579b9a2d320ebcbdd1c4d06fe1c38256829b011433140ed81da26841d881d713e2) (ReplayFast.packedGroup 6 0x290c01d80fb01f2303c649804d09e621bc3b2876b0eda1abc3d586ab016202bc1d78a9109520b6463d89f919120ef405c905519060c5c6db864f0c2632ea08bc007191611a46428463190e0f2c64891bf0866073407c8c0f008e2bb406c8a4301f6025402e817f075e2a4463d89f9077a045c119822b19062fb418b818503be324c5a6815502f605d20bfc04715da0364521803b01f6001c645805d0d421a8c3b186af1faa02c464984a309fa149208bd1bf190e011c57680d9148603ec04a8007191603e460783bd0456320c0c282071926013418d8ab681b3001c6458f4b01f2303c06c8e311699036664680071916351c64280f9181e017409b817f1746084c6ab8bb901b216b408b8c890146329427b8dcb114e067a08bcc8d008e2bb4254825881b304dc07c8c0f191a05fc5d18d57008e3f440fb4047800e322c06c84cf01f2303c73f804681b303e4607804703d22d340f680071916017406c8a43032a00f46468931190e045c290851f09ee13f47908c891926324463d85f71405045e07c8c0f008e07a45a680d9148605ec5d18007191640fc109809d022e06141de868a822f001c64580f9181e011c0f48b4d01b2290c0ca8c8d1262321c2348c8507963244219817b174640fc15281e117da061c109803d012e04a404e8c7b146604143e58e5f1eee0c1c632804c81b303e4607804703d2001c6458bf31a8e393c2378bb9191a36ec840404781f2303c02e822f1b9e290c0328007191628f464280f9181e07ec1088217042a084c5f68c8f19062e8c04b817b169a3d142448c7b094612ec082830d19120f3427680d90b71001e00380471b9e290a023c04701f2303c02e822f000e03e4607821504262e8c0bd83c11e8a2d32023c00701f2303c0f48b4d022e011c5214187841240fc647412b9486041c340805b00ba39bc2698c37126e0be41798c7b1436457c63a4123809e048a08bcdcf000d011e0bd801d957a2e8a003c01d190a063400380f303c6290c0c38f8115da03e4607800704222fb410b8c8f190e078c2858063031a2e8c2ae8199191200746428a43030e05ec5a68547042a320c02380e5022e03cc0338101012a3244095822b19062fb436388af0732304435f86130e2e31d20f1c01d190a017414e4199894e27fa003c18d1746011c00e8c8515da03e46078007191a061c0bf8a43169a37cc648843308c206641de8c828333321c2ac91bf00ce040404a820b0b82323c6288c93009a3b4c7008aba8257324c026815e800f011c07c8c0f031a2e8c02e801d190a36f4521817b169a0ef4641820b00ce2bb4080822f039a077c7e48bed0256066464784e7000e2d5c6448c750c460c7417681608333040404a805d10da321c2728b5718ea0c7400d82771926322418d8de51fcd063607c8abd181d05e619185031d29011e02e801d190a0a74521804700bf1164648404782f20734576805d003a321414e8a43007631ec0238c3714363a6c71c8f6e808f05e40e68aed00ba0074642829d148600ec63d810100c2011c64480a307a60ebc35186af123602bc63a82d90319011e07c8c0f00be2e8c1098aed00ba0074642829d1486129c519804680bf05e40e68aed00ba0074642829d148600ec63d810102f62d3402f8c91146646fc22c8f6f0d461abc74d8fe7123602bc61b8c8918ea0b641e9818d847a384c72141799922017400e8c85053a290c63d8aed020203e4607909f02f211641d788f50d521aac39587871a92323c273850f015a0cfa0bcc43318f600746428aed012a142c07c8c0f00ba290c84f803b02f2352422f82a5045e07ec10a827d061a320a0bcca4301f2303c029cc8d030e06547588b4c80a3040458080b0808f00ec7b786a30d5e040475180b0803b017400e8433089a0244521401d95da12ac1ec850b01f2303c00e804700a60ef4028405381f2303c08b8a4300ca040404a83bd1906014c16c8f4f0d621abc70c8a9102f237b40fd8e41062e0ba4143417981f2303c16c8f4f0d5a320c08b822b068205e418b831b05da324c3408fc918a2140c0f18b4d191e322474e8bec82f3320c080809502f1014e07c8c0f022e12ac0808053039a2c0443e41798f62082c0bac207068d014e07c8c0f022e290c25581010a1e1e0c3c38e19152203e460783bd1906290c03280951bda463c0fd8dd10d860c5c143829905fd0146641809f0142028c1cd8bed18ea135c1c58850808f00745218c7b15da0f1425586b10ee61e0c3788a4f153e0b6416e8c37192631d411e889106520b4464486130f8d007657684ab008e048c00e801f00a6014461b8b4d1922177c088817518f60a34527824f0d62005c88341758956011c0ba8179190e1d7423383ef0a7232320bcc0f9181e1ac443e81cd03a609b45f641758956011c07c8c0f082e0f2c59883eb009a1d646288763191e2a642ae817182e22e8a08bc4e909ce324c6288c8e81f3017407c8a43022e2e8c0bc8e5b1699048e02e8d52823712ac35b411781f2290c08ac05d1e4a05d2088c05d012103e603a82250efe2ba403a822504d1036e3838bec80bb03e4646805d15da04440cc8c0e80bb09fc06d80e3023603840c68c0f17ee31ec08b8a4301f2323408a805d191608dc54a8c150d560b6417082dd0f0e30dc63a8ed51f2a324c312812309c6322213fc0db01c6046c070818d181e)) (q (ReplayFast.packedGroup 6 0x24a11bc09500122d34003805d024e08343b38cd9060e1b445c386af1032303a119c4331ac5057e0048b4d03a604a435086a30dc21abc0af81ac831f00245a68bed03a6290c07d803d00ca04a404b800700ba321442485e11916323427b88890a4a321c42683cb0fd62a5464886a10d461d8c370868d0d5e09e4118815f192606b40d586650cd2160c1c482b5214a063c1678c7482bf00245a681d300ba08241038c8f1906140457b887702bd08be0048b4d03aa03f40038ba303fe08bc2518ebf103108be5d1822f0d9207a40048b4d024e07540038d47190a3b94646846f045301747798228845f07a40048b4d00ba1ac440c84a3095232142358929045342bc87d41e980122d3402e90ed0da21abc40c84a30952321423590af0b92323a0c6c4bb045e2bb435886b30d5e025407e86d30dfa07a45f68919031907a607e8009169a075400381fd045106360c6821d0b2e423a0c6cc8700d600245a6800700ba323c1528203031a390466c830717460864652407589ee017403a8233148501d611b8c8700122d340038075049e1a8435387630dfa07a40e681d515da442451e8597109a323c158829083d313dc003805d04b232142928c9110de324c33483a303d1096627b805d04f5093e0818009169a00f46438007066e020211bc009169a001c5f68129039e07f411b8a43007a040c12786fb0df238643718081035a0764426424f846e290c0818009169a2fb40fe81cf000e08a211bc4f700ba08ce237852083bf00245a681cf0252001c64681df1dca290c0f18c84845f00245a684a30976085640c8aec83ef017465284f700122d343728eaf03ee31ec5fe83210ea907de0fe8007033107ae003832303d3066463d41e387a6015423583da83bf00245a685cd1916040c2e185e1191e321488f8d45190e160c2228706833f07f40048b4d02522e8c0cf8a430206159c2f086e5190a06b40ecc5831a89067e0048ba3169a04a40038d47190a3b9436286cf1a3e24646434199821208a20caca8d1f423b920c6c55d0521061e7dd8d4d0fb905fe233809082f7119c7854175889e3242020c04117c105ae6a38a4282bf31d448d8c7a82ab351c6424133952a03ec794412fa2b2321a07cca43000e021454a8a33050e382c576400981f23234004823e810f1d8c367841d002a05aa006c05d001a0c346498acd19050046521800700ba386454a808715da28cc1438e6f002103e6004857a8073001c01c408f9c3200e66fc8c908013023c643812f07a200e46458009191a03e42e08efd191d04be01c8c8b001232340478c8721de03ba047c009191a00e4645843d01f2023c4d740f9801200e409780f908c23234003847b10ce23a40798c8f1b9a155c5d140f9801203e2097cc8d191643bc23880ef8b9a17046078d7d191d002601c8c8b0a6e01742a38c85025e128c0048e5b1485002600480070082467c351875b01de0fa464383cd0265002602e8435089a321c0048a42825f00e4645800711c6151c64284ab15da12242e88c0e818f467c25283cd20861a8a01cc12f018e32246428039000e055457684a911c50556097815503b2152a0aac12f190a031c64483cd007214dc0038a15148632440a48c3702be292c0aa415f9912001c47188f10952120c57688eb14d616ec1664155992220d48bf40c78072017427b8525018e04ec65d40c782aa323450a8a43000e14dc0978c850072017427b85211922118c64383cb029230dc29290550a8a00d400781571046031a0aac03900ba13dc2908525025e158c87790011a96158c0518477031e38c460785c3191e3a141e1412f807201742a3892901f33234643808f01f1045e2e18c0e81f3001c47440d98c2646fc643805d01ee0c641838c93009a13cc8d7408f8ab215545d1812f191d01a63cd8574807300e4778873e80a7110c6484047888a156401dce81152900e62518537000e28542a38a43190a010401d8039190e213407787610d562a540408aed020a3d1463d403988c613e401c403b990a28545218c0f023e040c01d8041000e0204351875b01de0fa464383c91de900ee02080070866118c0408c870d461d6c077400781f2303c06c8a43000e014a01cd02d17e1001e0238aed01b2290c07d8065012a001c64580f9181e017401c822f1a9207ec10a8213191e320c5d1803b0866118c2348c91190e0a94642855d07961074700876d1c0a1aac18d830d062e2a446498c7b13f219a4119403b81f2303c02e8007191600e411780d91486084c5d1817b169a01a40f58b1d1e1a417a01cc0071916011c57680d9148600ec07d805d039a00e404785270a3e13e427b84fd0946321c6448c9301620f3c3588e0104f23242047c007191603645218c91011e114c2238c85017310ac643408f8072073407c8c0f000e322c0238aed01b2290c01d80fb011e02e449884a30b5a02c43588e19075e3c8463d40b9992632448df804715da036452180fb00ca02540038c8b01f2303c026892f14660ef4641815f191e0d14588408f808e2bb406c8a43007603ec0038c8b01f2303c13884fd18f639641d784a31e5100e60238aed01b2290c01d8007191603e4607805d0866118c23491bf022e145c28a80b90cd200e463d8a3319060c348a182d905ba0b8463a808f186d02e60038c8b0a2e32146438c91086607340238aed01b2) (q (ReplayFast.packedGroup 6 0x43a0afc613060e0e2416582c118e905060908257191d048603b8c8b0b82323208bca43020e017a03bc08d15da017427b84bb022e165403b81cd017e2e9401180fba146126a03bc11700123ecc0468aed191a2d3403b8a3d190a14e4483407780ba02345768077191e03ec646411780ba02345768077191e323488480fb83c2045a03bc4bb0146165c10e8385051600cc0118da9018201dc7ce408d811a303c0738c8f0282023460780e7191e00245a681d500a232340cf822101b61b240ef40db8df607da046cc8d014600245a68007011a290c07d8121190e111454a80db17da074c2f0815f00a2076464240db88fa023406d81798876323a090c47d011a036c6478a430242050610d8bec82430f540048b4d03a608cc148408d811a0484088c46502210486046811b190a13fc6468009169a322c02884ab039a074c5f68d57174604848d98c8e824304042738557046d046e02e91d8811b00240468c8503c6046a046cc87191a05040468ba3086e0482046c05d0426023400f8172828332340048b4d000e10cc08d81e3190a14e40908ba31aae2ee44734121990e00245a68539000e1564090902301aa336436c879d0ae9048629c8068823732340048b4d191601440e98bed087609fa073c5c31919036e52180fb00bd03666468009169a017425d8a411a963ecc06c845d08ca32146488a4b148614e40828c7b064a30dc4fc85df1279036625d84ff0a41017e6468c8900be024e2e08c8a80c300245a682130432036c607405f8b6232340048b4d148600f4003805d09ee0abc29085250866020435087630d9e2a3c5d1805f22d224a464382a51922155406c842303f6087c02686bd1906189418b405f991a3214546812e802b01440b5805100122d34021800702662a543f584a30d421a8c16c874d0ec61b3c3708dc500be31ec00a8bed0252295c0a0853706b23a4c07385e900122d34094805d02363fbc544831d0712189c65281fb0355005663d8061237e00245a680070126039c649811b104a321c13c83c9002a1fe4611411b992645448b48c8901720f3c13c40e789fa19a4803409398f60b64030824300122d3400382b315de3fbc544823d1f9a0c742f48389190627ec64780e702820b8c38f87311a120cb41d58ba30126324a073c009169a04940938c4f1746189c049c2190309017e16c806100120b7463a83691c8501460048b4d000e322c073811b00a204a45f6809f012601840908a4300be31ec6488a3308b2286447b893305b20b747a98c7507e630ac721405f8242046c073805f05b205e4219806307a23e4c21441798242290c08d809300c200245a6805102522fb404f81271746002c0928c8b0202010c003805d02662a5425184a71c3232241e98c4f070a08f46478c7509ce171c6078179077a324c641820f0131048608d809300c2048464540939916046c0498055024301740468d5508da303c2e68c8c8127039c103805f9486046c00387eb08663a7c03140518236039c6458009169a010c003805f191a024c1e9812100a2290c0998a950fd6128c3518dc5028614dc136820700c211e4206426d80122d3402180071916046c02f8c8d012604840288a43152a1a8c6e2814106b2050c29b87eb05b204cc25180e71936081c0308e9304da31ec16e8e4318e909b6319805d21b9081e16c80a500ba09b4848837280a3046c02e91d900a106261e982bb1a950146645811b00be32340498009169a010c0038051094606240a186c50dc209fc1e98009169a0e148ba88a517da160c5458fb5181e081c3288c828313039c02f853721023232028cc8b190e139402f8c8d012604840048b4d00860142090c43d0466321a049c05f191a046c645810100122d34021800700ba322425380b10d621b240a181211486062421980928313046c0038009169a010c6458c8d1912129c0908a4300ba159482491d9190d048622b81328237039c64580a5000e321408d8433086a321c6b184d70311046e6458c85000e21245218009169a010c0908c8d023614dc13e8c8708ce15e2129c12702520d1a08dc87d0d621b240808043023600540a1412190fa1ac436481010a723b9400a811a81cf322c0808009169a010c003805f191a048464284490a7221f408d86b1002a039a090c05f191a322c0048b4d0086094c64484a709c60484028425380be3234645827f00be3234645810f04a608cc1e8805d052247645214291814600245a68043000e2a5409984a31a960e142c1815f17d9094e02f8c8d191604040048b4d008602940038c87087a139402884a3094e322405183d30b9a303c1488b39070a45d44528bed0a9a160c14e8a4302be094a14ec3d30ca2079458542919916323413fc5c1191d09f6272827e80bf017c645810100122d3402180a504fa321c2338d631912129c05886ad0eae0a446a8886d181e0a662e38c8e8523119c6b18c891916001c64284d7105e3c1464785b311bd09f66458009169a010c272827d190a09fe255843500a109f602f805d08da024a02fcc8b00122d34021800714862124642805f152a04cc35084a3094e1b8464480a304f6321c13e8c8f043645d45f685831516057c607427d800e171c158801d181d09ee22f8d6280bf322c02f8a4284db290c61b800718f6286c7b34269896a01d472c8c0e84b30134648424f80ba) (ReplayFast.packedGroup 6 0x2740028c8909d601ac04d805d0f620c1c00680f718f61424649809918ea023428740d98126007412740d780122d340ea80508127007404980c981fa040c57680bf97e6290a049c0bf09f600146448017190e13ac1e7801d190a024c37c8009169a01ac04d800700ba0e3c72083070192027407b821d1c2e2fb2064c05d017e13ec0038009169a321402580051912005c64384eb079e007404986a30102290c035809b071e390418380d7045e2bb205fc0051912005c64383cf003a321404987811916042c5a540a397e62bb2049c75b00122d340258005191201740498c8b09f61484251807481271d6c252807586860faa00ec01d08d2044a00ec433000a322400b8c8709d601ac04d8009169a001c02e8c85022613ec2378a431922040c7b58df9237e013435083a30f620c1c07b821d04422fb45d181cf1add005e0028c89000e21b464281cb1916042c782843308ce290c8cf80118d561e1c5a5400580122d3400b8011181e007457681d500a2479c00e8aed0022303c0048b4d03aa01440028c850096005c003807509460634521884d0265017e00387fc803b01dc0088c0f003a322c02f85010531017e049801d19160044607801700122d3402f80a3190e352c6b18cb90b06119c5f687071485028e0518a431c9e0b6457881cd009e007464584e500d6024c0088c0f021600245a6821b17da07cc04b812903fa169c2df849d0446320c5ab8c750c4a3ff46498c7b0636379a051c01d191613940028c85079601ac02f80930b620044607810b00122d34025847d000e467c7b586a10ec61b8454c821b17da025c09481fd039e1fb40d68eaf0d1a34dc29783530bb63642049c011181e007414c8c8a80c704545d1405f800a321421984351ac6321a00ec011181e005c8f38074802300245a68005190a012c00b800700ba017c576801d09ee12ec4988e590a4a321c219846f00d6290c648801101e20c1c0498c93009a21bc279889b1ed603240314093897613dc0518665063239fc666849a80c7290c0038e010eda38143558105010a31ec19289f88023005c00e84f700be2bb425d8e59086624c46438005190a028c0048b4d000e017413b8c611d2a323c1528bed1746157409480110fcd0076645812f00c60072046c4a31ff9018e272808d000e001464280631486467c35086cf1c32041c032805d0fce323c10d827717da0c1c04b82051c0902360048b4d024a049c0b8406380be048c576405f800a005c0048b4d00be2fb40e980511e96018c2198d631099018e0048017000a2d3402f8bed03a601447a58a43190a012c051800702661fac25182d9031d017e0028c8500122d340038f631746049c21d8c8f00be018c64382a50fce157436c876d1e2201a621c8c9080c7479c00b405f802e3d8c5d1843b191e08340048b4d024e019c04a8005190a012c003805d1916014408081cd00be139c64384ff1ac62e1c2198467060e36d407c405f886a1394019c7e70aba004636c876d1e21001600b8009169a001c0028aed04f6321c0088c8b00a204040ea81d3181e2fb46a88a4300c60cac3508f6317460ac40bc4011802e09ec27b846904d100161e9801700122d34003805d0982016c05f81cd0066290c01e805f086611a4645810701021a8c6e28005082614dc1298142800b016c02e84c1017e24dc20a8005002240642d380688023005c02f843308d2322c019827b190e290c08380110fae1394648805b00ba130405f85010a0606e4649804d1e5a184c326406980ba130449b83d301f5017e02d805d098202fc49b83d3081a3094207403380b601746a7801780120234576805f009e01a400b8c85098211840c440178126073403483d509fe017c00b8bed0066323c1048009169a04a40468aed191a001c77286c50d9e1b8454781ad1746160c24c84bb1916173406d4093811a2bb402f804f0066323c646805d017e12ec0494069811a2bb402f804f0066323c6468009169a0174643855500d202fc25184bb0982322c6428a99234a445a034c033191e3234643805f00122d3400b8bed0252001c0e68195190a078c049405f8066323c0468aed191a11f402e8a4300be045c0828103191631ec60784f709760364643844500d207b4790852480d315540048b4d000e28f4642853900d22a3206dcdab181d00ce019808d15da01de2628c1c806714040048b4d002e2fb4094808d15da3234003805d0066321403b80c30182393c0e6802314863b942f084990d8a03242c18efa80ef00245a68033190a012c280801717da04a404b808d15da3234003805d05b201dc011804f00b212644528a43186e160c309806508a21c1c6078277060e0b1463a8235057a1c6470c8693233e02041e58c8b01b2321a03bc033190a14040048b4d002e2fb4094808d15da3234003805d017e073477286c50dc201dc60781ed214612741448583035a08140b8407780122d34646801717da04a40038ee50d92173464580db0442067a019c08d15da017449b8b392146454a00bc08d15da028c02e8121191e14042cb821d01ee005c0e6880d038e007c01980bd11523e6c566880e802f01dc6458c8d011a2bb40908c8f0a02165c80c8c85089200245a685390096087402e80a301ee001c0a08ba3024e3b9436286cd0e2a1d8c3b09123190e352c6ba84a307d2005c0af858b03c2))))) (q (q (q (ReplayFast.packedGroup 6 0x4a47ad8bec8073005c5d1801d18f600e463a831504e2324a01cc0171746007463d8307001a32140058005191200245a68007014209c4649831b1906087c3f28c87007206546468b0f15da12a464888191efa21ba01cc009169a07340ea870515d9007602e830d06120c3c6418c751926028475a4017800a32240068c8500122d3400590ed0026290c0f48aed17e600245a68127000a32242768007086611940198c868027359c35380cb001a00e4642400d801a351c5218c91088e02e2006c00d17da027c009821902d600560028c89001613b40048b4d000e0174032803d0206020435087630eae070418380f709fa13e46498c87079e44848b685b30c96122a009c00b00122d340038ba31a8e290c01e810301021a8415880b8801b002c0028c8900122d342c2870702d5002e0028c89191e002c27584e3190e322c006911f19090036647800d000a322400584e3191613bc6498013191a00245a68015148600f45f086a70dfa1a8c3ad86a10e2a0354270805d0a720f341f484a30952120423f8aed0e0e02745f6821d003603dc0c28c7503d631ec0e68fd719b630da00acc8f000a322400584eb190e138c64584651e09004e64680b31486351c0ba8c8480170034646800b0166290c00980d7002e2bb2009c00d191a002c0598a4302aa003464681750017004c6498015190608040068c8d191e0014644809b00122d3402e800b148600f40818be101f61a9c18683170dfa31ec00d807f043a2bb42e68bed05d6322c0e785e11d763212005c01319260054641800d191a323c0028c8900122d3402e80bd001601a4186831718f6006c745821d186e2fb409481cf003a351c6488c850bbe0f340c883ed0ec21b32005c00d191a323c0028c8900122d34033800b00d62e8c64380db1916035c5768041190a14e425280d881b701ac6438c8d00122d3488f8465190a153c29c885e817b323c284800d191a08940048b4d000e042c07e810919162bb463d809d009e06143348741043a32445a88d47186e17cc5f98c85200e177c0b3853911c901a664780131926142400a8c830402003464680051912026c0048b4d00ba1b043d8872b0dee01fc576809d009e01a40e681cf017a2fb416c821d01ee0c8c19d8c7a80d308040028c8901361ec437b807f15da38143ae80070332173463d8c8b04e211ac6488069190901fe1008009169a001c1d24013802a320c100800d191a0014644809b00122d3418d8013190a036c576804301fa035c03f816b01f7019407d407f802632140068c8d191e10cc03f8a43088a3d44643407f8866004c03f40db802632140068c8d01b6040400b8a428203017422b84451916321c265892881b70054641831b0402003464680051912026c0048b4d01b6290c032803d020603ee6da8be081b7004c642800d191a323c02e85cd191613ec2658efe808311845f94013802a320c18d8201001a32340028c89013600245a6800707b214e40208a430026019c005806b1746321c0578aed002e036425184a515e2322c5dc846510bd03660028c89079a00245a6804b000e0fa43ac875f0eae1b2c24281430b0607340e78c2d17d902be254907c80270014644809b001a323400a8c8304020c6c0208a4300122d34009801715da03f42548093a3523902009c0051912026c0068c8d002a320c100831b0082290c0048b4d0a720f646478013021603f40848c8b15da31ec0278741192201a43ac876310de321c2328d4d141630dc2f98553135101a60028c89079a00245a6853900960fb41f485df09460c9461b4013800a322404d82010636010452183cd00122d3429c804b000e38147208f890d921d7470486f707d2128c2548aed009e2bc472781cd05b206647728c7b00263ff435c8c748083019422881031b6a010200ac00d191a323c0028c8900122d3402e8223003a13ec5bc8c75002a32140258539079a01a4521806508a2040c02086a31c321d6c1f484a915da02745668c93013207f40ff839280d300245a6800d191a00546428539191e0014644800700ba01a46498a77159a2bb404f84a920fa02360948bec80d300245a68015190a012c647822300ba007427d8b7918ea0034112800519120c540348aab013e02745f681f115922bb43fb84a91c0d01a663a8315000a322430a864700122d346468c850a7232442278069190e11944dc8bc30aa618ac4d5406990de17dc7194015803a05ac0068c8d0166040c0048b4d007a323c111805d003a13ec5bc800d191a2f8435186af00d22bb40ea80af06e6005464840698d46371435087151c32040c0048b4d007a0194111805d09f62de463a839f000a3224003809d1d7628f4566837715560b640e68c93106e0c1c63d86b901320afc7eb801303fa3bb200ec00d0232323200bc43317e500360068c8f002e321c00e806919090076647800d002e321c6de833714850036647801d00122d34003805d01260364521803d0206020435186af001a13ec29084a309960852006c00700122d3464780d9148600f408180810d561e1c35086e10d9e386404980051912005c64384eb00d6026c64580d715da016c0468ba3024e07fc0b487b1001a08741118bed19060e84757408d991e024c06b8aed00b6322c00b8c87000e00245a680d9148600f408180810d421aac3c38e19044200340fe81d0801b) (ReplayFast.packedGroup 6 0x5c647858517da00640e681e115da010c05880ff016a1a4463d82d904620adc7af8c748033002c607821108660a840e24017990e00146448ba30002004c36887711536160c36b87530d5e1b8c0058c0f00ba085c00b801b18ea00643448c83003a2fb41cb858a803b0c4c1028e508033002c607821700ba006c63a8009169a049c0e6801917da3c740cd4019839a002c6078009169a027c0f08c5115da31ec02180ff0161005e643800519120f3c2758ba30002005421280130da21dc424386130dae1d4c8908433001a00245a6812700d6026c02e8c93106e192c7478c3700921a44118801717da08140ac8c83074e0e2416b831d0781005e03580051912026c0048b4d024e0f3c02486910462002c60784eb0ee2121c3098a9b0b0610cc02e80171906082c1d3838922b6435200bc395217d004e6438ba300122d340938007002500560048b4d024e001c3b48d6700271f9c8d08c8f0d0e320a006cba3190e00146448009169a001c521803d001a0ea400a9120801b004c52180011746321c2ae8c8f066e00245a6803d000a322464384eb000e003464581071cae0202006cc870016303c0028c89000e356c006858309962a6c57687731c322a52009c009169a290c01e80011746049c0028c89190e0f3c275800b181e001c642884d0066323c0098c8b1ab6160c54d87731c0238643ae916d010a0fac3048c908027001464480070023467c0838010801b002c6078217190e0014644805d09f6356c292858319222a6c8df877318b23804026916c800300245a68ba3024e00146448c8709d6002c607800700ba128c0008c8b001a32142548aed002621340198c8f09f614946ac82cd186e402c64882870bbe251200ac7690eda359c3558bfb19b1004e0048b4d024e001464484eb0016303c003804f15e2249c6af81cd17da323410284370ab23b9404386c4801b2e8c0008c8b0946321c02e800d15da004c521846b215e323c106800b181e004c5218d51191a15640048b4d000a32240038cd90db21db402991208027001464480070026011c6464013800a3224003846904520cdc01d400d9746000464584a3000a322464384eb0016303c0048b4d000e28f40f081ed17da08140068c7b1a8e290c01e810500263234234851f19222fac3034013888a156404080870d41003651e805b0e8239fa000c4a300122d3409380051912321c1e7806b0016303c04d800700ba129c2528aed190a016c4968937124e07340f68bed040a0034083810d148631ec6a882eb05ea323463a8c370ab2000411a8018801b08140048b4d024e321c0058c0f000a322400686d10da61b8c0d981ad060e16146478217164a1424649830f062a31ec1758c74801b08140048b4d000a322464384eb00d6002c607800719b215646468d510255002e005800d0b8e322a006c00b040600146448009169a001c0068c850096004c0208015086611bc2318a43190e040c0408e19036500560208013001a32140058005191200245a68017002a00e457680fd0952206435886ad0d5e16cc36981c1003a43b40328c871746290c27c821902f500e6020800d00c2321c01c8b0f109900e60098009169a0034642804b0016080c0028c89000e03240d98e011c3200e200ac01500260014644800d190a0f340048b4d0096002c2768203000e018c5768061190e03240d9801d1c0238643b8848507be00e604091210072290a030c05d00c1018e1e684a910320f7424240619dea008c27c805f17be3bca02fc4cf032e3ee200ec013000a322400584ed0406026c03580c91c81005e00a80051912003464283cd001600245a68bed0b0a2a2c37587750b7212a41ef8aed0e0e02fa00ac009169a0034642804b001600146448007002a2fb409481cf0b0a005c0a140158082004c0028c89001a32141e68009169a012c00584ed0406026c02e80150a3e149c25184f9190e01ac0648e051c821d7435783e9103221345878aec802b00346428005191200245a68007002a03cc10c8ba3024e02bc576805f00122d340938013000a322400584ed0406026c00387670aba10bc64340158026003464280051912002c27682030136001c00a801d15da017c0308a4300ca023c7024061803a028a02fc103017d0076009800d190a0014644800b09da080c04d8009169a03f40ea84a900be024a00ac09f001a002400a9185003900560068c851486047c00a401d801a32140028c89000e00742898bf315da12a446e401d801a001402e85210c7616b45f984dc802f41fc54540138016017400b80131486007401c8b45190d00e6005855d00c50076232846f190e1554646401381960c1c0048b4d001a321402580051912002c27680070026018421980810d42019c6438f6b05622e8c00e8039192231ec8df81850099019e2198009169a017423184f9191a2a3c8df8ba3007203da030c00d190a047c006804100123214005805d00c2321c27c8ef50a421b7c2bc4061800e00245a6804b019602043508307000a3224276805d082e3dac1588ba3003a31ec01c825909fa19a40a6806e807300146448219225e018200bc0cb001a321400b8a430072047c4d7404181ce002a01cc009169a0034642804b000a322400584ed000e10cc04086a10ec63c44643846301cd005e005801708de039a00bc017174600245a68039024a)) (q (ReplayFast.packedGroup 6 0x25c4031890b0842261a031c00f12e2275c02685ab21fe35dc4118f4313c226744ad902d1f7e38bc125824113ca022c15c898702c609845ca406180be018403188290275018e0078a2900c6145c28a851d02de352463c85bd1955018e00785a300c627d41d881be80c7136c03186351c4236cc7678bf507221a0c2cd406380c6003c51480d3206a19d44538f591c69018e007804d0c76034c039846d03163f44031918f070e05f2031ce3b0ce63d643418a6a80c3017c03086e70472208c87f800f1116380c1448173002209841c38b99097a018c41888330519018e1a683451aa60a04143406180be208c87f800f06dd017e02b89e700be258c4ef800f00b601344a582551322058c1ab80ec80bf168c007805b0fea411c85189ed13e6252c12a824900be2ec409b83630e661ee48be8b8080bf27cc1ec818b1a0e2e7413a83530376269202bc04d00ae017602d800f13be01744e4899100b22cf41bf842109061e5448989f30e5e16ac7a18d09214618cc6cc89ec80bb277c02d85a90fea258c4c88b3d06fe10843ca89130e5e418c83489ec80b7003c4bc4057a05a015a02cd0051679015e02c80570276263a02bc04d00ae003c4bb896f0c62195402d4057809a0dfc2c1805d13ba16cc59e84210f2a244439787a121fe208c68480570496258202ec583009a18c487f8f2301da017429789bd03ce3d0c4ac8909015a077202ec6550c62016c4ec806d1281016e59e87950f422eec31340598c26160c026805910d226f4007896f130a0dfc02d85c50b9216d42db80ed0bb201744ac863d10460d247648909214a151409c81dd16b62dc45a18da5014e145428e829b15ee35b45b1405d86a22204442805d0e661cb43bc87cf0d2e12bc30b861d0a6a14cc05580a9056e1a4c04c405b80b2160c309898510d203b42ec805b0c8e43d4007896f12b20174399872d0f9e365430e858d057206946bd899a80bb01341bf906921fe276202dc04d001e25bc2c18613130a0dfc4de88690c2e21043e681a50e620d745ea8909026e16ac4118151203d016602680590b66003c4b585890f461e5c59e896480b301642d9852f00b635dc482858901da1e8c2ec908b11fd016e2d9804d00b626542c487a30f2e22e202dc35300b214bc026805b1046013c12688fe80b70d4c2d9852f0c26160c02690ff00b6162402b89810bae093202dc7a30f4a1e5c3e78b3d1302253c590898a80b316cc02682270842013409c81cd00b226040e685890f521bd418840598c26160c31e8349214a160c76485451302120c5a1848f16e9013e2ec80ec809b23a4479800f11a2013402788f109b637dc07680538bb20142027c8f3009a136c40481e6809b013447984df11e6013c09d88f0809f003c02782ab11da233c468804d116e23a430985d700b200cc028805307b2062c2f282e7034a1eec0c983310de6235c7d1903280b3184c007804f055623b4467804d11e618d43ea8247014a11f402482f11079014e30988d1116e00cc0288bb1026e055c02581830e6a06940da40518c2623ac012852f1a721e8c84588d2809f43fc479404d91e6208c47990ff11da003c47488cf0b5635dc7df88d711e2013c02688ea809f16ac2d98f0d01ba238a026c8d111ae0d4c2eb85dd119e0bc415582fb1ce6167c3e6909c80970d841a888d28093204426140439292010c4bb4025804a23c2023d0c30bd9010e1be898e80830e344b2403d932626dc4a98969126a00ee2ec8bbe8023004c00840399b5a390c602403391c6459c45b401d8c620c0c8a8401b81da250420c8934803308f45fc4005800a0002009c00f0025005e007801311a500565538dea8027431c490905b12450046468905b11a5003641983c0801733946204009995e34cc2ff8d22800f32c42fd8d24800b33d467e40018016303c00a84a300223214000801308ba322c0028c89094e2bb449683d100b6001c0068a43086600245a6803d020e02043518dc5039a249c5f68129028614dc52d8412802b001c0068a43002610cc0048b4d007a00040088c8508ba322c08380810d561e1c002913f191100460088c8d002610cc0048b4d001a290c01e80010016303c0028c89000e0f3429c80c7191613e46488149186e00543518a9501f22bb402c887f1cfd00560048b4d0022323429c8007001a290c0028c89079a004c01e84331922052461b800b181e01743ad8dc507d2128c2548aed19b607340f0808d1dc900460098433001a290c00080051912001c231845f191600446424013802a004c642800d023e290a00ac0171916000400a8429004600245a6800d148600f40058c0f000e017400c8a9515da017c73f80f8803300146448019002632141e68009169a0034521803d0d461d6c03a4019802e322c000805d15d5005e0028c89002632141e6800d1486001c083844d094a0d0c8294015802632140068a4300020014644800709f214146458c8f089a467c4d786a10b660b0a009ce9f00010036000811b002632340068c8b000200146448009169a321402584490a722c6c2c180ee8027000402e817e801b0444000c00b181e2af4643800b181e01745d1800d000215742ac8c8f191a35240e68dcf15da3d2c0284001801a00040048b4d1746049c0028c89190e0f3c275806b0016303c04d80152242004c36887710d5e2a6c24385830c26) (ReplayFast.packedGroup 6 0x1ec56e40818066051203bc04d000a00341e083c3006219fc03a917f157a0dc203ac3450e161a2c038c5bb17ed014608e80310dce2af41b8917f18b2350c453404f81da262c491896512fa09240eb8094809b001401983c1001e03b44c5892312ca2614304824900e2461c62e82f704c10016019800d0002003c00280ed029e16cc025400580660034000800f029e01444918921000a24fc83688cc800b0144019800f1242248c1e183c1001a001448f8225009a03b4000814f00ea41a44a2852f0c7e013c03d88f90dda06a40d28d7b124901d6007892112460d44297872d0e6e36546ae87031a7217644a2847d129243dc319832e80a300cc006800107860014007804d01da09bc4b2894f048a01c4028826118b6356434181db178d01c64b289830046014e886836280a3003c1e183c1001a00144a78033044a0134000814f0a5e18fc4c0804f11fe02b437681a5035235ec4be404f9e8646e411586331f263414807404d801a03b4025c98512de01d44a04005833a00cc076804b0c8200042f5804f03b60014341804c809f356476f804d9a0617ec679404b806645fc0258d0303b63562025d17f1a061a0c00240499286261c1be8970808723e448f827302ca010c57c89248067003c008403187362052012c4fb00e1008e09e801591e600944768015012e23c400788d100660aac011804d1f6643bc09b83d92126012a011c09711e2009447685d70046003c01888d08067025c478802511da175c0118015001e234426d803180a223a2012c023012e23c400a800f11a246e401284db01da014c47440258046005404b88f1001e00c40248025001e00540118031009e025c024803300220e1c57a404f8c722e9444f8674809318e46098345142e02340694031916e008c019800f11a2233c471801507b2100446d850d23821df4391803101320b92018c09711e20acc012caad05e1008e479902d002b003c4688015154e008c46780250f221cdc04c804a804b003c00a8aa70092239a011c00f002a2a9c47388d10046003c00a88f3152629cc1c381308047090c0274015802a239c04b88f1001e234401188cf005a235c1a988f30062238c01285a717d623b415583e502a6024456281a5173d00c678b88f28047005404b80232386297c012402391e623b401187bb0f1e005423e88e7001e00c4471829f11d100c61a4863d0b5a02ec1858f61010e0992011c349002a11f4473809711e20bf447185ad01760c2c0688f60802b239c04b88f1002a008c15988f300ee00c447691c31f22238c3e687b705f901de01182b311ce025c478800f11a222dc00880ed0bb218743e68731228a234a018c3490c7a025c478880914be470c47588e3206e236c40d8ab500620c7c33785151c960a9a011c0150046090c54988f280470054473800f11a2008c03b8641001e23cc1a48beb06020e1c0404023802a23b404b88f1001e234447980110f3e0d4c55688d6802b239c04b88f1001e2344467801500460bc416f802d00ef2a9c027c04b0e6a1e3c024cfc311d1008e467800f11a20264011804f012e23c400788d1005a2a9c0ad8b4900961ccc3e78f9111da0124479404f802a025c478800f11a2239c121804f005a2a9c019804b0e661cd43e7878f1f221874476867711e6024c29e404f8486008e00788d111ae0d4c04b88f1119e03b42ec861d0f9a1f4c39887230e960d6c59f8ef906f60cc41cf83c0802b233c04b88f10046090c00a82f1009d005604b800f005a00541428e0b2065013e04b88f105ca1c743e4804f0c39008e00788d1119e025c4788077005a0bc4011885720c623b2011c09711e201dc473800f11c6026c04e8023093e169c4798beb11da0aac44b4023812e23c401688e311ae233c00788d10046057406080e3093a169c80f81a502a623cc5f588ec813b025c04e88f1005a0bc4467800f11a2026456d409d805a058416a80f5019d026e007809b15c20aac3ee88f28137025c4788077005a0bc404d809d188d026e016816105aa03847bd4077919e025c0078aa702b6005404f80770526031444f80e30046126c5a482db16b501de03b809a813f003c55388cf11a20274755804a813b233c007809911a1026e007815b154e233c4688b4901330914466409791e603b4318800f0caa234c46888cd070e01d41418628812b182466140938f8a2fa2048c8cf05e24214502404990060122047c807011e22340078845016e024443d8095044e024a04ac08f111a003c422809110f602dc04b8095110a14bc2d986ed01273d0c4094091827a15c47d5408f812e025400788450122216441d87490de6023c4098fa5016e461c43d408f801e023a048c00f110a02447ae88128123211404b8095016e461c43d813f192a3e92047c0b7206102361d681c2811709444b340879c8e0c12036c13702723f6403640859362236c4b489930696240a01ec03d01d902060f683c680ff349c651829714e901d6137837d000101ce018814b0cf101b67d9890a80b32dcc02c858704990136026857e80d717540bb82490c122f8a034c0790059019e2958d830bb21e3c84d40498092371a032c6311095018e8e48f570121007600e8c00803f007c27e83491f3e06f43bb8b02801b1c44006406187c21834124906f02ed017e2d1859f097e062a02bc04d00ae017c03089d7001e))) (q (q (ReplayFast.packedGroup 6 0x7c2c1800f12e600dc01580ed13b2262c0068be48007003c4b9802f133e11cc1a989d90072191400188ed002201044c580ed001a016400f80431f6643bc7aa805e8087015c2bf40418cfe003c4b98041034a07d40f98529064e04dc17c8f57073e0d92020c00f12e60dbc60c40399e86001a001c8ed006e273c00789730022000c017899f16be2762001c9cf001e25cc4ae813d138624340ad80ad044e000c3478ce706de2cea01bc9ed205a001a017c06913d9008e02b8da6803f007c01c89e1001e25c41248942803f279c01c89e1003e00dc0078971005e208c4e680550046005201bc987003e01040078971007227844ad824b1a121ccc3dc8037137e1e2c0764041801e012201cc039007a279a01cc9e7005e00e400e802c807303b44ce8037137e00bc00f91b9001e007402a89cd12e227941ef8353205100de4f38f17005f279c01c8037001e00bc485898713c227341a8801f00aa0f8c020402f807200dc4c389e1008618f44f08943005e279426a89bf00c2007a017c66b0c1a00ba021c95b130e092c00780491286342439987b9003e18340308b83137e1f844f24039806e279c01c803d0f8a010a01cc98706a2242c00789bf0072273400f83df00aa01060248540807300f400c4037801e25c2014c4611d3d00864dc806f007a010a006c5d50bb227aa003c23f001e001c4b68979007a003c4b7852b124203b4006896b004e00a44b9400d801e25340768921001a1edc595802712e50036007894d12ca03b43a287a3001a25dc2ec802112ce0d5461e8e630d2e11f40d287b31f062cac045897320c623f2010c00f12de20441358d7a801b18ec007896f0caa0ce43138bbb12e1001e003800d00f22752006c00d00fe003c12a89df01022692006c079000f08fc00389cf13da00344ec852b13160d440768021113227ac2ec86ff0f1e20ac00a402193160d444ec800f06de26cc034890c801b251400b89d90102267a003c00f000e00441a880ed0baa08fc0048941127e14ac0068051124a03ac662872d07ca0d6c49d91c31ded003649f894106a208fc007802112761ca4006910e80432074076400980d603b2003c0ed0baa08fc00789231306261400b82490c121fbc4c080070e52013a003c9830082014a002c3b1011900060078011000a051c09d8087076220cc076800f009e0004137894a800b001400e851f0c66003c07681f9180217ac11d91b51d3e001c32f80110012411c0db8021045608b40224021801e0a5400785a30a8601f404240098c66011c2f58c01001e01c401c825f081a40c40108cf8800f001c0044005800a08b440d800f002a03b4019836d070e012c00080670063244c2108990800b420c00780310cbe31e40024031809a07bc8418633208e203c13b868b006231e42498d6b03da033401b8304809b023c0d88a2d0099023e00e81ef22a218cc50b82770d162d3c6248d86811b003c1c38087878200c61de803080ff0ec40184079807a009a038cdad0bd9001e00385f90bee3282033c96504de248202ac56f139900f60078de8804f009c00c857a804f010c31c903520aa003c00e8edf07b200f4013801908f6015409a80ed1282248c49f894900ce248202ac033001e0154076823f00fe17dc2fd8cb5148e19a40384055847e0e1c68040438032003c02a803d004e18e413389af126a2fa42bb801700fe010c1698d008087005c076896912a625fc2fd85f50bee09140214055803218e4007843304ce2fa42bb843300220e1c6808cf10036182c076404386a23424399872d0f861ce4302403d8c7217ac02a8d471af23eea013c6391722207a00cc63920aa101c2008027230e0062013c6390bda35340968186803318e42f6808720123d0c82a8407003a3cb40078019155a100420480c504be337c02180270cda191c01e836b00f9009e0078f430392417c0b98021004e3a7c7a1800f002215fc169841b000233fc0d78bb314c62ffc6788b0901d205b2021c0170085007603c801c810f03c407a83b30cba403a03dc08f1c8101d61228f84802f005c1c08075001e234203ac37d0706234a011c01306bd007e4f38023003e01bc4f0800f12e2250c12480491e4603b40f3807912b6218403a4023803e01bc01789e1001e25c431e895b049618ec4df89e500f627341f28a05004619ea03dc67f13ca18f44ad8057001e25c42a5854d130e0f6409b8351158900be00f89e101da00bc3378647001e25c44a180950f661efc0d1898680ef4634819402f866203b40078971128601241248609012a1ef4389814f0559007e4d8802f17b2079c00f402f80ee00bc31c9035103628b403d8beb069e08ac1e1837b2372003c03b897113ae26744e6808196be005203dc00f0fba43fc4b8890b130e275c12189cd06a2098a03bc6390d0201a43e290ff0b5d007e31c90351036411c5ec90f5063e105463c801f1569007632a801c80eb34244bd407198360a3c1548cb2801b003447c4051928223e449f813f22223f0c4be8c070f210136345863303de16443404031801e00161c38004801b0974490400580620f0c1e0811d000a0134006834500ea16940f280710d16168432d8b86801b00cc00680011322252c13780ec809b0014019800d00020f0c1e0811d001e013402880770d02461c2d2807b033a45fc040407b81860984076836f04de) (ReplayFast.packedGroup 5 0xd4c009800f0802000c00090a30772453401781a1166a17440108bcc8033002c002872f0032009600a80130049009e00a8013001600143d7872f0032009602d800d00da38b200cc015000a0172005c07f000a2692000c979000636640008b9d005d00064a580010013000c00489908003258c12289c90c6600044d280391322244c6c487330e42020a000c963048a272400587330e6a1c843bc86f3000200644898827015a0b941598f4d08fa12bc01b85d10b962b1c56b805713a900661a986331e861a0400c89d51586005200bc36f12420d841a889228023005c0084021800a45fc2008f06803f005c2a6401d8b3e007a00cc5a7003d005e2d1801e801b010c2bd400b802e42ca002c00b001a001418f400d800e010c002800d003201f40104019800a003423c847b0762076a006c55f001a0014003867f0a9a3b04003800500ca00b400786830d0a199c58b839900e601dc0e2400d800a33ec33686750cb647b43428647003a001403280070032000c017800f0c320e5c01a82b3210e1f343db800d07b20dbc416400d88e2003200ec007000a01940168029003a43bc2a7867f0cf219b401a891c800b00141db80df01e2039401386690d1600946bd402780ee001200ec54b000d00161ce83b1000a40cc01f88a68017009c31d8ce5007a009c31d80ed001e002c00e865504c20dbc00386270046358c3038c67188217fc639400b804e00ac003800f129a248407680670c76008c00c860723020984005402b81da00bc2ec8027001e001c01180190c0e000c1ba8be30081009e076800f005625ac49d8981007a25546c487330f722cac0138002805701e4007802b007a0dba015c00301da175401987330f721f3c7e285e50c12181c1ec83e5124a24fc02b90ef007a04ec00f891f164200aa019c00301da1754007803300ce24844b28967002e18241aa85e31c1a1ecc39c87bf12de0de42ad82ee8067000c019801702ee00ea020c041006724940198e268083005c335803b9c4e25f201bc50d004100be4f9807900572524001800f12ee03b4035898e8023166400f400d8042406c33483f8800727b4001898b001a25740078973128a0d9c13089d906a2005c7a4872d0c621954076841104de0d5c621862722b230ec2ad85fd1ab9000e006800f13d62764008899f08e6000c4868945002e00ac0764003801a3c5c001402b8bb225cc1a9895d112625141b38f4904b600ec03a87330e5a0ccc19a8649034e06a439087cf1f8201ec172861d0a621dc40568484802300344ae800f006e270c0028003131603b4819890d113e1c44056894506ce0984044400d8692186c76480070b46)) (q (ReplayFast.packedGroup 2 0x277c002805b000200540028030800300144e48f430b5600542b6800b000a009c00c86db00b601740068025003e152c399872d07b21de43a180010a3e07e425684b308fa0294008801d054616c40d28bcd0ba638ac0c0839f00c629fa000c0050016005402e80250e661ee42d5800d0a960f6402d806d003e) (q (ReplayFast.packedGroup 1 0xe07680030baa0dbc2f187bd0e6e0984003801b002e319c09b89388003003c0028255001e0004002800d001625e404089d4801b00144ef4001800a) (ReplayFast.packedGroup 0 0xc003863f0001000e0078007000a45fc00085a900461fd4001800900b5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32043 : (runProg 6 (evenMask 217) (s32043,get4 s32043 0) p32043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h48 h64 h76 h84 h94 h96 h112 h116 h123 h127
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u60 := (R u64 (R u62 (R u48 Z3276 48) 62) 64)
  have u56 := (R u64 (R u62 (R u48 Z3278 48) 62) 64)
  have good : Claims4 f s32043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4002 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z713 7),Z6727,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1752,Z7370,Z1752,Z1752⟩,(R Z2635 u59 59)⟩,⟨⟨Z163,(R (R (R Z4613 u60 60) u107 107) u124 124),Z163,Z163⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R Z6876 u116 116),(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨Z1874,(R Z7586 u116 116),Z1874,Z1874⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z338 7),(R Z4976 u56 56),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1126 u94 94),(R Z6990 u116 116),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2018 71),(R Z7764 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3489⟩,⟨⟨Z551,(R (R (R Z5462 u60 60) u91 91) u124 124),Z551,Z551⟩,⟨Z1402,Z7174,Z1402,Z1402⟩,(R (R (R Z2294 u76 76) u112 112) u124 124),Z3690⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4170 u84 84) u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z749 71),(R Z6762 u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1789,Z7454,Z1789,Z1789⟩,Z2749⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4714 u60 60) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z985,Z6895,Z985,Z985⟩,⟨Z1923,Z7613,Z1923,Z1923⟩,Z3351⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5086 u60 60) u84 84) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),Z7037,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u112 112),Z7823,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3531⟩,⟨⟨Z569,(R (R (R Z5579 u60 60) u115 115) u124 124),Z569,Z569⟩,⟨Z1564,Z7215,Z1564,Z1564⟩,(R (R Z2347 u105 105) u125 125),Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4305 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z859 u89 89) u113 113),Z6807,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1825,(R Z7499 u116 116),Z1825,Z1825⟩,(R u126 Z2816 126)⟩,⟨⟨Z296,(R (R Z4758 u76 76) u84 84),Z296,Z296⟩,⟨Z1049,(R Z6915 u116 116),Z1049,Z1049⟩,⟨Z1957,Z7646,Z1957,Z1957⟩,Z3388⟩,⟨⟨Z461,(R (R (R (R Z5163 u60 60) u84 84) u107 107) u124 124),Z461,Z461⟩,⟨(R u96 Z1210 96),Z7075,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R (R Z2162 u46 46) u58 58),Z3585⟩,⟨⟨Z644,(R Z5738 u115 115),Z644,Z644⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z7270 u116 116),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,(R u48 Z2459 48),Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4478 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z912 u84 84),Z6843,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1848,Z7533,Z1848,Z1848⟩,(R u127 Z2866 127)⟩,⟨⟨(R u71 Z321 71),(R (R Z4856 u56 56) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,Z6953,Z1088,Z1088⟩,⟨Z1977,(R Z7728 u116 116),Z1977,Z1977⟩,Z3441⟩,⟨⟨Z499,(R (R Z5308 u60 60) u124 124),Z499,Z499⟩,⟨(R (R Z1313 u30 30) u58 58),Z7133,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R Z2212 u59 59),Z3641⟩,⟨⟨Z680,(R (R Z5826 u60 60) u124 124),Z680,Z680⟩,⟨Z1724,Z7303,Z1724,Z1724⟩,(R (R Z2581 u54 54) u58 58),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4044 u60 60) u76 76) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z720 7),Z6735,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,Z7404,Z1758,Z1758⟩,Z2670⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4639 u56 56),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z973,(R Z6883 u116 116),Z973,Z973⟩,⟨Z1895,Z7591,Z1895,Z1895⟩,(R u127 Z3257 127)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5027 u60 60) u107 107) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),Z6997,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R Z7780 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3501⟩,⟨⟨Z555,(R Z5495 u91 91),Z555,Z555⟩,⟨Z1447,(R Z7186 u116 116),Z1447,Z1447⟩,(R (R Z2316 u46 46) u61 61),Z3707⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4184 u60 60) u84 84) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z779 u32 32),Z6770,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1813 u107 107),Z7468,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R Z2767 u113 113) u125 125)⟩,⟨⟨Z263,(R (R (R Z4723 u56 56) u60 60) u124 124),Z263,Z263⟩,⟨Z989,(R Z6899 u116 116),Z989,Z989⟩,⟨Z1931,(R Z7621 u116 116),Z1931,Z1931⟩,Z3357⟩,⟨⟨(R u1 Z392 1),(R Z5128 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),Z7043,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u112 112),Z7837,(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3547⟩,⟨⟨Z609,Z5666,Z609,Z609⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z7225 u116 116),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,(R u126 Z2391 126),Z3741⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4359 u56 56) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z879,(R Z6816 u116 116),Z879,Z879⟩,⟨Z1829,Z7507,Z1829,Z1829⟩,Z2837⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4763 u76 76) u84 84) u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,Z6922,Z1058,Z1058⟩,⟨Z1962,(R Z7671 u116 116),Z1962,Z1962⟩,Z3415⟩,⟨⟨Z472,(R (R (R Z5188 u60 60) u84 84) u124 124),Z472,Z472⟩,⟨(R u96 Z1223 96),Z7089,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2180,Z3595⟩,⟨⟨Z650,(R (R (R Z5750 u56 56) u60 60) u124 124),Z650,Z650⟩,⟨Z1659,Z7279,Z1659,Z1659⟩,(R u64 (R u48 Z2464 48) 64),Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4506 u60 60) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z916 u84 84),Z6852,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1855,(R Z7555 u116 116),Z1855,Z1855⟩,Z2914⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4874 u60 60) u76 76) u107 107) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,Z6959,Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z7742,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3447⟩,⟨⟨Z514,(R (R Z5361 u60 60) u124 124),Z514,Z514⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),Z7147,(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R (R Z1337 u89 89) u94 94) u122 122)⟩,Z2246,Z3647⟩,⟨⟨Z689,(R (R (R Z5855 u60 60) u115 115) u124 124),Z689,Z689⟩,⟨Z1734,Z7314,Z1734,Z1734⟩,Z2605,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4114 u60 60) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z733 71),(R Z6746 u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1762,Z7416,Z1762,Z1762⟩,(R Z2690 u60 60)⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4683 u56 56),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z977,Z6887,Z977,Z977⟩,⟨Z1905,(R Z7595 u116 116),Z1905,Z1905⟩,Z3319⟩,⟨⟨(R u71 Z362 71),(R (R Z5052 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),Z7012,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,Z7798,Z2057,Z2057⟩,Z3509⟩,⟨⟨Z559,(R (R (R (R Z5506 u56 56) u60 60) u91 91) u124 124),Z559,Z559⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7200 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2323,Z3715⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4231,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,Z6793,Z811,Z811⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z7484 u116 116),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R u126 Z2800 126)⟩,⟨⟨Z269,(R Z4740 u76 76),Z269,Z269⟩,⟨Z996,Z6904,Z996,Z996⟩,⟨(R (R Z1949 u46 46) u54 54),Z7626,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3375⟩,⟨⟨(R u65 Z418 65),(R Z5134 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,Z7052,Z1182,Z1182⟩,⟨(R u57 Z2097 57),(R Z7844 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3566⟩,⟨⟨Z626,(R (R Z5685 u60 60) u124 124),Z626,Z626⟩,⟨(R u127 (R u96 Z1583 96) 127),Z7244,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,Z2401,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4380,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z895,Z6825,Z895,Z895⟩,⟨Z1833,Z7516,Z1833,Z1833⟩,(R (R Z2849 u56 56) u63 63)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4797 u60 60) u76 76) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1072,Z6934,Z1072,Z1072⟩,⟨Z1968,(R Z7680 u116 116),Z1968,Z1968⟩,Z3424⟩,⟨⟨Z484,(R (R Z5233 u60 60) u124 124),Z484,Z484⟩,⟨(R u57 Z1239 57),Z7101,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2187 u105 105) u122 122),Z3610⟩,⟨⟨Z654,(R (R (R Z5781 u60 60) u115 115) u124 124),Z654,Z654⟩,⟨(R u65 Z1689 65),(R Z7288 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u64 (R u48 Z2474 48) 64),Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4543 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,(R Z6861 u116 116),Z935,Z935⟩,⟨(R Z1865 u116 116),(R Z7562 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R Z2928 u128 128)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4899 u60 60) u76 76) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1109,Z6965,Z1109,Z1109⟩,⟨(R u7 Z1995 7),Z7750,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3455⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5395 u60 60) u124 124),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1347,Z7158,Z1347,Z1347⟩,(R u48 Z2255 48),Z3663⟩,⟨⟨(R Z699 u94 94),(R (R (R (R Z5866 u56 56) u60 60) u115 115) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1740,Z7332,Z1740,Z1740⟩,(R (R Z2611 u113 113) u122 122),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4127 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z742 71),Z6756,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,Z7428,Z1773,Z1773⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4702 u60 60) u115 115) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z981,Z6891,Z981,Z981⟩,⟨Z1919,(R Z7603 u116 116),Z1919,Z1919⟩,Z3326⟩,⟨⟨(R u71 Z366 71),(R Z5067 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z7026,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2069,(R Z7810 u116 116),Z2069,Z2069⟩,Z3521⟩,⟨⟨Z563,(R (R Z5549 u60 60) u124 124),Z563,Z563⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z7205,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R (R Z2342 u105 105) u125 125),Z3722⟩⟩,⟨⟨⟨Z35,Z4271,Z35,Z35⟩,⟨Z833,Z6800,Z833,Z833⟩,⟨Z1821,Z7493,Z1821,Z1821⟩,(R u126 Z2809 126)⟩,⟨⟨Z291,(R (R Z4751 u76 76) u84 84),Z291,Z291⟩,⟨Z1032,Z6910,Z1032,Z1032⟩,⟨Z1953,Z7635,Z1953,Z1953⟩,Z3382⟩,⟨⟨Z452,(R Z5142 u84 84),Z452,Z452⟩,⟨(R Z1205 u56 56),Z7064,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2151,Z3572⟩,⟨⟨Z632,(R (R (R Z5705 u56 56) u60 60) u124 124),Z632,Z632⟩,⟨(R u96 Z1637 96),(R Z7263 u116 116),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R Z2427 u63 63),Z3780⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4415 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,Z6835,Z908,Z908⟩,⟨Z1837,Z7524,Z1837,Z1837⟩,Z2855⟩,⟨⟨(R u7 Z317 7),(R (R Z4846 u56 56) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,Z6946,Z1076,Z1076⟩,⟨Z1973,Z7708,Z1973,Z1973⟩,Z3430⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5283 u60 60) u107 107) u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1288,Z7114,Z1288,Z1288⟩,Z2198,Z3632⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5805 u60 60) u107 107) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1712,Z7296,Z1712,Z1712⟩,(R u57 Z2518 57),Z3823⟩⟩,⟨⟨⟨Z156,(R (R Z4582 u60 60) u124 124),Z156,Z156⟩,⟨Z942,Z6869,Z942,Z942⟩,⟨(R Z1869 u116 116),(R Z7576 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u57 Z2946 57)⟩,⟨⟨Z334,(R (R (R Z4919 u60 60) u84 84) u124 124),Z334,Z334⟩,⟨Z1118,Z6976,Z1118,Z1118⟩,⟨(R u71 Z2010 71),Z7754,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3470⟩,⟨⟨Z547,(R (R (R Z5415 u56 56) u60 60) u124 124),Z547,Z547⟩,⟨(R Z1365 u59 59),(R Z7165 u116 116),(R Z1365 u59 59),(R Z1365 u59 59)⟩,(R (R (R Z2290 u76 76) u107 107) u112 112),Z3675⟩,⟨⟨(R Z704 u94 94),Z6720,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1746,Z7336,Z1746,Z1746⟩,Z2620,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4014 u76 76) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z714 7),(R Z6729 u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1753,Z7373,Z1753,Z1753⟩,(R Z2637 u59 59)⟩,⟨⟨Z164,(R (R (R Z4614 u60 60) u107 107) u124 124),Z164,Z164⟩,⟨(R (R Z969 u91 91) u115 115),Z6878,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1879,Z7588,Z1879,Z1879⟩,(R u127 (R u123 Z3254 123) 127)⟩,⟨⟨(R u7 Z339 7),(R (R Z5000 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1127 u94 94),Z6993,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2019 71),(R Z7766 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3491⟩,⟨⟨Z552,(R (R (R Z5471 u60 60) u91 91) u124 124),Z552,Z552⟩,⟨Z1408,Z7175,Z1408,Z1408⟩,Z2295,Z3691⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4177 u56 56) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z751 71),Z6765,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,(R Z7459 u116 116),Z1790,Z1790⟩,Z2755⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4715 u60 60) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z986,Z6896,Z986,Z986⟩,⟨Z1924,Z7614,Z1924,Z1924⟩,Z3352⟩,⟨⟨Z386,(R (R (R (R Z5100 u60 60) u84 84) u91 91) u124 124),Z386,Z386⟩,⟨(R u71 Z1165 71),Z7038,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2079,(R Z7825 u116 116),Z2079,Z2079⟩,Z3534⟩,⟨⟨Z572,(R (R Z5582 u60 60) u124 124),Z572,Z572⟩,⟨Z1565,Z7217,Z1565,Z1565⟩,(R u126 Z2380 126),Z3737⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4306 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,Z6808,Z864,Z864⟩,⟨Z1826,Z7500,Z1826,Z1826⟩,(R u126 Z2818 126)⟩,⟨⟨Z297,(R (R (R Z4759 u76 76) u84 84) u107 107),Z297,Z297⟩,⟨Z1051,Z6918,Z1051,Z1051⟩,⟨Z1959,(R Z7650 u116 116),Z1959,Z1959⟩,Z3390⟩,⟨⟨Z462,(R (R (R Z5170 u60 60) u84 84) u124 124),Z462,Z462⟩,⟨Z1212,Z7076,Z1212,Z1212⟩,Z2173,Z3589⟩,⟨⟨Z646,(R (R Z5741 u60 60) u124 124),Z646,Z646⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z7273,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,(R u48 Z2461 48),Z3789⟩⟩,⟨⟨⟨Z88,Z4484,Z88,Z88⟩,⟨(R Z913 u84 84),Z6844,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1849,(R Z7544 u116 116),Z1849,Z1849⟩,(R Z2874 u115 115)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4857 u60 60) u76 76) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6955,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z7737,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3443⟩,⟨⟨Z503,(R (R (R Z5310 u56 56) u60 60) u124 124),Z503,Z503⟩,⟨(R (R Z1314 u30 30) u58 58),Z7139,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2242,Z3642⟩,⟨⟨Z682,(R (R (R Z5830 u60 60) u115 115) u124 124),Z682,Z682⟩,⟨Z1726,Z7307,Z1726,Z1726⟩,(R (R Z2582 u54 54) u58 58),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4076,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z722 7),Z6737,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1759,Z7405,Z1759,Z1759⟩,Z2676⟩,⟨⟨(R Z189 u76 76),(R (R Z4642 u60 60) u124 124),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z974,Z6884,Z974,Z974⟩,⟨Z1897,Z7592,Z1897,Z1897⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z343 7),(R (R Z5034 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),Z7003,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z7783,Z2030,Z2030⟩,Z3503⟩,⟨⟨Z556,(R (R (R Z5497 u60 60) u91 91) u124 124),Z556,Z556⟩,⟨Z1461,Z7192,Z1461,Z1461⟩,(R (R Z2318 u46 46) u61 61),Z3710⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4191,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z787 96),Z6783,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R Z1814 u115 115),Z7469,(R Z1814 u115 115),(R Z1814 u115 115)⟩,(R Z2769 u125 125)⟩,⟨⟨Z266,(R (R (R Z4724 u56 56) u60 60) u124 124),Z266,Z266⟩,⟨Z990,Z6900,Z990,Z990⟩,⟨Z1937,Z7622,Z1937,Z1937⟩,Z3359⟩,⟨⟨(R u1 Z398 1),(R (R Z5129 u84 84) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),Z7047,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),(R Z7838 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3550⟩,⟨⟨Z620,Z5668,Z620,Z620⟩,⟨(R Z1579 u63 63),Z7227,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u126 Z2393 126),Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4362 u60 60) u91 91) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,Z6817,Z882,Z882⟩,⟨Z1830,Z7508,Z1830,Z1830⟩,Z2838⟩,⟨⟨(R u7 Z305 7),(R (R Z4764 u76 76) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1064,Z6925,Z1064,Z1064⟩,⟨Z1963,Z7673,Z1963,Z1963⟩,Z3417⟩,⟨⟨Z473,(R (R (R (R Z5190 u56 56) u60 60) u84 84) u124 124),Z473,Z473⟩,⟨Z1224,Z7096,Z1224,Z1224⟩,(R (R Z2183 u105 105) u122 122),Z3596⟩,⟨⟨Z651,(R (R (R Z5759 u60 60) u107 107) u124 124),Z651,Z651⟩,⟨(R u1 Z1663 1),Z7280,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u64 (R u48 Z2471 48) 64),Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4508 u60 60) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,Z6857,Z919,Z919⟩,⟨Z1857,Z7557,Z1857,Z1857⟩,Z2920⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4881 u60 60) u76 76) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,Z6960,Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z7743,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3449⟩,⟨⟨Z515,(R (R Z5371 u60 60) u124 124),Z515,Z515⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z7148,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,(R u48 Z2247 48),Z3649⟩,⟨⟨Z691,(R (R Z5858 u60 60) u124 124),Z691,Z691⟩,⟨Z1735,Z7320,Z1735,Z1735⟩,(R (R (R Z2607 u113 113) u116 116) u122 122),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4115 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z736 71),Z6748,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1763,Z7417,Z1763,Z1763⟩,Z2719⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4685 u60 60) u124 124),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z978,Z6888,Z978,Z978⟩,⟨Z1909,Z7596,Z1909,Z1909⟩,Z3321⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5054 u56 56) u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),Z7017,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2059,Z7799,Z2059,Z2059⟩,Z3515⟩,⟨⟨Z560,(R (R Z5530 u60 60) u124 124),Z560,Z560⟩,⟨(R (R Z1472 u30 30) u61 61),Z7202,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2325,Z3716⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4243 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z6795,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z7489,Z1818,Z1818⟩,(R u126 Z2803 126)⟩,⟨⟨Z270,(R Z4741 u76 76),Z270,Z270⟩,⟨Z1023,Z6905,Z1023,Z1023⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7628 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3376⟩,⟨⟨(R u65 Z424 65),(R (R Z5135 u56 56) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1183,Z7055,Z1183,Z1183⟩,⟨(R u57 Z2100 57),(R Z7848 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3568⟩,⟨⟨Z628,(R (R Z5696 u60 60) u124 124),Z628,Z628⟩,⟨(R u127 (R u96 Z1588 96) 127),Z7253,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,(R u48 Z2402 48),Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4408,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,(R Z6827 u116 116),Z897,Z897⟩,⟨Z1834,Z7518,Z1834,Z1834⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨(R u7 Z312 7),(R (R (R (R Z4811 u60 60) u76 76) u91 91) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1073,Z6936,Z1073,Z1073⟩,⟨Z1969,(R Z7683 u116 116),Z1969,Z1969⟩,Z3425⟩,⟨⟨Z485,(R (R Z5256 u60 60) u124 124),Z485,Z485⟩,⟨(R u57 Z1242 57),Z7103,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2188 u122 122),Z3611⟩,⟨⟨Z657,(R (R Z5784 u60 60) u124 124),Z657,Z657⟩,⟨(R u65 Z1692 65),Z7289,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u48 (R Z2476 u46 46) 48),Z3809⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4546 u60 60) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z938,Z6864,Z938,Z938⟩,⟨Z1866,(R Z7566 u116 116),Z1866,Z1866⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z4901 u56 56) u60 60) u76 76) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1112,(R Z6969 u116 116),Z1112,Z1112⟩,⟨(R u7 Z1996 7),Z7751,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3456⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5406 u60 60) u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1349,Z7159,Z1349,Z1349⟩,(R u48 Z2260 48),Z3665⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5869 u56 56) u60 60) u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1741,Z7333,Z1741,Z1741⟩,(R (R Z2612 u116 116) u122 122),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4131 u84 84) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z745 71),Z6757,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1782,Z7437,Z1782,Z1782⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4703 u60 60) u115 115) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,Z6892,Z982,Z982⟩,⟨Z1920,Z7605,Z1920,Z1920⟩,Z3328⟩,⟨⟨(R u71 Z367 71),(R (R Z5068 u84 84) u115 115),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),Z7028,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2072,(R Z7813 u116 116),Z2072,Z2072⟩,Z3524⟩,⟨⟨Z564,(R (R (R Z5557 u60 60) u107 107) u124 124),Z564,Z564⟩,⟨(R (R Z1497 u94 94) u125 125),Z7207,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2344 u105 105) u125 125),Z3725⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4291,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),Z6802,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,Z7494,Z1822,Z1822⟩,(R u126 Z2812 126)⟩,⟨⟨Z293,(R (R (R Z4753 u76 76) u84 84) u91 91),Z293,Z293⟩,⟨Z1044,Z6911,Z1044,Z1044⟩,⟨Z1954,Z7636,Z1954,Z1954⟩,Z3384⟩,⟨⟨Z453,(R (R (R Z5146 u60 60) u84 84) u124 124),Z453,Z453⟩,⟨(R (R Z1206 u32 32) u56 56),Z7068,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,(R (R Z2157 u46 46) u58 58),Z3574⟩,⟨⟨Z635,(R (R Z5715 u60 60) u124 124),Z635,Z635⟩,⟨(R u96 Z1638 96),Z7265,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u127 Z2441 127),Z3782⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4416 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,(R Z6837 u116 116),Z909,Z909⟩,⟨Z1838,Z7528,Z1838,Z1838⟩,(R u127 Z2859 127)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4847 u60 60) u76 76) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1077,Z6947,Z1077,Z1077⟩,⟨Z1974,Z7713,Z1974,Z1974⟩,Z3433⟩,⟨⟨(R Z489 u76 76),(R (R Z5290 u60 60) u124 124),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7122,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2204,Z3633⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z5809 u60 60) u107 107) u115 115) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1714,Z7297,Z1714,Z1714⟩,(R u57 Z2522 57),Z3824⟩⟩,⟨⟨⟨Z158,(R (R Z4583 u60 60) u124 124),Z158,Z158⟩,⟨Z943,Z6870,Z943,Z943⟩,⟨(R Z1870 u116 116),Z7578,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z4935 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1121,Z6978,Z1121,Z1121⟩,⟨(R u71 Z2012 71),(R Z7757 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3471⟩,⟨⟨Z548,(R Z5423 u91 91),Z548,Z548⟩,⟨Z1394,(R Z7168 u116 116),Z1394,Z1394⟩,(R (R (R (R Z2291 u76 76) u107 107) u112 112) u124 124),Z3677⟩,⟨⟨Z705,Z6723,Z705,Z705⟩,⟨Z1749,Z7337,Z1749,Z1749⟩,Z2623,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4042 u60 60) u76 76) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z716 7),Z6731,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1754,Z7378,Z1754,Z1754⟩,(R Z2639 u59 59)⟩,⟨⟨Z165,(R (R (R Z4615 u60 60) u107 107) u124 124),Z165,Z165⟩,⟨Z971,(R Z6879 u116 116),Z971,Z971⟩,⟨Z1893,Z7589,Z1893,Z1893⟩,(R u127 (R u123 Z3255 123) 127)⟩,⟨⟨(R u7 Z340 7),(R (R Z5010 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1128 u94 94),Z6995,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2021 71),(R Z7768 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3498⟩,⟨⟨Z553,(R (R (R (R Z5479 u60 60) u91 91) u107 107) u124 124),Z553,Z553⟩,⟨(R Z1415 u32 32),Z7176,(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2310,Z3694⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4179 u56 56) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z758,Z6766,Z758,Z758⟩,⟨Z1791,Z7461,Z1791,Z1791⟩,Z2761⟩,⟨⟨Z247,(R (R Z4716 u60 60) u124 124),Z247,Z247⟩,⟨Z987,Z6897,Z987,Z987⟩,⟨Z1925,(R Z7616 u116 116),Z1925,Z1925⟩,Z3353⟩,⟨⟨Z387,(R (R (R Z5113 u60 60) u84 84) u124 124),Z387,Z387⟩,⟨(R u71 Z1167 71),Z7040,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u112 112),Z7826,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3545⟩,⟨⟨Z599,(R (R (R Z5584 u56 56) u60 60) u124 124),Z599,Z599⟩,⟨(R Z1574 u32 32),Z7220,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u126 Z2382 126),Z3738⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4307 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z875,Z6812,Z875,Z875⟩,⟨Z1827,Z7503,Z1827,Z1827⟩,Z2821⟩,⟨⟨Z298,(R (R Z4760 u76 76) u84 84),Z298,Z298⟩,⟨Z1053,Z6919,Z1053,Z1053⟩,⟨Z1960,Z7654,Z1960,Z1960⟩,Z3412⟩,⟨⟨Z465,(R (R (R Z5181 u60 60) u84 84) u124 124),Z465,Z465⟩,⟨(R u96 Z1217 96),Z7078,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2175,Z3593⟩,⟨⟨Z647,(R (R (R Z5745 u60 60) u115 115) u124 124),Z647,Z647⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z7276 u116 116),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,(R u64 (R u48 Z2462 48) 64),Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4494 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z914 u84 84),(R Z6846 u116 116),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1851,Z7547,Z1851,Z1851⟩,Z2907⟩,⟨⟨(R u71 Z324 71),(R Z4862 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6957 u116 116),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z7739 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3445⟩,⟨⟨Z509,(R (R (R Z5325 u60 60) u91 91) u124 124),Z509,Z509⟩,⟨Z1328,Z7141,Z1328,Z1328⟩,(R u48 Z2243 48),Z3644⟩,⟨⟨Z683,(R (R Z5833 u60 60) u124 124),Z683,Z683⟩,⟨Z1729,Z7308,Z1729,Z1729⟩,(R (R Z2585 u54 54) u58 58),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4082,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z723 7),Z6738,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,Z7407,Z1760,Z1760⟩,Z2682⟩,⟨⟨(R Z190 u84 84),(R (R Z4643 u60 60) u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z975,Z6885,Z975,Z975⟩,⟨Z1899,Z7593,Z1899,Z1899⟩,Z3317⟩,⟨⟨(R u7 Z344 7),(R (R Z5045 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),Z7005,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 Z2041 48),Z7787,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3505⟩,⟨⟨Z557,(R (R (R (R Z5501 u60 60) u91 91) u115 115) u124 124),Z557,Z557⟩,⟨Z1464,Z7195,Z1464,Z1464⟩,(R (R Z2319 u46 46) u61 61),Z3712⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4208,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z798 96),Z6789,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z7472 u116 116),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R (R Z2770 u113 113) u125 125)⟩,⟨⟨Z267,(R (R Z4736 u76 76) u91 91),Z267,Z267⟩,⟨Z992,Z6901,Z992,Z992⟩,⟨(R (R Z1945 u46 46) u54 54),Z7623,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3372⟩,⟨⟨(R u1 Z402 1),(R Z5132 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1174 71),Z7049,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R Z7842 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3563⟩,⟨⟨Z621,(R (R Z5670 u60 60) u124 124),Z621,Z621⟩,⟨(R u96 Z1581 96),Z7232,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u126 Z2394 126),Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4364 u60 60) u91 91) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z885,Z6819,Z885,Z885⟩,⟨Z1831,Z7509,Z1831,Z1831⟩,(R (R Z2846 u56 56) u63 63)⟩,⟨⟨(R u7 Z306 7),(R (R (R (R Z4766 u60 60) u76 76) u84 84) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1067,Z6926,Z1067,Z1067⟩,⟨Z1965,Z7675,Z1965,Z1965⟩,Z3420⟩,⟨⟨Z476,(R (R Z5206 u60 60) u124 124),Z476,Z476⟩,⟨(R u96 Z1228 96),Z7097,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R (R Z2185 u105 105) u122 122),Z3606⟩,⟨⟨Z652,(R (R Z5766 u60 60) u124 124),Z652,Z652⟩,⟨(R u1 Z1666 1),Z7283,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u48 Z2472 48),Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4531,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,Z6858,Z924,Z924⟩,⟨Z1859,(R Z7559 u116 116),Z1859,Z1859⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4892 u60 60) u76 76) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1106,Z6961,Z1106,Z1106⟩,⟨(R u7 Z1992 7),(R Z7746 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3451⟩,⟨⟨Z518,(R (R Z5380 u60 60) u124 124),Z518,Z518⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z7150 u116 116),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u48 Z2249 48),Z3651⟩,⟨⟨Z693,(R (R (R Z5860 u56 56) u60 60) u124 124),Z693,Z693⟩,⟨Z1736,Z7322,Z1736,Z1736⟩,(R (R (R Z2608 u113 113) u116 116) u122 122),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4116 u60 60) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z739 71),Z6749,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1764,(R Z7421 u116 116),Z1764,Z1764⟩,Z2735⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4686 u60 60) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z979,Z6889,Z979,Z979⟩,⟨Z1911,Z7599,Z1911,Z1911⟩,Z3322⟩,⟨⟨(R u71 Z364 71),(R (R Z5058 u84 84) u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R Z7020 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2062,(R Z7801 u116 116),Z2062,Z2062⟩,Z3517⟩,⟨⟨Z561,(R (R Z5540 u60 60) u124 124),Z561,Z561⟩,⟨Z1487,Z7203,Z1487,Z1487⟩,Z2330,Z3718⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4246 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z6796,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,Z7490,Z1819,Z1819⟩,(R u126 Z2806 126)⟩,⟨⟨Z272,(R (R Z4746 u76 76) u115 115),Z272,Z272⟩,⟨Z1028,Z6906,Z1028,Z1028⟩,⟨Z1951,Z7629,Z1951,Z1951⟩,Z3378⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R (R Z5136 u60 60) u84 84) u124 124),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1194,Z7056,Z1194,Z1194⟩,⟨(R u57 Z2102 57),(R Z7851 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3569⟩,⟨⟨Z629,(R (R (R Z5700 u60 60) u115 115) u124 124),Z629,Z629⟩,⟨(R u127 (R u96 Z1589 96) 127),(R Z7255 u116 116),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,(R u48 Z2403 48),Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4411 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z899,Z6829,Z899,Z899⟩,⟨Z1835,(R Z7520 u116 116),Z1835,Z1835⟩,(R u127 Z2853 127)⟩,⟨⟨(R u7 Z315 7),(R (R Z4823 u56 56) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1074,Z6939,Z1074,Z1074⟩,⟨Z1971,(R Z7695 u116 116),Z1971,Z1971⟩,Z3427⟩,⟨⟨Z486,(R (R Z5266 u60 60) u124 124),Z486,Z486⟩,⟨(R u57 Z1248 57),(R Z7105 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2194,Z3613⟩,⟨⟨Z663,(R (R (R Z5786 u56 56) u60 60) u124 124),Z663,Z663⟩,⟨(R u65 Z1698 65),Z7294,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2509 57),Z3818⟩⟩,⟨⟨⟨Z141,(R (R Z4548 u60 60) u124 124),Z141,Z141⟩,⟨Z940,Z6865,Z940,Z940⟩,⟨(R Z1867 u116 116),Z7568,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R u71 Z332 71),(R Z4909 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z6972,Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z7752 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3458⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z5410 u60 60) u115 115) u124 124),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1358,Z7160,Z1358,Z1358⟩,(R Z2266 u60 60),Z3670⟩,⟨⟨(R Z702 u94 94),Z6713,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1743,Z7334,Z1743,Z1743⟩,Z2616,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4143 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z746 71),Z6759,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,Z7446,Z1787,Z1787⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4704 u60 60) u115 115) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z983,Z6893,Z983,Z983⟩,⟨Z1921,Z7608,Z1921,Z1921⟩,Z3337⟩,⟨⟨(R u71 Z368 71),(R (R Z5070 u56 56) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),Z7031,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2075,(R Z7821 u116 116),Z2075,Z2075⟩,Z3527⟩,⟨⟨Z565,(R (R Z5564 u60 60) u124 124),Z565,Z565⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z7208,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R Z2345 u125 125),Z3732⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4299,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R Z6804 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,Z7495,Z1823,Z1823⟩,(R u126 Z2813 126)⟩,⟨⟨Z294,(R (R Z4754 u76 76) u84 84),Z294,Z294⟩,⟨Z1046,Z6912,Z1046,Z1046⟩,⟨Z1955,Z7637,Z1955,Z1955⟩,Z3385⟩,⟨⟨Z456,(R Z5151 u84 84),Z456,Z456⟩,⟨(R (R Z1207 u32 32) u56 56),Z7069,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,(R (R Z2159 u46 46) u58 58),Z3578⟩,⟨⟨Z637,(R (R (R Z5723 u60 60) u107 107) u124 124),Z637,Z637⟩,⟨(R u96 Z1640 96),Z7266,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u127 Z2443 127),Z3783⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4472,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z910,Z6840,Z910,Z910⟩,⟨Z1845,(R Z7529 u116 116),Z1845,Z1845⟩,(R u127 Z2860 127)⟩,⟨⟨(R u71 Z319 71),(R Z4849 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,Z6949,Z1079,Z1079⟩,⟨Z1975,(R Z7716 u116 116),Z1975,Z1975⟩,Z3437⟩,⟨⟨(R Z490 u76 76),(R (R Z5301 u60 60) u124 124),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1311 u30 30) u58 58),Z7124,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2207,Z3635⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5812 u60 60) u107 107) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1720,Z7298,Z1720,Z1720⟩,Z2560,Z3825⟩⟩,⟨⟨⟨Z161,(R (R Z4584 u60 60) u124 124),Z161,Z161⟩,⟨(R (R Z964 u84 84) u91 91),(R Z6872 u116 116),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1871,Z7582,Z1871,Z1871⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z336 7),(R (R Z4950 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1123 u94 94),Z6986,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2013 71),(R Z7761 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3472⟩,⟨⟨Z549,(R (R (R Z5429 u60 60) u91 91) u124 124),Z549,Z549⟩,⟨Z1396,Z7169,Z1396,Z1396⟩,(R (R (R Z2292 u76 76) u107 107) u124 124),Z3679⟩,⟨⟨(R u7 Z707 7),Z6725,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1750,Z7338,Z1750,Z1750⟩,Z2625,(R Z3973 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4043 u60 60) u76 76) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z719 7),Z6733,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1755,Z7399,Z1755,Z1755⟩,Z2669⟩,⟨⟨Z166,(R (R (R Z4616 u60 60) u107 107) u124 124),Z166,Z166⟩,⟨Z972,Z6880,Z972,Z972⟩,⟨Z1894,Z7590,Z1894,Z1894⟩,(R u127 (R u123 Z3256 123) 127)⟩,⟨⟨(R u7 Z341 7),(R (R Z5019 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,Z6996,Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z7777,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3500⟩,⟨⟨Z554,(R (R (R Z5486 u60 60) u91 91) u124 124),Z554,Z554⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u91 91) u124 124),Z7179,(R (R (R (R Z1444 u76 76) u84 84) u91 91) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u91 91) u124 124)⟩,Z2313,Z3696⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4182 u60 60) u84 84) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u48 Z771 48),Z6767,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1792,Z7464,Z1792,Z1792⟩,(R (R Z2766 u113 113) u125 125)⟩,⟨⟨Z262,(R (R (R Z4722 u56 56) u60 60) u124 124),Z262,Z262⟩,⟨Z988,Z6898,Z988,Z988⟩,⟨Z1928,Z7619,Z1928,Z1928⟩,Z3355⟩,⟨⟨(R u1 Z389 1),(R Z5127 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z7041,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u112 112),(R Z7828 u116 116),(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3546⟩,⟨⟨Z602,(R (R Z5661 u60 60) u124 124),Z602,Z602⟩,⟨(R (R Z1577 u32 32) u63 63),Z7223,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,(R u126 Z2384 126),Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4308 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z877,Z6814,Z877,Z877⟩,⟨Z1828,Z7506,Z1828,Z1828⟩,Z2825⟩,⟨⟨(R u7 Z302 7),(R (R Z4762 u76 76) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1054,Z6920,Z1054,Z1054⟩,⟨Z1961,Z7668,Z1961,Z1961⟩,Z3413⟩,⟨⟨Z466,(R (R (R (R Z5185 u60 60) u84 84) u115 115) u124 124),Z466,Z466⟩,⟨(R u96 Z1222 96),(R Z7080 u116 116),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2177,Z3594⟩,⟨⟨Z649,(R (R Z5748 u60 60) u124 124),Z649,Z649⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z7278,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,(R u48 Z2463 48),Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4500,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,Z6847,Z915,Z915⟩,⟨Z1853,(R Z7550 u116 116),Z1853,Z1853⟩,Z2908⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4866 u60 60) u76 76) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6958,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z7741,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3446⟩,⟨⟨Z512,(R (R Z5338 u60 60) u124 124),Z512,Z512⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),Z7146,(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R (R Z1336 u89 89) u94 94) u122 122)⟩,Z2244,Z3645⟩,⟨⟨Z685,(R (R (R Z5835 u56 56) u60 60) u124 124),Z685,Z685⟩,⟨Z1732,Z7311,Z1732,Z1732⟩,(R (R Z2586 u54 54) u58 58),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4111 u56 56),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z725 7),Z6744,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,Z7413,Z1761,Z1761⟩,(R Z2689 u56 56)⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4644 u60 60) u124 124),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z976,Z6886,Z976,Z976⟩,⟨Z1902,Z7594,Z1902,Z1902⟩,Z3318⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5049 u60 60) u115 115) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),Z7009,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u56 56),(R Z7792 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3506⟩,⟨⟨Z558,(R (R (R Z5504 u60 60) u91 91) u124 124),Z558,Z558⟩,⟨(R (R Z1469 u30 30) u61 61),Z7198,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2320 u46 46) u61 61),Z3713⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4211,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z6791 u116 116),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R (R Z1816 u107 107) u115 115),Z7475,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,(R (R Z2771 u113 113) u125 125)⟩,⟨⟨Z268,(R Z4739 u76 76),Z268,Z268⟩,⟨Z994,Z6903,Z994,Z994⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7625 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3373⟩,⟨⟨(R u65 Z415 65),(R (R Z5133 u84 84) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R Z7051 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z7843,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3564⟩,⟨⟨Z625,(R (R (R Z5678 u60 60) u107 107) u124 124),Z625,Z625⟩,⟨(R u96 Z1582 96),Z7234,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R Z2396 u112 112),Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4376,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z887,Z6823,Z887,Z887⟩,⟨Z1832,Z7512,Z1832,Z1832⟩,(R Z2848 u56 56)⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4782 u60 60) u76 76) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1070,Z6928,Z1070,Z1070⟩,⟨Z1966,(R Z7676 u116 116),Z1966,Z1966⟩,Z3422⟩,⟨⟨Z483,(R (R (R Z5220 u60 60) u91 91) u124 124),Z483,Z483⟩,⟨(R Z1231 u84 84),Z7100,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R (R Z2186 u105 105) u122 122),Z3609⟩,⟨⟨Z653,(R (R Z5777 u60 60) u124 124),Z653,Z653⟩,⟨(R u1 Z1672 1),(R Z7285 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u64 (R u48 Z2473 48) 64),Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4539,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,Z6859,Z926,Z926⟩,⟨Z1862,Z7561,Z1862,Z1862⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z4896 u60 60) u76 76) u115 115) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,Z6964,Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z7749,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3454⟩,⟨⟨Z519,(R (R (R Z5388 u60 60) u107 107) u124 124),Z519,Z519⟩,⟨Z1346,(R Z7156 u116 116),Z1346,Z1346⟩,(R u48 Z2253 48),Z3661⟩,⟨⟨Z696,(R (R (R Z5864 u60 60) u115 115) u124 124),Z696,Z696⟩,⟨Z1738,Z7326,Z1738,Z1738⟩,(R (R (R Z2610 u113 113) u116 116) u122 122),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4123 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z740 71),Z6754,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,Z7427,Z1765,Z1765⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4688 u60 60) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z980,Z6890,Z980,Z980⟩,⟨Z1914,Z7601,Z1914,Z1914⟩,Z3323⟩,⟨⟨(R u71 Z365 71),(R (R Z5064 u84 84) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R Z7025 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2068,Z7808,Z2068,Z2068⟩,Z3519⟩,⟨⟨Z562,(R Z5548 u56 56),Z562,Z562⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z7204,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,Z2336,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4248 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),Z6798,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,Z7491,Z1820,Z1820⟩,(R u126 Z2807 126)⟩,⟨⟨Z284,(R (R (R Z4749 u60 60) u76 76) u124 124),Z284,Z284⟩,⟨Z1030,Z6909,Z1030,Z1030⟩,⟨Z1952,(R Z7632 u116 116),Z1952,Z1952⟩,Z3380⟩,⟨⟨Z440,(R Z5138 u84 84),Z440,Z440⟩,⟨(R Z1203 u32 32),Z7058,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2136,Z3570⟩,⟨⟨Z631,(R (R Z5703 u60 60) u124 124),Z631,Z631⟩,⟨(R u127 Z1595 127),Z7261,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u48 Z2405 48),Z3778⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4414 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,Z6833,Z907,Z907⟩,⟨Z1836,Z7523,Z1836,Z1836⟩,Z2854⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4824 u60 60) u76 76) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1075,Z6942,Z1075,Z1075⟩,⟨Z1972,Z7698,Z1972,Z1972⟩,Z3428⟩,⟨⟨(R Z487 u76 76),(R (R Z5275 u60 60) u124 124),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u57 Z1250 57),Z7112,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2196,Z3620⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5794 u60 60) u107 107) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1706 u105 105) u113 113),Z7295,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u57 Z2512 57),Z3821⟩⟩,⟨⟨⟨Z155,(R Z4579 u56 56),Z155,Z155⟩,⟨Z941,(R Z6867 u116 116),Z941,Z941⟩,⟨(R Z1868 u116 116),Z7572,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z333 71),(R (R Z4918 u56 56) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1115,Z6974,Z1115,Z1115⟩,⟨(R u71 Z2007 71),Z7753,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3469⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z5413 u60 60) u124 124),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1363 u59 59),Z7163,(R Z1363 u59 59),(R Z1363 u59 59)⟩,(R (R (R Z2289 u107 107) u112 112) u124 124),Z3671⟩,⟨⟨(R Z703 u94 94),Z6718,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1744,Z7335,Z1744,Z1744⟩,Z2619,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4167 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z748 71),Z6760,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,Z7449,Z1788,Z1788⟩,Z2748⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4711 u56 56),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z984,Z6894,Z984,Z984⟩,⟨Z1922,Z7612,Z1922,Z1922⟩,Z3339⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5071 u60 60) u84 84) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),(R Z7032 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u112 112),Z7822,(R Z2077 u112 112),(R Z2077 u112 112)⟩,Z3530⟩,⟨⟨Z566,(R (R Z5575 u60 60) u124 124),Z566,Z566⟩,⟨Z1553,Z7211,Z1553,Z1553⟩,(R (R Z2346 u105 105) u125 125),Z3733⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4303 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),Z6806,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,Z7497,Z1824,Z1824⟩,(R u126 Z2815 126)⟩,⟨⟨Z295,(R (R Z4756 u76 76) u84 84),Z295,Z295⟩,⟨Z1047,Z6913,Z1047,Z1047⟩,⟨Z1956,Z7639,Z1956,Z1956⟩,Z3386⟩,⟨⟨Z459,(R (R (R Z5155 u60 60) u84 84) u124 124),Z459,Z459⟩,⟨(R (R Z1208 u32 32) u56 56),Z7072,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,(R (R Z2161 u46 46) u58 58),Z3579⟩,⟨⟨Z641,(R (R Z5730 u60 60) u124 124),Z641,Z641⟩,⟨(R u96 Z1649 96),Z7267,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2449 u107 107) u112 112),Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4473,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z911 u84 84),Z6842,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1846,Z7530,Z1846,Z1846⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 Z320 71),(R (R Z4850 u76 76) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1082,Z6952,Z1082,Z1082⟩,⟨Z1976,Z7719,Z1976,Z1976⟩,Z3439⟩,⟨⟨(R Z492 u76 76),(R (R (R Z5305 u60 60) u115 115) u124 124),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1312 u58 58),(R Z7126 u116 116),(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R Z2210 u59 59),Z3637⟩,⟨⟨Z679,(R (R (R (R Z5814 u56 56) u60 60) u107 107) u124 124),Z679,Z679⟩,⟨Z1723,Z7300,Z1723,Z1723⟩,Z2576,Z3830⟩⟩,⟨⟨⟨Z162,(R (R Z4611 u56 56) u107 107),Z162,Z162⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),Z6874,(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨Z1873,Z7584,Z1873,Z1873⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4964 u60 60) u91 91) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1124 u94 94),Z6988,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2016 71),Z7763,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3477⟩,⟨⟨Z550,(R (R (R Z5452 u60 60) u91 91) u124 124),Z550,Z550⟩,⟨Z1397,Z7173,Z1397,Z1397⟩,(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124),Z3689⟩,⟨⟨(R u7 Z710 7),Z6726,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1751,Z7358,Z1751,Z1751⟩,Z2632,(R (R Z3990 u76 76) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32043 ok32043)
