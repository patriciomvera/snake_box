import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s31987 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117019160754192486) (lf 155653) (lf 155653)) (node (lf 58827831877675) (lf 918834384642506806) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 1103472078591655956) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090855) (lf 693631314334793740) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7526974222789667537028) (lf 1053928083168247836) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824083) (lf 1053952271081603136) (lf 12550824083) (lf 12550824083)) (node (lf 14430134423) (lf 1103483074513403936) (lf 14430134423) (lf 14430134423)) (node (lf 136905708437736) (lf 882786896194338836) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 118209782210711) (lf 131954818023496) (lf 118209782210711) (lf 118209782210711)) (node (lf 102816351084699) (lf 1117002667207360584) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245099679) (lf 1103489672657010736) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211553) (lf 855771896036704288) (lf 3211553) (lf 3211553))) (node (node (lf 10805829783) (lf 1008900882987483180) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342661) (lf 1117021358905032810) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007335) (lf 666607517010395144) (lf 15504007335) (lf 15504007335)) (node (lf 3375461) (lf 7231952435987167510576) (lf 3375461) (lf 3375461)))) (node (node (node (lf 873787397950750852) (lf 8486276978811053899804) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1351104630041640972) (lf 9150503894947532996662) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1062970472097415308) (lf 1130488178931875862) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1085498367919587504) (lf 765688908372852748) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879587985) (lf 136350985551916) (lf 11879587985) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 1008926169741606976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691792317210438565960) (lf 1103475378200330276) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1126034063100707004) (lf 7010591492808599076886) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 101165808402568) (lf 125358687682646) (lf 101165808402568) (lf 101165808402568)) (node (lf 69823350956091) (lf 8265105231896812109908) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025212065) (lf 1130511271360757822) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359031) (lf 7453277329477995986980) (lf 3359031) (lf 3359031))) (node (node (lf 123705863954589) (lf 9150422829054728552500) (lf 123705863954589) (lf 123705863954589)) (node (lf 14430101705) (lf 1103478674856214536) (lf 14430101705) (lf 14430101705)) (node (lf 13282196226605860044872) (lf 765686709349597192) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3482023) (lf 8781505964177399201848) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 837755301054070812) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 8855491097756464660534) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396716473473078755400) (lf 137998776270870) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2023603) (lf 8560199054298754662412) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 128651317035072) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 1103475378334548006) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 8781370839695903424538) (lf 3260675) (lf 3260675))) (node (node (lf 6862900449933387776138) (lf 128658296356966) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35737953509409) (lf 8855446081551400173658) (lf 35737953509409) (lf 35737953509409)) (node (lf 15504007331) (lf 1103512763743715396) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 999889283538616356) (lf 3244363) (lf 3244363))) (node (node (lf 11476983971) (lf 9150503893848021368884) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 1103512759717183496) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076604459) (lf 8560199052099731406856) (lf 61030076604459) (lf 61030076604459)) (node (lf 11543863340) (lf 882809986475393086) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1663115) (lf 8265060165114212745244) (lf 1663115) (lf 1663115)) (node (lf 16107577516) (lf 918836587021303866) (lf 16107577516) (lf 16107577516)) (node (lf 48933972254741) (lf 1103486372645683226) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 7010483405318030360596) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295670933) (lf 13690830912) (lf 14295670933) (lf 14295670933)) (node (lf 1405189058262908980) (lf 9150548940839411433544) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 14832738461) (lf 1103512761730449446) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 999883785980543002) (lf 3162391) (lf 3162391))) (node (node (lf 86322065875085) (lf 918828887084367916) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530236715075) (lf 1053965466563592288) (lf 55530236715075) (lf 55530236715075)) (node (lf 9003056068993060733092) (lf 1130531064717836382) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178841) (lf 882796792335859750) (lf 3178841) (lf 3178841))) (node (node (lf 810742502000967812) (lf 8855491096656953032756) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1486246157188956235) (lf 1103486371706159116) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 15906726093) (lf 7231790286609372577804) (lf 15906726093) (lf 15906726093)) (node (lf 102263910039610) (lf 1044946171204403274) (lf 102263910039610) (lf 102263910039610))))) (node (node (node (node (lf 548883) (lf 98966515908636) (lf 548883) (lf 548883)) (node (lf 129205167038635) (lf 1008906378532094006) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495237412451287052) (lf 1103478675661520916) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131957436268750) (lf 7231844329804901122060) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1187979) (lf 98967589650476) (lf 1187979) (lf 1187979)) (node (lf 1387139475112869924) (lf 1008918473160097856) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16577650839) (lf 1103492970118201376) (lf 16577650839) (lf 16577650839)) (node (lf 2056427) (lf 999880487445594132) (lf 2056427) (lf 2056427))) (node (node (lf 12416376981) (lf 119860458373196) (lf 12416376981) (lf 12416376981)) (node (lf 9224218816401005428890) (lf 9150566957436944203852) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1008928926708908190) (lf 134701986283568) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195173) (lf 1044923081460219936) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 1080958477025542188) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 1103463281693196296) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394278) (lf 6051225685288554807304) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506533) (lf 8560118009296671146032) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483101701) (lf 810733699129049116) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 954863185017077814) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827023) (lf 1103473178237517846) (lf 1827023) (lf 1827023)) (node (lf 811091) (lf 8560081960708442816524) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 109963242962996) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 1026943867054456896) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691900407449987481672) (lf 1103483074781839396) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1040497) (lf 855766398478565398) (lf 1040497) (lf 1040497))) (node (node (lf 1270046982634954770) (lf 123159932829786) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 69823216705591) (lf 1008922873220038740) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101313184) (lf 138001460625470) (lf 15101313184) (lf 15101313184)) (node (lf 3440955) (lf 8560081973902582349860) (lf 3440955) (lf 3440955))) (node (node (lf 123705863938193) (lf 954862082686713908) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503843523) (lf 1130507969201946632) (lf 15503843523) (lf 15503843523)) (node (lf 128108608659657) (lf 828737104132898824) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506547) (lf 8191237175415384080440) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221666949) (lf 1026906483658850332) (lf 13221666949) (lf 13221666949)) (node (lf 909361) (lf 1116992771602710582) (lf 909361) (lf 909361)) (node (lf 6107619411) (lf 1103509462121775126) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 1044912086343942156) (lf 1859795) (lf 1859795))) (node (node (lf 10182981046450943836164) (lf 123157516910646) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 7822338331533634011208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 1130504672680280102) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260681) (lf 6789149501329412243482) (lf 3260681) (lf 3260681))) (node (node (lf 8043618172539877081226) (lf 131957099724906) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 8855473103149164445786) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 1130525565817438282) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 7010591501604692099110) (lf 3490125) (lf 3490125))) (node (node (lf 15235113123) (lf 8265105214304626065460) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 1130485979237498892) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630361895557480490) (lf 999873890375893000) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 14362435670) (lf 999903577189843006) (lf 14362435670) (lf 14362435670)))) (node (node (node (lf 1207006483456303108) (lf 8265096193911231774748) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1466419) (lf 8265123232001670463546) (lf 1466419) (lf 1466419)) (node (lf 1531272257522401300) (lf 134700509823002) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130775) (lf 8781370836397368541204) (lf 16712130775) (lf 16712130775))) (node (node (lf 152835740327954) (lf 15033172032) (lf 152835740327954) (lf 152835740327954)) (node (lf 16711622837) (lf 981894678385999944) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 1130507971483648042) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 7453223284083444187168) (lf 3293463) (lf 3293463))) (node (node (lf 88521223348365) (lf 1080958476085624876) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 8855473108646722584676) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 5903588682303826657288) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342681) (lf 7010555475006696325162) (lf 3342681) (lf 3342681))) (node (node (lf 8412526040113556504708) (lf 1116991672091082804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410282221763) (lf 1130514566540247052) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177901) (lf 8191020978444014092300) (lf 16175177901) (lf 16175177901)) (node (lf 119856096297024) (lf 1071984262045827160) (lf 119856096297024) (lf 119856096297024))))) (node (node (node (node (lf 1335429) (lf 116558702215196) (lf 1335429) (lf 1335429)) (node (lf 1053944578930204810) (lf 1116992771199598646) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 130305886871693) (lf 1103489670777962516) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856913489) (lf 7010501415318493364236) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695883) (lf 116559775957036) (lf 1695883) (lf 1695883)) (node (lf 101716973740181) (lf 981901273039798336) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882133) (lf 134700912541728) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056413) (lf 7010456384819777716246) (lf 2056413) (lf 2056413))) (node (node (lf 10805747849) (lf 13691240524) (lf 10805747849) (lf 10805747849)) (node (lf 12685107357) (lf 1008918475173527628) (lf 12685107357) (lf 12685107357)) (node (lf 53332690018385) (lf 1130507972423172152) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 7010528450110397169700) (lf 3260711) (lf 3260711))) (node (node (lf 14966841503) (lf 7527091336166825705524) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 1103469878763061256) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273498697) (lf 6051252706886319079432) (lf 57731273498697) (lf 57731273498697)) (node (lf 3228009) (lf 882802289893998640) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4630618117) (lf 819740898383806492) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511117) (lf 981884782781349942) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843418185) (lf 1130500273559961622) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023669) (lf 828739302619283468) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 123157382692916) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 1117015860944044096) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1558297154224275482) (lf 1103492970386636836) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 991329) (lf 909809593470238742) (lf 991329) (lf 991329))) (node (node (lf 120407194837147) (lf 126458870415456) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819316918) (lf 9150666041026793046100) (lf 12819316918) (lf 12819316918)) (node (lf 7181475939) (lf 1130525565012131902) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 828752497295687716) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 1053941275965259828) (lf 2617548835) (lf 2617548835)) (node (lf 126457663258818) (lf 1130514566271811592) (lf 126457663258818) (lf 126457663258818)) (node (lf 136905372803301) (lf 7453367386077380771848) (lf 136905372803301) (lf 136905372803301)) (node (lf 3219847) (lf 8560199078488010473528) (lf 3219847) (lf 3219847)))) (node (node (node (lf 145140366778372) (lf 85770363207708) (lf 145140366778372) (lf 145140366778372)) (node (lf 516135) (lf 963872580610555962) (lf 516135) (lf 516135)) (node (lf 14295916691) (lf 1103472078994309146) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 6789095454835348815892) (lf 2040053) (lf 2040053))) (node (node (lf 14295408787) (lf 131953610063926) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 9150503904843137646664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 1130514568285077542) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 7010591495007622332442) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 16107159664) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 1117012562812010586) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 134705744511056) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244369) (lf 828753596807315494) (lf 3244369) (lf 3244369))) (node (node (lf 10773132750418740527108) (lf 8412724202890844700724) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490495625) (lf 1130491476795719692) (lf 13490495625) (lf 13490495625)) (node (lf 129207851638955) (lf 5682263784414951669772) (lf 129207851638955) (lf 129207851638955)) (node (lf 819749699509993516) (lf 909834882774548548) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 95118293082253) (lf 9150548916650155622428) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282405043) (lf 1008908579568877626) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364884) (lf 1130531060154433562) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577650871) (lf 6789149498030877360148) (lf 16577650871) (lf 16577650871))) (node (node (lf 10671546515) (lf 16107044928) (lf 10671546515) (lf 10671546515)) (node (lf 1414164371814629402) (lf 8486529204579442917448) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1576329145255452762) (lf 138000118448170) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3244315) (lf 8560027928508030550048) (lf 3244315) (lf 3244315))) (node (node (lf 121506572181645) (lf 8486421102795223040044) (lf 121506572181645) (lf 121506572181645)) (node (lf 112713432342723) (lf 9150666049822886068324) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608643239) (lf 7231754255613330292744) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490139) (lf 8560081977201117233194) (lf 3490139) (lf 3490139))) (node (node (lf 1324114369164140578) (lf 7822257256844736544822) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 129207314768067) (lf 1130525561656688652) (lf 129207314768067) (lf 129207314768067)) (node (lf 8855504637150434525356) (lf 7453160222693544607756) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1117002668079775816)))) (node (node (node (node (lf 1597579) (lf 126454307012636) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 9150485880549023481910) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 1103503964429336596) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129454063665) (lf 8781388846397831544844) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715085) (lf 125355869110316) (lf 10805715085) (lf 10805715085)) (node (lf 103915996881045) (lf 116556688949312) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287332425) (lf 1103512761327796256) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007229) (lf 747680007421476886) (lf 2007229) (lf 2007229))) (node (node (lf 828750302433935496) (lf 126458065109076) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 851282596235411612) (lf 9150639015030982262860) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 6510288977) (lf 134702523088952) (lf 6510288977) (lf 6510288977)) (node (lf 3424565) (lf 8560054952304818077732) (lf 3424565) (lf 3424565))) (node (node (lf 158333969637404) (lf 819754096684089396) (lf 158333969637404) (lf 158333969637404)) (node (lf 8412670172895966150788) (lf 1103473177297993736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642341) (lf 6789149491433807593480) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457387) (lf 855785089639366712) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9463472261) (lf 7527109337371195686940) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486564) (lf 9150611981338590085174) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1513262256791060552) (lf 1130507970141470742) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2007219) (lf 855760900383555596) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 136351522422836) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 125352782102592) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733439179) (lf 1130525563267301412) (lf 121510733439179) (lf 121510733439179)) (node (lf 794689) (lf 7010483408616565243930) (lf 794689) (lf 794689))) (node (node (lf 102815008776339) (lf 126459138850916) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356228145) (lf 8855446079352376918102) (lf 35738356228145) (lf 35738356228145)) (node (lf 15369789635) (lf 134703328395332) (lf 15369789635) (lf 15369789635)) (node (lf 3260741) (lf 8191210142822503530532) (lf 3260741) (lf 3260741))) (node (node (lf 11208532131) (lf 7822320306140008218676) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 137997836812296) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 8560172030501967134728) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 85771235622940) (lf 1071957873766629432) (lf 85771235622940) (lf 85771235622940)))) (node (node (node (lf 109960827576452) (lf 8412616103305648078876) (lf 109960827576452) (lf 109960827576452)) (node (lf 7583834161) (lf 1080966172667019322) (lf 7583834161) (lf 7583834161)) (node (lf 14698569923) (lf 1103475377529241626) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 693635712381304852) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147990677) (lf 123157785346106) (lf 12147990677) (lf 12147990677)) (node (lf 66524279136309) (lf 8634031099575349706824) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305037) (lf 137999850078246) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 855768597501820954) (lf 3178773) (lf 3178773))) (node (node (lf 1279038238836817932) (lf 819749694476828716) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 8634112177562782056544) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 138003608223832) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424597) (lf 7231979452087373643814) (lf 3424597) (lf 3424597))) (node (node (lf 125906229436579) (lf 9150611980239078457396) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 1103475376589717516) (lf 1663051) (lf 1663051)) (node (lf 9224435015574619766954) (lf 6272559594774731063308) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 98965375664180) (lf 999906875724726340) (lf 98965375664180) (lf 98965375664180)))) (node (node (node (lf 112710479093893) (lf 1008892086894460956) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550856883) (lf 1116994970625966138) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 1103475377931894816) (lf 1761367) (lf 1761367)) (node (lf 8121032761) (lf 8560117993903508357140) (lf 8121032761) (lf 8121032761))) (node (node (lf 14429708439) (lf 116561655005256) (lf 14429708439) (lf 14429708439)) (node (lf 103916399583387) (lf 9150620998433449492552) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195679) (lf 1103512761998884906) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 792721501253402656) (lf 3440925) (lf 3440925))) (node (node (lf 8117414157133615939724) (lf 8412724198492798189612) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907840311491) (lf 1080990362862747750) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577798375) (lf 5682263782215928414216) (lf 16577798375) (lf 16577798375)) (node (lf 3277151) (lf 8781478934883053535274) (lf 3277151) (lf 3277151))) (node (node (lf 126456052375714) (lf 8412553067204515938358) (lf 126456052375714) (lf 126456052375714)) (node (lf 8634058123378647646346) (lf 1103466581033435156) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826572574823) (lf 6789095450437302304780) (lf 69826572574823) (lf 69826572574823)) (lf 1117012563684425818))))) (node (node (node (node (node (lf 286725) (lf 1117021359777448042) (lf 286725) (lf 286725)) (node (lf 7181131819) (lf 954863182198341686) (lf 7181131819) (lf 7181131819)) (node (lf 42336231399437) (lf 1103473178103300116) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090831) (lf 6051252709085342334988) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7527046280383705464964) (lf 9150666010240467468316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6863008549520194945170) (lf 1080973869248479296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16577716439) (lf 1103486373048336416) (lf 16577716439) (lf 16577716439)) (node (lf 136905708437688) (lf 882786896731209748) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 963870386419851410) (lf 136352864600136) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9224227824150620029098) (lf 9150539935839179931724) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008928926708973774) (lf 1103492971191943216) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244321) (lf 8191210140623480274976) (lf 3244321) (lf 3244321))) (node (node (lf 12819112095) (lf 9150611975841031946284) (lf 12819112095) (lf 12819112095)) (node (lf 125908377215173) (lf 1117024657439916144) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 666607517547266056) (lf 16577847527) (lf 16577847527)) (node (lf 3391845) (lf 828759093828583472) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1089541) (lf 9150359765465805717532) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 918834387998048310) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695947) (lf 1103469879702585366) (lf 1695947) (lf 1695947)) (node (lf 132507124990128) (lf 8560054939110678544396) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 792721505079361672) (lf 11543756844) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 9002857885867424645268) (lf 1053962166686400576) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691900407449987498068) (lf 1130496975964553252) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8523735103) (lf 828744800714293270) (lf 8523735103) (lf 8523735103))) (node (node (lf 101165808386184) (lf 131955757547606) (lf 101165808386184) (lf 101165808386184)) (node (lf 4362592311) (lf 9150548947436481200212) (lf 4362592311) (lf 4362592311)) (node (lf 15101313244) (lf 1103492972131467326) (lf 15101313244) (lf 15101313244)) (node (lf 3424567) (lf 792723699739787300) (lf 3424567) (lf 3424567))) (node (node (lf 15100813471) (lf 837768495193604148) (lf 15100813471) (lf 15100813471)) (node (lf 15503843529) (lf 1130500272620437512) (lf 15503843529) (lf 15503843529)) (node (lf 13282196226605860028488) (lf 7231916385199915925512) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3359091) (lf 7453367412465659838520) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074117765) (lf 900805692213428252) (lf 11074117765) (lf 11074117765)) (node (lf 401451) (lf 1053942376819408950) (lf 401451) (lf 401451)) (node (lf 1728595) (lf 134700241453078) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 76971720179724) (lf 2056419) (lf 2056419))) (node (node (lf 29139004465157) (lf 112162400469046) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015642841239) (lf 1117024657037197376) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 1130496976098770982) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 738675006653104154) (lf 3178761) (lf 3178761))) (node (node (lf 8043492070650799079562) (lf 131956831289446) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543153) (lf 9150593986731289870426) (lf 4362543153) (lf 4362543153)) (node (lf 15772442819) (lf 134703731048522) (lf 15772442819) (lf 15772442819)) (node (lf 3342667) (lf 6789167522324991524902) (lf 3342667) (lf 3342667))) (node (node (lf 12013854883) (lf 7896161325630509187124) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 1103463281961631756) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098570) (lf 74772696924168) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 12080734260) (lf 8781532989073698357310) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 1155085) (lf 8855355975473992138780) (lf 1155085) (lf 1155085)) (node (lf 131953275011216) (lf 954865384040333370) (lf 131953275011216) (lf 131953275011216)) (node (lf 1531272257522516036) (lf 1130507970409906202) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798647) (lf 7231844334202947633172) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626117) (lf 14227767360) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 963880279876485192) (lf 12416639157) (lf 12416639157)) (node (lf 8265136760400524181660) (lf 1130534359494672422) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211543) (lf 1044919782925336602) (lf 3211543) (lf 3211543))) (node (node (lf 103914386186389) (lf 954857684640202796) (lf 103914386186389) (lf 103914386186389)) (node (lf 46734412161093) (lf 9150666047623862812768) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074083391570215076) (lf 1130534363252768862) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211609) (lf 91265371340838) (lf 3211609) (lf 3211609))) (node (node (lf 1026919682631049378) (lf 1053941277307781172) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1486246157188948034) (lf 1130507969470382092) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 15906726061) (lf 7453151215494289850380) (lf 15906726061) (lf 15906726061)) (node (lf 1116994971498381370) (lf 127550328864848) (lf 1116994971498381370) (lf 1116994971498381370))))) (node (node (node (node (lf 1161964990027153412) (lf 100066027552796) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 129205167022243) (lf 1026920777310011446) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793849541) (lf 1103483073708097556) (lf 121509793849541) (lf 121509793849541)) (node (lf 131957436235982) (lf 720652911562194956) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1302673) (lf 100067101294636) (lf 1302673) (lf 1302673)) (node (lf 1387139475112869908) (lf 1053954470104891456) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1108007568553951382) (lf 1130514567882424352) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056411) (lf 1044916484390387732) (lf 2056411) (lf 2056411))) (node (node (lf 10805764233) (lf 123158993305676) (lf 10805764233) (lf 10805764233)) (node (lf 9224227823600260169882) (lf 981896877409255500) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008928926440472734) (lf 1103503966308384816) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260709) (lf 1071944679627096096) (lf 3260709) (lf 3260709))) (node (node (lf 14966579355) (lf 1116987274044571692) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 1103464381204840456) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 7010456377123196321800) (lf 1908841) (lf 1908841)) (node (lf 3539301) (lf 8781478938181588418608) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630585349) (lf 8264952078723155656732) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 963870384271835190) (lf 130303739125925) (lf 130303739125925)) (node (lf 1958095) (lf 1130494776001740822) (lf 1958095) (lf 1958095)) (node (lf 811059) (lf 7010591487311040937996) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 112162266251316) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 1035951066443415616) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 1103486373316771876) (lf 1794139) (lf 1794139)) (node (lf 1040481) (lf 8560145016600784257046) (lf 1040481) (lf 1040481))) (node (node (lf 1270064574820999186) (lf 136354072559706) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 8523341879) (lf 9150611997831264501844) (lf 8523341879) (lf 8523341879)) (node (lf 15101296800) (lf 134702925807678) (lf 15101296800) (lf 15101296800)) (node (lf 3506491) (lf 8781442902787499622436) (lf 3506491) (lf 3506491))) (node (node (lf 15100813457) (lf 963869282075672628) (lf 15100813457) (lf 15100813457)) (node (lf 15503909059) (lf 1103489669972656136) (lf 15503909059) (lf 15503909059)) (node (lf 136905372803303) (lf 7231979435594699227144) (lf 136905372803303) (lf 136905372803303)) (node (lf 3252619) (lf 8560172056890246201400) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 1053928081825726492) (lf 13221798021) (lf 13221798021)) (node (lf 352295) (lf 900822184887844922) (lf 352295) (lf 352295)) (node (lf 14430150867) (lf 1130534358420930582) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 7010438369321756573716) (lf 1859763) (lf 1859763))) (node (node (lf 10182981059645083369476) (lf 125356540198966) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925158) (lf 8265060189303468556360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224362949183415074970) (lf 1130507971215212582) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293449) (lf 7010510430214329516058) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 136355146301546) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 8855491117547673960538) (lf 1614019) (lf 1614019)) (node (lf 57731139018789) (lf 1130531063375659082) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539277) (lf 7231952430489609371686) (lf 3539277) (lf 3539277))) (node (node (lf 8338730055520019054755) (lf 9150548929844295155764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874249) (lf 1103466580496564236) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411962059) (lf 1044909887320686600) (lf 131407411962059) (lf 131407411962059)) (node (lf 16644137080) (lf 1044939574134636606) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 1207006484530044932) (lf 8412670146501176623132) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 3691421747) (lf 981886981804605498) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 137999044706330) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 738671708118220820) (lf 16712130743) (lf 16712130743))) (node (node (lf 152837887811602) (lf 15301640256) (lf 152837887811602) (lf 152837887811602)) (node (lf 136351858475188) (lf 8855446071655795523656) (lf 136351858475188) (lf 136351858475188)) (node (lf 69825498701911) (lf 1103489672254357546) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326231) (lf 738678305187987488) (lf 3326231) (lf 3326231))) (node (node (lf 103914654638221) (lf 1116987273641459756) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926090784102505085681668) (lf 9150621013826612281444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208400242012188368994) (lf 6051162634893771505672) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3359067) (lf 7231916403891613597738) (lf 3359067) (lf 3359067))) (node (node (lf 1026919682631049348) (lf 837769590544482358) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 129207314784459) (lf 134699570298892) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676941) (lf 8559955859918876213260) (lf 15906676941) (lf 15906676941)) (node (lf 123154631229504) (lf 8781695136252470034526) (lf 123154631229504) (lf 123154631229504))))) (node (node (node (node (lf 1597573) (lf 117658213859356) (lf 1597573) (lf 1597573)) (node (lf 8633913990596238000266) (lf 100064014368822) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121509793800333) (lf 1103492969312894996) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913457) (lf 738667310071709708) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695903) (lf 117659287601196) (lf 1695903) (lf 1695903)) (node (lf 99517816152213) (lf 1008922871206674496) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348809) (lf 1103503965234642976) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056381) (lf 8559982887014198624278) (lf 2056381) (lf 2056381))) (node (node (lf 12416458901) (lf 117661971955796) (lf 12416458901) (lf 12416458901)) (node (lf 12685058221) (lf 9150611993433217990732) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018337) (lf 1103489673193881656) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 7231889378995314442276) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627843104918) (lf 8043600170231632674868) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 1130491476527284232) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642343) (lf 6272631650169745866760) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309929) (lf 1071953475720118320) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2483200005) (lf 9150404801462079504412) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 8855446061760190873654) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192781) (lf 1103483073842315286) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056437) (lf 828739303156154380) (lf 2056437) (lf 2056437))) (node (node (lf 14161191059) (lf 125356405981236) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 123153758814272) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558295504352788506) (lf 134701180911652) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 991297) (lf 1071939182068957206) (lf 991297) (lf 991297))) (node (node (lf 102814874558611) (lf 128657893703776) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819316894) (lf 1080980467258097748) (lf 12819316894) (lf 12819316894)) (node (lf 7181492323) (lf 1130531062570352702) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 8560118002699601379364) (lf 3178821) (lf 3178821))) (node (node (lf 2885984291) (lf 1080962874132135988) (lf 2885984291) (lf 2885984291)) (node (lf 126458200129730) (lf 134699301863432) (lf 126458200129730) (lf 126458200129730)) (node (lf 132506789388489) (lf 882780299124572168) (lf 132506789388489) (lf 132506789388489)) (node (lf 3416479) (lf 101160975990840) (lf 3416479) (lf 3416479)))) (node (node (node (lf 17717329929) (lf 7527172387765978988572) (lf 17717329929) (lf 17717329929)) (node (lf 909351) (lf 981886979388473402) (lf 909351) (lf 909351)) (node (lf 14698602707) (lf 1130493676758532122) (lf 14698602707) (lf 14698602707)) (node (lf 2007269) (lf 7010456383720266088468) (lf 2007269) (lf 2007269))) (node (node (lf 99516339626131) (lf 136351656640566) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 7896161336625625464904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 134701315129382) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 828746999737548826) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 16644030584) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663171) (lf 8634103170363527299168) (lf 1663171) (lf 1663171)) (node (lf 1603338648727093284) (lf 134706147213392) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3260753) (lf 8191183122324250886182) (lf 3260753) (lf 3260753))) (node (node (lf 10773348923200854310916) (lf 8855446060660679245876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638012041) (lf 1103472078054785036) (lf 15638012041) (lf 15638012041)) (node (lf 9224444023324234498250) (lf 5903624713299868942348) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 1053936880133685292) (lf 107758045757508) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 112710479126669) (lf 981870489130188828) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550840499) (lf 9150611983537613340730) (lf 12550840499) (lf 12550840499)) (node (lf 1098995421161226388) (lf 1130534358689366042) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1117028512710705334) (lf 747678907372978196) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12282159251) (lf 16643981376) (lf 12282159251) (lf 12282159251)) (node (lf 105016045559979) (lf 8855464086054305038408) (lf 105016045559979) (lf 105016045559979)) (node (lf 1576329145255452758) (lf 134701583630378) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3277083) (lf 6789149504627947126816) (lf 3277083) (lf 3277083))) (node (node (lf 6936696433977169445004) (lf 8633995055385167888428) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117111478853827) (lf 1117018060370149476) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726957799) (lf 7453115184498247565320) (lf 135805726957799) (lf 135805726957799)) (node (lf 3539291) (lf 7010591503803715354666) (lf 3539291) (lf 3539291))) (node (node (lf 127005875298467) (lf 7896044233139708969014) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 1103512759985618956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 675616915288408076) (lf 1957999) (lf 1957999)) (lf 1117004867103031372)))) (node (node (node (node (lf 1335443) (lf 136349911810076) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 8043699250522946633782) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 1103509461987557396) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192107185) (lf 6789149493632830849036) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879456909) (lf 126455380754476) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759972) (lf 1008923970718318656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769429) (lf 1130534359092019232) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941725) (lf 8560036930209727168534) (lf 1941725) (lf 1941725))) (node (node (lf 87970997764232) (lf 136353669906516) (lf 87970997764232) (lf 87970997764232)) (node (lf 1564735) (lf 1053954471447314508) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 134702523154488) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473717) (lf 6789194542823244169252) (lf 3473717) (lf 3473717))) (node (node (lf 158336117121052) (lf 837768491032854580) (lf 158336117121052) (lf 158336117121052)) (node (lf 8412670172896167501956) (lf 1130494775062216712) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454227529) (lf 7231871349203642138632) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506539) (lf 855785090176237624) (lf 3506539) (lf 3506539)))) (node (node (node (lf 10000343173) (lf 8043618171436002656284) (lf 10000343173) (lf 10000343173)) (node (lf 8707655931444491223180) (lf 1026920779055136822) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513271052884082760) (lf 1103489670912180246) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 2056439) (lf 855760900920426508) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 12080627764) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 1117019159478976576) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 1103509463061299236) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 7231844337501482516506) (lf 3162371) (lf 3162371))) (node (node (lf 120407194820755) (lf 131956697071716) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356228129) (lf 9150593984532266614870) (lf 35738356228129) (lf 35738356228129)) (node (lf 15369789603) (lf 134703328460868) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 7453367401470543560740) (lf 3342661) (lf 3342661))) (node (node (lf 11476967587) (lf 8265042163909842763828) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 1103503963624030216) (lf 48933703852101) (lf 48933703852101)) (node (lf 1117020816129425608) (lf 8781532959386884407304) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 918820095219302428) (lf 8560289150480558047288) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1155211) (lf 8633977032190565351452) (lf 1155211) (lf 1155211)) (node (lf 62126769446957) (lf 1116994970222854202) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569875) (lf 1130496975293464602) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 8781343814799604269076) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295474325) (lf 136351925076026) (lf 14295474325) (lf 14295474325)) (node (lf 66524816023607) (lf 9150539933640156676168) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101304989) (lf 1103503965637296166) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 882790194729222170) (lf 3195157) (lf 3195157))) (node (node (lf 1279039888305586188) (lf 819749698637578284) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235375299) (lf 8855473106447699329120) (lf 15235375299) (lf 15235375299)) (node (lf 128108474179749) (lf 134705744511064) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473749) (lf 855775194571587622) (lf 3473749) (lf 3473749))) (node (node (lf 125906229502117) (lf 1026919679543509044) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 1130496974353940492) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444022773874507946) (lf 6493920523659648335884) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 100064886784054) (lf 1044942872669519940) (lf 100064886784054) (lf 100064886784054)))) (node (node (node (lf 112711552835717) (lf 9150611967044938924060) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388643) (lf 954873077803057216) (lf 12282388643) (lf 12282388643)) (node (lf 48934106587159) (lf 1130496975696117792) (lf 48934106587159) (lf 48934106587159)) (node (lf 8120901689) (lf 855765298430066708) (lf 8120901689) (lf 8120901689))) (node (node (lf 14429905047) (lf 117661166649416) (lf 14429905047) (lf 14429905047)) (node (lf 105015911276715) (lf 9150639012831959007304) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025162959) (lf 1130534359763107882) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490077) (lf 7010591498306157215776) (lf 3490077) (lf 3490077))) (node (node (lf 8117414155484147122316) (lf 8486511174787770613804) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377182403) (lf 1117019159881777254) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257831) (lf 5903624711100845686792) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 855777393594843178) (lf 3318163) (lf 3318163))) (node (node (lf 15436529831) (lf 8633913996089433210934) (lf 15436529831) (lf 15436529831)) (node (lf 8634058124478159274122) (lf 1130488178797658132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8523751535) (lf 7010456379322219577356) (lf 8523751535) (lf 8523751535)) (lf 119856096591962))))) (node (node (node (node (node (lf 548869) (lf 136348771008632) (lf 548869) (lf 548869)) (node (lf 102815948431523) (lf 963870381587300406) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 1130494775867523092) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058063) (lf 6789122472035066576908) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7527046286980976582794) (lf 1080949680932519964) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482805) (lf 1117002666804314176) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 1130507970812559392) (lf 14967038103) (lf 14967038103)) (node (lf 1121531563521933496) (lf 909808493958610964) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805764245) (lf 13422805064) (lf 10805764245) (lf 10805764245)) (node (lf 9224227824150620029082) (lf 8855401037858544992332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265145767599913156766) (lf 1130514568956166192) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277089) (lf 882793493264105504) (lf 3277089) (lf 3277089))) (node (node (lf 14966595743) (lf 1026915281496997932) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853765) (lf 1103458883646619656) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 8559955857719852957704) (lf 16040911015) (lf 16040911015)) (node (lf 3424613) (lf 828759094365454384) (lf 3424613) (lf 3424613)))) (node (node (node (lf 872488965) (lf 774704906270769180) (lf 872488965) (lf 872488965)) (node (lf 103915728511147) (lf 8265096208204882935862) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972619) (lf 1130491477466808342) (lf 14966972619) (lf 14966972619)) (node (lf 132507124957360) (lf 7010555458514021908492) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1204243) (lf 100067638165556) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1117012562409111616) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495457864) (lf 1103478676735262756) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 69826438225983) (lf 8560117995003019984918) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 9150566961834990714964) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709958095008) (lf 1130514569895690302) (lf 123709958095008) (lf 123709958095008)) (node (lf 3277113) (lf 792723700276658212) (lf 3277113) (lf 3277113))) (node (node (lf 10805813393) (lf 900818886352961588) (lf 10805813393) (lf 10805813393)) (node (lf 15503909065) (lf 1103483072902791176) (lf 15503909065) (lf 15503909065)) (node (lf 132506789404901) (lf 7231952413996934955016) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391859) (lf 882806687403638840) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221601413) (lf 981870486714056732) (lf 13221601413) (lf 13221601413)) (node (lf 401447) (lf 9150666024534118629430) (lf 401447) (lf 401447)) (node (lf 5839167571) (lf 1103503964563554326) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 1044912086343876620) (lf 2056403) (lf 2056403))) (node (node (lf 46732801187861) (lf 116560447045686) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 131949851967552) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675210) (lf 1130500274633703462) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 738675007189975066) (lf 3211529) (lf 3211529))) (node (node (lf 8043618172539944263818) (lf 136354877866086) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362477601) (lf 1008926171754922074) (lf 4362477601) (lf 4362477601)) (node (lf 15772442787) (lf 138002265931850) (lf 15772442787) (lf 15772442787)) (node (lf 3440973) (lf 6789194543922755797030) (lf 3440973) (lf 3440973))) (node (node (lf 15235080355) (lf 8265096207105371308084) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 1130484879725854732) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630363545429098538) (lf 999873890375827464) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 12214951990) (lf 104459510874174) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 42334217805837) (lf 9150503880653881835548) (lf 42334217805837) (lf 42334217805837)) (node (lf 131953275011216) (lf 8043744288718243676218) (lf 131953275011216) (lf 131953275011216)) (node (lf 1531272257522515988) (lf 1103489671180615706) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986667575) (lf 720657309608706068) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957683957892) (lf 14362001472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136901614297269) (lf 8265123239698251857992) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826911) (lf 1130500274902138922) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 7010501426313609642016) (lf 3227927) (lf 3227927))) (node (node (lf 121506572230805) (lf 1008900880973955116) (lf 121506572230805) (lf 121506572230805)) (node (lf 55530505183301) (lf 1080987064327864416) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041038983332) (lf 5460866824533992112136) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227993) (lf 1071947978161979430) (lf 3227993) (lf 3227993))) (node (node (lf 1026915284114751620) (lf 9150666023434607001652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 1103489670241091596) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177957) (lf 666609716033650700) (lf 16175177957) (lf 16175177957)) (node (lf 102263910547514) (lf 1071978764487606352) (lf 102263910547514) (lf 102263910547514))))) (node (node (node (node (lf 1138821) (lf 10469507100) (lf 1138821) (lf 1138821)) (node (lf 837764100167843978) (lf 1053942375476887606) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 112713566560397) (lf 1103486372243030036) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877774) (lf 720652912099065868) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1695889) (lf 11543248940) (lf 1695889) (lf 1695889)) (node (lf 1387137825643986964) (lf 1117004865827602496) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348821) (lf 134700912476192) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056379) (lf 1071938082557263892) (lf 2056379) (lf 2056379))) (node (node (lf 12416458903) (lf 125358016593996) (lf 12416458903) (lf 12416458903)) (node (lf 12685107381) (lf 8855446073854818779212) (lf 12685107381) (lf 12685107381)) (node (lf 1004422578034032798) (lf 1130534360165761072) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309861) (lf 6789149506826970382372) (lf 3309861) (lf 3309861))) (node (node (lf 12819095703) (lf 6863008549512073887796) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 1103466580228128776) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243941) (lf 7231817306008113594376) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408231) (lf 855780692129726512) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1409392645) (lf 9150395794262824747036) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511141) (lf 8486484158687564480566) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 1103475377260806166) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 7231952416195958210572) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1053965465221333056) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 1130507971080994852) (lf 52232909840411) (lf 52232909840411)) (node (lf 1040449) (lf 7453367393773962166294) (lf 1040449) (lf 1040449))) (node (node (lf 10404369013426366930962) (lf 14630764634) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 105015911309471) (lf 9150621005030519259220) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 138001460691006) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 7010591500505180471332) (lf 3522875) (lf 3522875))) (node (node (lf 1008894837821505680) (lf 981883680853590068) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503909071) (lf 1130511267736879112) (lf 15503909071) (lf 15503909071)) (node (lf 132506789404873) (lf 855758701897170952) (lf 132506789404873) (lf 132506789404873)) (node (lf 3449251) (lf 8781532985775163473976) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 1080949679992602652) (lf 1122313) (lf 1122313)) (node (lf 516139) (lf 918836583665762362) (lf 516139) (lf 516139)) (node (lf 14698586323) (lf 1103469879971020826) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 675621313871790100) (lf 1728691) (lf 1728691))) (node (node (lf 10537312403) (lf 126456051843126) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 8412634141893413404744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 1103489671985922086) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 7010528444612839030810) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 15704506474) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 1053962168028708954) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339076) (lf 1130534361910591562) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3178833) (lf 7453313359374526644262) (lf 3178833) (lf 3178833))) (node (node (lf 1351717) (lf 8265123228703135580212) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 1130488178260787212) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407411962027) (lf 1071931485487562760) (lf 131407411962027) (lf 131407411962027)) (node (lf 1138814) (lf 1071961172301512766) (lf 1138814) (lf 1138814)))) (node (node (node (lf 1207006484530167821) (lf 9150539909450900865052) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3959857203) (lf 8412724206189379584058) (lf 3959857203) (lf 3959857203)) (node (lf 121510330671253) (lf 134700509888538) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 738671708655091732) (lf 16577781975) (lf 16577781975))) (node (node (lf 1252047979033059346) (lf 15435874368) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1531963) (lf 9150593976835685220424) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 1130514568553513002) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 738678305724858400) (lf 3162395) (lf 3162395))) (node (node (lf 121506840682637) (lf 94566456229932) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 9150639028225121796196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777123) (lf 6272523563778688778248) (lf 131407277777123) (lf 131407277777123)) (node (lf 3440987) (lf 792726998274670634) (lf 3440987) (lf 3440987))) (node (node (lf 1368103) (lf 7379535399074901999670) (lf 1368103) (lf 1368103)) (node (lf 120410416439491) (lf 134699570364428) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906676909) (lf 8781316788803793485836) (lf 15906676909) (lf 15906676909)) (lf 136348770959424)))) (node (node (node (node (lf 1204363) (lf 123155772080156) (lf 1204363) (lf 1204363)) (node (lf 1053944578863022218) (lf 7822320307239519846454) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886822541) (lf 134700107169812) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856716849) (lf 738667310608580620) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 113260302041226) (lf 119858310889516) (lf 113260302041226) (lf 113260302041226)) (node (lf 103916265447589) (lf 1080980466318344256) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769431) (lf 1130525562998865952) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007277) (lf 8560009908611962896406) (lf 2007277) (lf 2007277))) (node (node (lf 12416360585) (lf 123159530176596) (lf 12416360585) (lf 12416360585)) (node (lf 12685058205) (lf 9150621000632472748108) (lf 12685058205) (lf 12685058205)) (node (lf 53332689952801) (lf 1103492971728814136) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 765702101975515172) (lf 3457325) (lf 3457325))) (node (node (lf 1318945) (lf 8264961099116549947444) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 1103472077786349576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243913) (lf 6493992579054663139336) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359083) (lf 7231979461982978293816) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630683653) (lf 819740902544556060) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 9150593966940080570422) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 1130504671606538262) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007267) (lf 8560117989505461846028) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 126455917625396) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 1080989262411497536) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350219) (lf 134701180977188) (lf 122610379350219) (lf 122610379350219)) (node (lf 925793) (lf 6051252716781923729434) (lf 925793) (lf 925793))) (node (node (lf 120407060603027) (lf 136354475212896) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819284126) (lf 1117009264277127252) (lf 12819284126) (lf 12819284126)) (node (lf 15504023779) (lf 1130534361105285182) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 855774094523088932) (lf 3195205) (lf 3195205))) (node (node (lf 3422855203) (lf 1116991671687970868) (lf 3422855203) (lf 3422855203)) (node (lf 126458200178888) (lf 137997836746760) (lf 126458200178888) (lf 126458200178888)) (node (lf 136904835899593) (lf 882780299661443080) (lf 136904835899593) (lf 136904835899593)) (node (lf 3383707) (lf 1044936275599687736) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9731907717) (lf 7822320292945868685340) (lf 9731907717) (lf 9731907717)) (node (lf 909375) (lf 1008908577555349562) (lf 909375) (lf 909375)) (node (lf 14430134467) (lf 1103473178505953306) (lf 14430134467) (lf 14430134467)) (node (lf 2007253) (lf 7231817312605183361044) (lf 2007253) (lf 2007253))) (node (node (lf 117110136283283) (lf 12214845494) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 8265096218100487585864) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 137999850012710) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 8560117997202043240474) (lf 3260685) (lf 3260685))) (node (node (lf 10477894764999764770828) (lf 9150395803058917769260) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1728707) (lf 8855464099248444571744) (lf 1728707) (lf 1728707)) (node (lf 128108474425509) (lf 138004682096720) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342673) (lf 8560118003799113007142) (lf 3342673) (lf 3342673))) (node (node (lf 99517413499043) (lf 9150593965840568942644) (lf 99517413499043) (lf 99517413499043)) (node (lf 128106595131529) (lf 1103473177566429196) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234498218) (lf 6051198665889813790732) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 1116987274916986924) (lf 999906875724660804) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 112711552868493) (lf 8855446047466539712540) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170915) (lf 1026922978078392378) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 1103472079396962336) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2039929) (lf 765693306419363860) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 1032256) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 9150611991234194735176) (lf 103916399648939) (lf 103916399648939)) (node (lf 123710025195735) (lf 1130525563669954602) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326235) (lf 765699903489130528) (lf 3326235) (lf 3326235))) (node (node (lf 8117288054694580748428) (lf 918828890439909420) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907571876035) (lf 9150639029324633423974) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040927463) (lf 630578719991365640) (lf 16040927463) (lf 16040927463)) (node (lf 3162463) (lf 828755795830571050) (lf 3162463) (lf 3162463))) (node (node (lf 12215181474) (lf 8043618185729653817398) (lf 12215181474) (lf 12215181474)) (node (lf 8634004080183119200394) (lf 1130534357749841932) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856929895) (lf 8559964867118130970636) (lf 62129856929895) (lf 62129856929895)) (lf 1117009265149542484)))) (node (node (node (node (lf 1597587) (lf 10470015004) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 8265060179407863906358) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464460) (lf 1130531059751780372) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192074417) (lf 6789167508031340363788) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805715081) (lf 128654404042796) (lf 10805715081) (lf 10805715081)) (node (lf 9002857885867424759956) (lf 1117010363385823296) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865737) (lf 1103473179177041956) (lf 66526426865737) (lf 66526426865737)) (node (lf 1941693) (lf 765694405930991638) (lf 1941693) (lf 1941693))) (node (node (lf 101165808402580) (lf 14228111444) (lf 101165808402580) (lf 101165808402580)) (node (lf 35738356244535) (lf 9150666036628746534988) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288929) (lf 1103503966845255736) (lf 6510288929) (lf 6510288929)) (node (lf 3506485) (lf 7010555471708161441828) (lf 3506485) (lf 3506485))) (node (node (lf 158336117375009) (lf 8264979113515059462196) (lf 158336117375009) (lf 158336117375009)) (node (lf 14430052547) (lf 1103475376321282056) (lf 14430052547) (lf 14430052547)) (node (lf 66527500738633) (lf 6494019600652427411464) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539307) (lf 8191210153817619808312) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074084997) (lf 8412553052910864777244) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486540) (lf 8634112154473037873206) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1513271053890756684) (lf 1130514567211335702) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 2023651) (lf 882782498147827724) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 102266795671606) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 1080992560946430016) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066955) (lf 1103512761596231716) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 720660608143589402) (lf 3187075) (lf 3187075))) (node (node (lf 120409073901723) (lf 136354743648356) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356162593) (lf 1008923972731666518) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 1130525565414785092) (lf 15772475619) (lf 15772475619)) (node (lf 3162443) (lf 8191264186018032074788) (lf 3162443) (lf 3162443))) (node (node (lf 12013838499) (lf 8412616116499787612212) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 1130525561388253192) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117024664621449416) (lf 909801896888844296) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 1116978478823964700) (lf 8781695115361749106744) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1269899) (lf 9150485866255372320796) (lf 1269899) (lf 1269899)) (node (lf 132503030833297) (lf 102263037624378) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 1130500273828397082) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 6051252713483388846100) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147925125) (lf 12483280954) (lf 12147925125) (lf 12147925125)) (node (lf 66524816023605) (lf 8043744296414825070664) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832804045) (lf 1130525563401519142) (lf 14832804045) (lf 14832804045)) (node (lf 3227925) (lf 882790195266093082) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397525) (lf 837764092986343468) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 1035951068054077536) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 134706147213400) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490133) (lf 8560145025396877279270) (lf 3490133) (lf 3490133))) (node (node (lf 125905692565637) (lf 8634112153373526245428) (lf 125905692565637) (lf 125905692565637)) (node (lf 1486237360156401730) (lf 1130500272888872972) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 16175177963) (lf 6789068428839538032652) (lf 16175177963) (lf 16175177963)) (node (lf 1116992772475125814) (lf 1071964470836396100) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 112711552966797) (lf 1026906485403975708) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 963880277192015936) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 1103478676466827296) (lf 52232775720983) (lf 52232775720983)) (node (lf 66527500640313) (lf 855765298966937620) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 118208171532435) (lf 123158724870216) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911276699) (lf 1053952272424058952) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025162911) (lf 1103483075587145776) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522845) (lf 8560118000500578123808) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615890572) (lf 8855446056262632734764) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117111747322053) (lf 9150666053121420951658) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911075) (lf 6051198663690790535176) (lf 16040911075) (lf 16040911075)) (node (lf 3342687) (lf 1044928579018358826) (lf 3342687) (lf 3342687))) (node (node (lf 126456052375714) (lf 9150422830154240180278) (lf 126456052375714) (lf 126456052375714)) (node (lf 1679437) (lf 1103469879568367636) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 7231817308207136849932) (lf 69826438324327) (lf 69826438324327)) (lf 1117015862219309152))))) (node (node (node (node (node (lf 286739) (lf 94568469331996) (lf 286739) (lf 286739)) (node (lf 129204227498147) (lf 981884780365217846) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920104516) (lf 1103475377126588436) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411994831) (lf 7010483400919983849484) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7527046286980775231620) (lf 1116978477951549468) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638464533) (lf 109959619084352) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 1103489671583268896) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905574121656) (lf 81369766690836) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10134659209) (lf 116561923440716) (lf 10134659209) (lf 10134659209)) (node (lf 9224227824150619963546) (lf 8265123241897275113548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1008928926708973726) (lf 134701986218032) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326241) (lf 999887084515426336) (lf 3326241) (lf 3326241))) (node (node (lf 10671579287) (lf 1053936879261270060) (lf 10671579287) (lf 10671579287)) (node (lf 125907571875973) (lf 1130480481410842632) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781927) (lf 5903651732698609958920) (lf 16577781927) (lf 16577781927)) (node (lf 3457381) (lf 8191183127821809025072) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409359877) (lf 6715425576528734748700) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 9150539923744552026166) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1103472078725873686) (lf 16040714443) (lf 16040714443)) (node (lf 132506990739632) (lf 792710506137124876) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1543675923) (lf 12080119860) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 119855223881792) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691900407449987498056) (lf 1130500274499485732) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1040505) (lf 855766397941694486) (lf 1040505) (lf 1040505))) (node (node (lf 50031738724379) (lf 14362329174) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 9150593983432754987092) (lf 4228341815) (lf 4228341815)) (node (lf 123709958095008) (lf 134702925742142) (lf 123709958095008) (lf 123709958095008)) (node (lf 3359035) (lf 8191147092427720228900) (lf 3359035) (lf 3359035))) (node (node (lf 15100813469) (lf 918833285130879028) (lf 15100813469) (lf 15100813469)) (node (lf 14430101699) (lf 1103486371437723656) (lf 14430101699) (lf 14430101699)) (node (lf 136904835916005) (lf 828737103596027912) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424627) (lf 882806687940509752) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074183301) (lf 1008892084880932892) (lf 11074183301) (lf 11074183301)) (node (lf 516145) (lf 1080963974583681078) (lf 516145) (lf 516145)) (node (lf 6107603027) (lf 1130525562327777302) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 999876089399148556) (lf 2056371) (lf 2056371))) (node (node (lf 10182836931262867980292) (lf 117659958689846) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802505322663) (lf 136347898544192) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029675162) (lf 1103483074916057126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227913) (lf 8560027925209495666714) (lf 3227913) (lf 3227913))) (node (node (lf 8043618171440365453450) (lf 15436071014) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 9150612001129799385178) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 134703731114058) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457357) (lf 792724799788285990) (lf 3457357) (lf 3457357))) (node (node (lf 12013887651) (lf 9150539922645040398388) (lf 12013887651) (lf 12013887651)) (node (lf 57730333810761) (lf 1103464381473275916) (lf 57730333810761) (lf 57730333810761)) (node (lf 1630363545428901930) (lf 1044909887320621064) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 1138752) (lf 999903577189777470) (lf 1138752) (lf 1138752)))) (node (node (node (lf 1206988891270258692) (lf 7896161312436369653788) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 16107577488) (lf 963872583295090746) (lf 16107577488) (lf 16107577488)) (node (lf 1531270608053633044) (lf 1130514567479771162) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130791) (lf 720657310145576980) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 14630469696) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 9150566955237920948296) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034775) (lf 1103483075184492586) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 7231862355198526914592) (lf 3277079) (lf 3277079))) (node (node (lf 103914386186381) (lf 1053936877918748716) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042054213) (lf 1117015861346893920) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 5682227753418909384712) (lf 1892455) (lf 1892455)) (node (lf 3277145) (lf 6789194546121779052586) (lf 3277145) (lf 3277145))) (node (node (lf 1026919682161262724) (lf 1080962875072053300) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129206509478091) (lf 1103492968776024076) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175177933) (lf 666609716570521612) (lf 16175177933) (lf 16175177933)) (node (lf 116557561364544) (lf 1044957166320730200) (lf 116557561364544) (lf 116557561364544))))) (node (node (node (node (lf 1204357) (lf 109961632350236) (lf 1204357) (lf 1204357)) (node (lf 1053936882281627786) (lf 1080963973643763766) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121509793849485) (lf 1130507970007253012) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 6789140486433576091660) (lf 1974385) (lf 1974385))) (node (node (lf 1302667) (lf 112161729380396) (lf 1302667) (lf 1302667)) (node (lf 1387139475112755220) (lf 112158642372672) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48934106603593) (lf 137999447359520) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056429) (lf 1071938082557329428) (lf 2056429) (lf 2056429))) (node (node (lf 12416376969) (lf 136353133035596) (lf 12416376969) (lf 12416376969)) (node (lf 12685107373) (lf 9150593979034708475980) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 1103486374658949176) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 6789167521225479897124) (lf 3162407) (lf 3162407))) (node (node (lf 14966579351) (lf 819754092523339828) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 1130488177992351752) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 693629114774667272) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539303) (lf 882802289357127728) (lf 3539303) (lf 3539303)))) (node (node (node (lf 2483134469) (lf 6863008536317934354460) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 9150566945342316298294) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 1130496975025029142) (lf 53331750395977) (lf 53331750395977)) (node (lf 1666396739890462770) (lf 7453313345080875483148) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 1080987063388209216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558297154224275530) (lf 1103489671851704356) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 991345) (lf 882787995705966614) (lf 991345) (lf 991345))) (node (node (lf 1270064576834265106) (lf 125359358771296) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 105015844192414) (lf 9150639019429028773972) (lf 105015844192414) (lf 105015844192414)) (node (lf 6913040483) (lf 1103503967247908926) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 7231952429390097743908) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 1008905279020466228) (lf 1335331) (lf 1335331)) (node (lf 117661570236610) (lf 1103492968507588616) (lf 117661570236610) (lf 117661570236610)) (node (lf 136904835915977) (lf 8781505937789120135176) (lf 136904835915977) (lf 136904835915977)) (node (lf 3187075) (lf 909828285167910968) (lf 3187075) (lf 3187075)))) (node (node (node (lf 17716813828) (lf 1116978477548437532) (lf 17716813828) (lf 17716813828)) (node (lf 909355) (lf 954865381221597242) (lf 909355) (lf 909355)) (node (lf 14295916739) (lf 1130491477735243802) (lf 14295916739) (lf 14295916739)) (node (lf 9224480056518695862450) (lf 6051225691885624573972) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147925139) (lf 128655075131446) (lf 12147925139) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 8855355999663247949896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305051) (lf 1103492970520854566) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 7010555466210603302938) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 136355548954736) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 1080983765792981082) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339044) (lf 16442392656) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211601) (lf 828753596270444582) (lf 3211601) (lf 3211601))) (node (node (lf 55528894341157) (lf 9150566944242804670516) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012101) (lf 1103469879031496716) (lf 15638012101) (lf 15638012101)) (node (lf 131407411765419) (lf 5534689831825006821388) (lf 131407411765419) (lf 131407411765419)) (node (lf 810742500255236140) (lf 909834882237677636) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 112709673787525) (lf 8265105201110486532124) (lf 112709673787525) (lf 112709673787525)) (node (lf 3959873587) (lf 9150593969139103825978) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269653364932) (lf 1130525562596212762) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781943) (lf 8560027921910960783380) (lf 16577781943) (lf 16577781943))) (node (node (lf 152837888065559) (lf 15704342592) (lf 152837888065559) (lf 152837888065559)) (node (lf 34638576050203) (lf 1008916276150272072) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576312652513886294) (lf 134701583564842) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3195163) (lf 8191093047033168429088) (lf 3195163) (lf 3195163))) (node (node (lf 103914386137229) (lf 8265060173910305767468) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681115943860034904068) (lf 1053967665586847844) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638257891) (lf 6493884492663606050824) (lf 15638257891) (lf 15638257891)) (node (lf 3473755) (lf 792726998811541546) (lf 3473755) (lf 3473755))) (node (node (lf 6912663591) (lf 7527109351664846848054) (lf 6912663591) (lf 6912663591)) (node (lf 129207314800843) (lf 1103503963892465676) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906480301) (lf 7231799293808627335180) (lf 15906480301) (lf 15906480301)) (lf 9329164352)))) (node (node (node (node (lf 1335435) (lf 125354795368476) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 8265042165009354391606) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 134700107235348) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584161873) (lf 8560027917512914272268) (lf 7584161873) (lf 7584161873))) (node (node (lf 9731940489) (lf 123156845821996) (lf 9731940489) (lf 9731940489)) (node (lf 101716973625493) (lf 1117009263874179136) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882121) (lf 1103509462792863776) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007261) (lf 6789149499130388987926) (lf 2007261) (lf 2007261))) (node (node (lf 12416458889) (lf 125358553464916) (lf 12416458889) (lf 12416458889)) (node (lf 12684992669) (lf 1035940072937799756) (lf 12684992669) (lf 12684992669)) (node (lf 6510338081) (lf 1130514569493037112) (lf 6510338081) (lf 6510338081)) (node (lf 3375413) (lf 765702102512386084) (lf 3375413) (lf 3375413))) (node (node (lf 53330676293661) (lf 8855256909476329340980) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670170696942895236) (lf 1130493675550572552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755017) (lf 738665111585325064) (lf 66527500755017) (lf 66527500755017)) (node (lf 3441003) (lf 7453340390867895566392) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630814725) (lf 837755296893321244) (lf 4630814725) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 1008906380545622070) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396716473473078755400) (lf 1103486372377247766) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2007251) (lf 8781478918390379118604) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 131953475846196) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 1117018059967332416) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350171) (lf 1103503965503078436) (lf 122610379350171) (lf 122610379350171)) (node (lf 925761) (lf 6789122479731647971354) (lf 925761) (lf 925761))) (node (node (lf 120409073885339) (lf 15033417824) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015844192414) (lf 8855419057754612645974) (lf 105015844192414) (lf 105015844192414)) (node (lf 15772459235) (lf 1103492972534120516) (lf 15772459235) (lf 15772459235)) (node (lf 3227973) (lf 855774095059959844) (lf 3227973) (lf 3227973))) (node (node (lf 6644080675) (lf 98964502741044) (lf 6644080675) (lf 6644080675)) (node (lf 126458200178882) (lf 134699301928968) (lf 126458200178882) (lf 126458200178882)) (node (lf 136905372803273) (lf 8191237149027105013768) (lf 136905372803273) (lf 136905372803273)) (node (lf 10470121500) (lf 1044936275599753272) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 13490069641) (lf 8265042150715703230492) (lf 13490069641) (lf 13490069641)) (node (lf 1450033) (lf 1026922976333267002) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1130494776270176282) (lf 14430134419) (lf 14430134419)) (node (lf 2007221) (lf 693635711844433940) (lf 2007221) (lf 2007221))) (node (node (lf 10537312389) (lf 12482773050) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558581) (lf 8412670170690432434248) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305045) (lf 134701315194918) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 855768596964950042) (lf 3326221) (lf 3326221))) (node (node (lf 1279039888305635348) (lf 6863008545114027376684) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1859779) (lf 1026943868799320160) (lf 1859779) (lf 1859779)) (node (lf 130307766132933) (lf 134705073340504) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375445) (lf 8781478932684030279718) (lf 3375445) (lf 3375445))) (node (node (lf 125905692565667) (lf 1008905281033994292) (lf 125905692565667) (lf 125905692565667)) (node (lf 127556839309448) (lf 1130494775330652172) (lf 127556839309448) (lf 127556839309448)) (node (lf 9224444023324234301610) (lf 6124985642184786214924) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 1116991672963498036) (lf 1044942872669454404) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 95118293049477) (lf 9150593952646429409308) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 1053944575842664506) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 1130494776672829472) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121032793) (lf 792714903646765076) (lf 8121032793) (lf 8121032793))) (node (node (lf 12282224791) (lf 112163608428616) (lf 12282224791) (lf 12282224791)) (node (lf 103916399648923) (lf 8855473093253559795784) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025195727) (lf 1103509463463952426) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375389) (lf 6789194540624220913696) (lf 3375389) (lf 3375389))) (node (node (lf 8117414157133615939732) (lf 9150539918246993887276) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 117111747289283) (lf 9150666050922397696102) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777063) (lf 8559919828922833928200) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244383) (lf 8560118005998136262698) (lf 3244383) (lf 3244383))) (node (node (lf 15436406946) (lf 8264979114614571089974) (lf 15436406946) (lf 15436406946)) (node (lf 8634058124478226456714) (lf 1103464382010146836) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826572574827) (lf 6051225687487578062860) (lf 69826572574827) (lf 69826572574827)) (lf 116557561708628)))) (node (node (node (node (lf 1597603) (lf 8264916049926136627228) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 8486421108292781178934) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 1103512760522489876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507124990184) (lf 7010528436916257636364) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11879456905) (lf 131952938975276) (lf 11879456905) (lf 11879456905)) (node (lf 9002839869819446395028) (lf 117656200593472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769417) (lf 1130494776941264932) (lf 66526963769417) (lf 66526963769417)) (node (lf 1810621) (lf 792716003695263766) (lf 1810621) (lf 1810621))) (node (node (lf 101165137297544) (lf 123159664394326) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362592315) (lf 1117004866230616140) (lf 4362592315) (lf 4362592315)) (node (lf 6510223393) (lf 1103509464403476536) (lf 6510223393) (lf 6510223393)) (node (lf 3522869) (lf 7231916400593078714404) (lf 3522869) (lf 3522869))) (node (node (lf 10805829789) (lf 8633913994989921583156) (lf 10805829789) (lf 10805829789)) (node (lf 15503794371) (lf 1130496974085505032) (lf 15503794371) (lf 15503794371)) (node (lf 66528037642313) (lf 7231889363602151653384) (lf 66528037642313) (lf 66528037642313)) (node (lf 3285391) (lf 8560145035292481929272) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 8633913981795782049820) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 8855473083357955145782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513271053890756680) (lf 134700241387542) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2023635) (lf 882782498684698636) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 12214337590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 1117021358502264896) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 1130534359360454692) (lf 122610245066907) (lf 122610245066907)) (node (lf 3219847) (lf 720660608680460314) (lf 3219847) (lf 3219847))) (node (node (lf 120409073868947) (lf 15301853284) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362592289) (lf 1080981566769725526) (lf 4362592289) (lf 4362592289)) (node (lf 15504007363) (lf 1103509465208782916) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 90165859713060) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 9150485879449511854132) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 1103509461182251016) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 909801897425715208) (lf 1925227) (lf 1925227)) (node (lf 85771236130844) (lf 882809985938522174) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 1400971) (lf 7822338307344378200092) (lf 1400971) (lf 1400971)) (node (lf 11879678096) (lf 8043699252721969889338) (lf 11879678096) (lf 11879678096)) (node (lf 48933972369429) (lf 1103483074110750746) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800663) (lf 6789122476433113088020) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295408773) (lf 13422362688) (lf 14295408773) (lf 14295408773)) (node (lf 1405158271937331252) (lf 8265105225299742343240) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14832803997) (lf 1130531060959739942) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 1044919782925271066) (lf 3277077) (lf 3277077))) (node (node (lf 88521223397517) (lf 837764097147093036) (lf 88521223397517) (lf 88521223397517)) (node (lf 42336097181763) (lf 9150639026026098540640) (lf 42336097181763) (lf 42336097181763)) (node (lf 9003074085041039229092) (lf 1103509466953613406) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3539285) (lf 882796791798988838) (lf 3539285) (lf 3539285))) (node (node (lf 125906229436549) (lf 8855473082258443518004) (lf 125906229436549) (lf 125906229436549)) (node (lf 1486246156249423938) (lf 1103483073171226636) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 15906726117) (lf 7010429357724455305228) (lf 15906726117) (lf 15906726117)) (node (lf 100064887291958) (lf 999910174259609674) (lf 100064887291958) (lf 100064887291958)))) (node (node (node (lf 6346382602072256233604) (lf 9150638988642703196188) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824099) (lf 1008916274136809536) (lf 12550824099) (lf 12550824099)) (node (lf 14967038163) (lf 1130500274231050272) (lf 14967038163) (lf 14967038163)) (node (lf 136905775456441) (lf 7453367392674450538516) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 118209782145171) (lf 125357748158536) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911211163) (lf 9150666034429723279432) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245099727) (lf 1130507971886301232) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178785) (lf 855771895499833376) (lf 3178785) (lf 3178785))) (node (node (lf 10805829787) (lf 9150593961442522431532) (lf 10805829787) (lf 10805829787)) (node (lf 125907840344261) (lf 1080992561886003306) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 7010429355525432049672) (lf 131407143526567) (lf 131407143526567)) (node (lf 3514795) (lf 7010591507102250238000) (lf 3514795) (lf 3514795))) (node (node (lf 1400875) (lf 837769594705231926) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1130491477332590612) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735143) (lf 693631313797922828) (lf 8523735143) (lf 8523735143)) (lf 1117018061242564708))))))
set_option maxRecDepth 524288 in
private def p31987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20f6346887d10920c8441e510d80ce442e0289109a1ba1b4a883c0ab01d144163588aee93c702844f151038d1a43124f1c17f2102006c0f5805d0c8e18ec85782d303ee025413386050d1e187a4c3d081015e05f24b3c9870d5a259a4d8c9e30d5a26c2880c19901d243fe8668702a1fb1d5439786d6a1f7026c117825ea1f314ac281487f90961acc43f50f78d522b0286cc05b21b143d6349869102ee1a24401887f17f6436604d822f21b143ce007803902fa051a878c1a70a552d8635c8b6091df1a24477894ca1df318c0f58c3891df1ab447750ed84da0a2a875c26d05e12dfe35b8b7ea1d309b414450e780ba1a24346821083d7061c0f550d380ba1a2c34690d2981f0174345868d004a009c5f18c0f21a702bc0b08146913f09bc19482f08db71b6c3d886c49127095c44986bd2172228c44f90d2a1cb316c2e08c6691271a3444983328a0f141c5c750d38d4e2282449c8930d12024c0c6860d0b0a434a86bc243048a330a6acc42d0a112ffe04b90d6912742bc349869121c642a40c4818d03222ffc0bb80db0a4a22444508893112e126c6ac4bffa1ca024c045808f17fe424487390e9029e224c64a50e9912631ba873c89317e14246045808f21212ffe348868b0d1e1a245fd807f010a004c02283fb082d2fee5ff8bfb178a05345e64bfb82a6053c5fd4bff97fe313c0a88bd0a1cb20943538822a1c71a341738330a1c303a405580a717f5326e3458689206e33b244fc6890c8618ec4518c9b113a16242d585f7113d437e38190dd8f561b1a521d03719a11c9e3da872694831a245218a410bf228f286dc7b10da1427e317909f0f014366021807ea1af016c01c807ea1ab1a4c3488039007605ea869c68d0c8e18ec1678330a1931a3485941eb80ba07aa85cd0c9217a427485c50a7814a02ac8538c5aa1a3093c35e50cf809e000407450cd8f561b92865c7af0dc1432602d893321731af412790b8a18f0e7c01050b984923392855c2b703e91bce3cf86f299371a2444e88a30bfa226a499c68d0d12326a35ec6930d1e1a3434490ab0d7a016c85c90bf126608e464dc1c1042924ce6aa90af193642ac35e822719f61a443468689066606446b185270a2a24cc10188d8a18b062419950c387a6016285fcce3217e343485586bd044e092c67d50bf848a338a85cc6bd215608a411790b919f542ce15283308e1f009c02746bf8f5e1c3a35ec6bd011e42a235ecbf5215e326c3498691217e33ec85990a9032206340c48d63189631cc0bc814f01561a241258ce303ea0a9407486e10dc61af435f86ff0dde066c095812909d2080c44050b3a15642fc67d86930d1e08fc0dc90b2a1831ec437750bf97ea42ac85e90af1936085c346868b0d12088c10a8cbf0036007c01790a718e6053c03386cf0d7a1bb41998093032206341fd8d631896353405584ad025542f6349868f0d1a1a2411e82412177017c85d50878d1a421a85dc1bb042942e61218d0ca16f1a2c3449036a16b1bfc0cd50b38496338a0a2c05d028942ae34690ab1a1a0ccc858c08b04bd42be34690ad83060cca855d09d048633ea854c68d0665429e0c49080a14b1b843d786c2a1471c04850c7b10db5427e3da87a2a13b1a34344909b80be084280ec06120394266143803303a1425e45190938d5a22320f5c68d0d16424a0f1c1e3002207aa84ac68d05720cc2849c0b502914246020807e912b40dc6a648938d16191431d88a3112a13b42458892a11f1a34846c08b066d422e0dc81f4a11306e40fb508781160cca842c03f00b1420e009801f03c14206346868b20ff01740a4507d8852143283dc429091541e62148522a0ef1a34344860d01260cca83ac65506fa137423750738caa1a0a838c1c3038a193a837c6510b5e1a02836c0fb059d41ae0938156a0d3195c138829ca0cf06fc010506580860792831c31101b2418a390c7b50e41418e328827305d20a72830c5b70c3d417e32a844b09be036c238505d888e11923d3c7a70c5d416e37c87598f5a1d6282cc4b105e2415e3b8877f0e551dae3da876aa0ab19442d58680a0a7028412f50518ca216dc340504f835614aa826c68d060a0c1c13f820ea0971be438cc7ad0e31412600d801d0a8d06a62708073035205e2823c1c9041d41162f084d307d6105a821c6530aba1a6c2375041888a118a81fc00f003a0e4a81ec1bd037640d281dd0352073017c0dd820e977b0d4c5de503780c2108c1a983fa86131a341878308a06b1a3418450338116023428450318852063c2428504a05f0ec433683aea05b1e7c373502b884640a61d885798ade15e43275027861a09cc14d5025830a1422811c091004106fe0de81bf0c9d408633684230761407e21183aea03b10941fd501b8d02199c33483b6a033187c80bc42d0129405626c841ca02718f4324848aa0230614282500f8cce1a123bac7af0ee9403626c8420a01725b41878a5ca01325ac1878a5a8d0f19443435007813e0162802c3d500b1400e0508266977b018421183f28a0f2ec42568bbc8a07141c0498502a003077c0ec80209fff138418b86a09ffb13843504ffb838208322e3c3db0b8d1e0e3d987829ff313643504ff787b612ca7fac5851fe13fce05e814288a3113c22880209fe307040fe4fef89ce11242574fed9fda0b6c4648495118d3fb6472849511d1) (ReplayFast.packedGroup 6 0x189a18fd137048e33a2001c9090302063418f80030da21a4c3488bd704a2091412590ef190a34c46748cff223205e45f1852717a234a25ebc9090302063418f86d10d261a4462b8c771996337412682471986331488c817917ae149c66a8bd1829e145440a4a439486094c12a8cca9487338c1288d349213000c3688c21063e311c04780930d161a243468909185e085400f83fb187a12b4615869104a230e48578c251882149c28a89289213000c1258c2a8f67024c3449116863f000c0c78c2b03224482001c31f04a21b445218c630006242460287b30d161a2481b8d25095a239a521c0031212301436890af17a2313a3d9c0030da2290c48487b318c642bc6274909830a064464247b381ce000c5218c05063e024c04786910d16191c31d868f0d121a345e882d3181e09141258c3119d2085488c801f17c60fec694841d1a4a100425689088f4b1ecc3d2862e981f024c04786910d161a3c344868d048a092c67f8ce9042a446400f8be307f634a420e8d250802230a5e8c31f00061a44345868f215e42dc64584ad048a092c63f8c7b22322f44647841d08022422602cd31215e3252521c31f01ce191c31d831b055a0b4c45ec68d11aa1b1e19088bc863f000c07386d10d16191c31d868918ae31dc857818505a6332c66e86c7063e1c4e345868d224e0c741928a6a8d8f000c63b818519ba039c8578ccb0c8e18ec16986d118ae024c047868b0d121a343638cc3042a007c1fd8cd1095a1ba6345868d140e2a9c1948a528d8f000c63b818519ba42bc66586d118ae1a2c344868d05de294c18fc4ad1485000e34686c721660c7c3638003032233743688c57220e1b843d786ff033a145466a4003a192000a363c31f0da21b1c3748245180a318c67f80ab220e4404370814b029e1ebc3898be30d86014486c80291959301612886e9832a039c368819319961ba45eb91350ddf093466146c7832a039c3688193063e1b1c66586e917ae44d43688c571996330c177868d11ad1ba63688c57063e023c344868d029e0664374870505de1e7c66186d50422085c01280668dd302ac37781288d8f1b1c15680e718090c7e073868d063e0a9419886e9055a1b1c602c713180a00940148be3195a43641228c30980b1b4463180ab032a039c0c986910d16014436187af0dc203ac23c90f88e2734a41e48d2c8d8f1b4434682a506620ab463180ab02961c4c0cd87030f561b1c372805301d611e469483b901260efc6908bdd86960eba389c68d054a0cc41568d2d0a3634a2377c68b0de21bbc3d587b10dca1c04075819b08f2143c28146e98d1a0c7c1528331032a1b44349869118ae332c055831d064a1ba40a581770252036c37886ef14c633643d587b10dca1c04075848d03351ba60ca86910d1a21040cb852b14e10c7e368831f0006315c88386e10f5e1b0c3748c9f0e2300a402746e98116023c0278023004a2f5c86c807f198a08a486b40038da209140018c5d0dd2314c887824b18b51ba636880930d1206c437482530ef631cc3898c4a8007091460291070dc21ebc361800317ba1b9e012804e8007441c373879f0e221b843d786c301261a24125804f04a6000c0148c0f189707c42b3860c981f33ec8878cbe863f0c7c3498691032a1b440bc8c05980a441c37087af0d861b9c3cf871101261a2402782450496094c0018029194e07c488c85670c1a33ea602c6d1048a092c62e911918b50c7e368814b0d161a2462b80ab220e1b943d586f1025204ac52184ad19ba064418f8cca8da3023c34586470c761a2434681eb0312062c0bf8c0f18961b4489182d31996337463b912f2262330c8738215042e006c0a3814b180a0cf48938cc5224a44643cf8bd70daa019a602d12f0332440438291130f3e301436a90d300ce2f5a891c933031244cc674893301261a2412a912319f544de126824319fd44ce0c480931a931a24126824f224634d2676d0371a911b46607817f0312023c34586890d1a33b46658c77225e44c466190e7042a085c00d8147029644cc3d886d100ce2f5c89ad119048e3312899c70106460662898cc0f03120934665512f804a009c5eb90d3180944b612a8cfa99db44b449982a50312024c047868b0d1207d400f83fb1a4a0934676512d926623bc0c4912d0b820954674512d926606240498689224634d41268cfa9897303c47781eb185624cc61790b7187a1704625912b812644a634491238b0a183288fc515087d433e04986890aee1832607c18903d644841288c0e8dd31b2c37490ce981f447c0f581890c8e18ec0f682d302fe062c047868b0d1a303c6428d31009e1b0c36386c90f5e1eac3cf86e10e06449407480ef146202942759122a24f1a2c3468a31064227d2892c7050dce023c345868d01d203bc05284e72247051c0a5819aa23f447c0c481eb2243094461c511f8312023c34586890d1a0ab4607804f0d8a1ec43688245049633fc67490e72232085410b8be30036019c0a58146986333fc1568c30a17743343784ca78d121a3465390bb19c9443e0dd910e8e6f1eac39b511d837608f288dc61d04cd446602d86890d1a089c10851178c3a182288ac1bb03c1444e05480a718ae07ac61550e18d161a3487080e900ba02940a3493380be24ca888c3752001443e344868d00be088c109487da1be0662424c1b92155)) (q (ReplayFast.packedGroup 6 0x1a3c41e8a2d03d529ae00e83988dd307ac0018933049a2e7a0f5c21100ba1a2c34681eb02fe052400d8c5d0c671a24346821483d70844374800317523214665812521de07ac323863b05a6017434986910c661a2c344868d0c8a317488c8215003642040a3818b02fa34c408a8d111a5a1a0c292848b05563fb42898a3494d31adc0ce49f5807627d252fc3d30c3d27d602e86930d221a2c34690f2907b430c30f46e9842207ac323863b05a63394477805d0d261a44345868f0d121a3462e9119042a107400d814702fa0454374883d07b6297c53489f4907b30c441e4a6985520ab466449f593ea280252fcc2b184a30d419d82a71401290e0c08094907f2d143568aa0907706e40f248398d221a2c34786890d1a00ec01c90d5007e2fec20f883b107e0f6c41c42118422290c5a54a47813e099a521c211145b10ac8944211842228b4520cc0f199528f601e8058945b084463b49f593ea0c845114a1f885202524fdc6ab10a122f601c87b38b5a0162108c21114d6318a165c40118d5084652182cb1a4a000c5d482110116023c34886330c861a3c344868d0f6634a46998c5d03fe443c88c821517c632b42af841d0022100402c890d07a2152c69046a38072022c04786910d1e287a165ca4305961a8a41ec8bd117d0b2e10880930d121834045808f00061a4c348868b0c8e18ec347868d05960b4c62e9119042a107400886e9145a06140bc8a3d107a27ec5cd483d855a30945e4883d029e0c744064a3d8dd227d40938b0a945b12b45f84a1f991e02024fdc059074a43e241ec68d184a31044fd8bc88597084434487b30116023c34986910c66191c321863b0d1e1a340c0818f18ba443c88c82150abe05e40088ce5021e0164165810707a21ba45fd84ad107a358465c854b1a7927ee0a78401107127d634586890d1a27ec4fa83db13dd286e34885270d1633c463d8bdb187233d428a8b06912b04540bb421180061a4434786890d1a317402f9119042a0044108889518c6319c5c78c5718e62f3404f809518fe28f450d8c6b18de107463884010d4a15a458b489584221a3462e868900be085400880030d1e22545d486bd013e025463f8a3d1436312c694861f1a661844534489584221a3462e868900be0854008911903fe191c31d868f18fe339404f8a2d012a0b4c50d8a3d0c3e22546a58cd11a9a35145eb86110ad21a945bc48958d1e187c348841d14be225450f8cd9055a29a466a861119bd287e50f8a410bfa17d4523489599c60ab444a4a3d813e00448614a1b813e0e8c02c48958d1635545fa88950802286a516cc5d00be1a34344821500360044323863b013e043c04a82cb02060e8402c4a1f8d161a245168a3d07b6287a585c68d106a20bc19088308423317421586890422182252fc68f0d221074345868d187a31045e4840114be2c2c1948a1a99cb000c1288b9a99b312b461e82ad19b9328e4178325106d323e20b83d100b1317662e824d0496332a62ecc5d19d130c666882a71a2d1b7e3cf86de863f24cc18f4c0f848a33fa602c61508752d2619e8198863f44dc18f8ce494d7094462b4713812a026c050817c8ddf10ac04a46e98e261ba2001c00314d62d2485c86ee969329ac5a48b4b926630c25a4ca4314d7303c0018a6b0856323a535ca6b169209146654b49848e29aa3d2c56b0f4a1e32535c00319fe10ac8948c7694d31a2c3448b4f169617f45a446ef9486328c85f4003981e000c60286ee8007000c346833319b12996345868d14d629a42758a6499b31bbc499842b186133162bd861e8ddf000c34683330ddd1cfe3d8873e997f017c04a43f780c20fda377ccbf0dde332c52180030d121824108824b19d11bbe65f8a4300061a24304821104a21bba108c6890d1a017c1088cc384ba025265fc42b14852f8e5f1911919d12c1e2008b06991f1a3c3448c8e994f1a2c34483fb80c20fea4a4c943129217f44a84ca38492094c6624bf599f644645fa4c9f877e10e264dc05321be067264ac08d04bd323e304860d0aee189a645c33d108531fe348868b0852142404a80a10a5531de1238251198931761288cc298a7023413346bd8d7a34d2627c02500d5311e169810d0595303e00190a897e3094466e46a384a23342001c00301261a2c34486a3206e44a460746a38006024c62386a28da31ae455346a38da2000c49980930d1a313c602818d0d7a093c61790a70d4604ac37887ab0dca2fc2351c0031266313c0498c050d7a093c63d818d185e1a8c346814b029e2f6c86c8ca30052013c36187af0dc22fc2368c00301261b44623c183180930f662384ad187922566b184ad112930166a4893319d244a460246d18da206440018933189e30c66028c308da31b4400189331872314c0c98c4f21a1314e0018933187206341268c4a912b1a2c3448894989f44ac0014c4b8d161a246989037095a349261ccc9b095a33d2618cce9049e34d25f8d0b3220d2fa6049808b011e1a2c34483f701022fa42568bf0981f000c49986d111de43946394c05849a44b2484d0dd0ea11a8e001809312121a8c67f912921711a8e0018933121233943688c5d05de024c34586890d1a40dc68291291a1a17043518a7697af1a2c3448cec969b1ab45a64bd18af607da484c0031266024c34489090c1242e418f49098d1e188c001868f219e) (ReplayFast.packedGroup 6 0x1bda6a6c2090ba9352e29b855e9a93082418145c98a621722259c4470965351602d8099012934f600781e09a6b1a7434f84169a67134c2654d31808a020214bc297008e079a696c02d00ce34a60f58d25a1961b3a033c15300cd348632b865303cd345e29e85d29a23133c26c8143001e0202686c0390101341627f8453098933fe0c380b5028133ee25f8aa09843019c610819a99eb02ec139814099e3027c676c03f200933a632781bf004214e40f44ce588a6133c27a84c499c70d2c242883c99bf00c4202806a99bb0f1c33e85a097e3177c5f84cd98282051405e84c499ab00a402847158a8a1c522c1c57d0b06193a668c5470c9d332e34e861e9973137c3504cad86ae0d543274c9b862a0a6a647c4d9082d3216118816f17fd31fe3b684ae98f70cec41c4c0f8152303a63bc429076d31ce1e783b098e3063404a4c6f804a0efc2028c6b80a244240344c678d9a318e3aa843e98bb17842ec4c5b890a142a62bd0cb2169312e29b855c98830ccc19a831104f240d261ec3170bd208fa61cc191202d30d629e85d89863112c83a4c2f8c060252615c0ad020530960cd80691843436c3804c0f80660a1c0634bfb846a0e5a5fac42d0c152fc629b85d897d317742ec4be380a6242421c4bdb8792146c0298bd7a1be066a5e6c40500d12f261cb85eb20292ee628d819a976b15d41db400b81d640b40054bb181160cd25d6c34b07252ea600f8394974706fc0f24b9f8ca21a825cdc51308fa066c87f80ea972f11840644b93a07a07825c7c34b076d2e1e26e86a096f343740284b4d88561ed61a583b08f630f24602423b8d821c5a11bc23b0d3a08da3d7c34b079e0e5a3a6c74d08711eb61e790288f57019c3d4c79f0da51e9e86e805286a30d2c1cb416b82d605b4350423586a20d3c3274233846a08ca3d1c04f0f434294883479fa1ba013a168d0cd220d0b26164864105a11e66810848a8f2b0d4c81547918ca2406a283c6510a0d1e163d687a68e471eb4391477f8f5a1e123b2c7ab0f211cf63d587648dbb1eac36e46bb8f5e1aea398c7af0e791cb6398872c8e3f1cc438f46fd8e621bf23b8c77f0ee11d763bf875c8e931dfc3a446fb8efe1bea3c9c7a10f311d1e3d087468f0f1e843c346c18f6a1b023bec7b50f291cbe397877c8ed31cbc3b447558e5e1d5239dc72f0e751dee3bd87928e1b1dec38647798f3e1de23b3c79f0ecd1c963cf87248e0b1e7c38247358f621cd2384c7b10e1118be3d4862e8d831e8c317400b8d82002a35dc6bb00152d2e333906e962f19a48394b0b80be411a583c651201d0fce03083f2810f016c043408380b6020a2afc6530abd0a7e32b829e8543195c15043f580c20fd21fcc06107f1175634485d4842b017c10a420d80be0832107c05f041d2a8e02f8ffa8427017c10943058d1a0c12340c6510d0111c632a8470898f1a2c26345d98d121762264c68b0991132e34584ca898b1a2c262408180b6020203fc05b00fd021602d80848abb194c2ae45658ca615922b0c6530ac1158e329856288ef195423b44738caa11ca237c65508dd11d632a84748baf1a242eb45db8d12176a2e9c6890ba50a7632b829c8547195c151429b8cae0a6a342c6510d091a0e328868286171a3418543078d1a0c1a181c68d06052a8602e8ff2828701740a1414180ba05020a3c05d028d133634584cc80db0f64036463380be18ca532c66720a9290632b902694370d4c80f49f5807a401a001c0031771278e0018bb491df000c5d8489580062eb243fc003174521f60018b9e90e7000c5c34845869620f621483ae846708cc350483990fa013a3a1c51b0792326a38ac54300411bb62f086a08dcb1c6c3d087148dc3177431341758bd61a820b9c1750d3e05ca35ec5ef0471141e3348680859717bc20b42118a12142c22984ca80db052488181490d1a01b419842038e5e1d0a036c68d029218ec323806d059e0634199406d854a052485786930d221a24346833303221af40368203221e446484e8179042e1bb4871811517f621fa101c2a500da1a340a483330116023c84a90af0d261a4432386430d1e19141018211007243ec02c8115039605dc05f802101020dc420b42118d1a0524199808b04be42bc34986910d1e1a240bc823f21c6045487a8bfb0d66212a101c2a500da052434683330322000c34586890a0e20f2036c6bd02921a341998191011e42bc34986910406443c88c909d0c6605e410b80110dda084408a90e117f61b8437287af0f561b3c378821710722f34165806c907302ac0958be907b601b2376c003171e2e4c2838b97170e02ac017814f00ce04ac374c6cf0d471ebc376420382921a3419981910126022c85786910d121ba4351824b0b82080c62b8cdd217e20e4256860d00b2149c1d28a648d4705243468333032242bc348868f18b61a8c20e8a1a8d471a340a48333215e1a4c34888950d451ba60018b9b04962e7a35ec149212a30ac37486bc907b2d3455146e98292425434683330322308461e90af184a1a4c348868b223205e45e4814f108a1ab443946bd849630ba18fc2ab117d0846348868f083905260a4831f029229040a48c7683d7029c074414983d6084402e868b0d1a1af40bf8149003607d40fb857b13c51af60f586e91a4a24cc67488ef0b8228b435e46e98dd2027c10889f504ce))) (q (q (ReplayFast.packedGroup 6 0x48460f085629c03054c0a68e00a41f42d41c9520d89a61072905c23104bd48260a98068a40f19c41695205805a054406451c9806a4722901c153184948062ae864908e947fe10f806aa3fb14d42ae51fb8ebe1c7c14751f9822614aa477c5e90d4101b603688ee9aeb36f42018d748f53053c3d44d878a6a157a6bdc4dd20dd1ea601287a900d135e62f7807d084135a618883329acf359c6bd8d65029e35e26b3cd671ad205446c34d6782a605346b34553839e154a8fbc3fd073147d62f2855ca3e700ac028836d0e6a1b128f8c52f0a9947be2f686a0a3db19ac1738682a3d71cd41b551e98cd61a0a895c3172255479e18686a0a3cb088c12f51e389aa1a828f0c7b721d943562f681db21aa0a6a3efc6990fbd477e324864d0395477610a820f04f2476e1878304a39305442568bcd0dd247228ecc4df08dd2de65bc8750a3af004c00c801f08a211ca3a0c3ff07ba0dac39b8740a3ab408c1d851d388560ec28e8c53d0bb5473e046860ca39b10348e5c34d07e547260548151025512fe25f907ea38f41c40fa51c586223ff28e1c4ad025d4706044834d009200828dfc4c1177946f605c8481020546ee26983e51a0946e604b8058a36f058c88051b5884e172c1ad83f4a36707dc00b8094a363019482d51af889646b6338864ea35716e434051a986ce469e298854ca2630b8c89851a5830632fa8d1c3eb083d37ce29a8df2a1c3157c2ae804b21c1439629890e50b85035613b80d50541468618b85ef00fa08f28cfc375070e008282dc15b20b6119a535c00f14d546760228086986b018402f8c34a3373d0c7a685c11ead435e86b878aa333199c2d78684a32f016c02f85ed03b608fa757cf771c6a086c7c44bc980c2016c00c800d179210626f9c5a90ab937be7578df307fe37ba757c40108063aba8cac62f23271d7423151918bca1a828c7c4e1083946362ec85db0bba182a72fc6010c41394672f8e51029e37728c5c19502ad46268c6871ca2fb1e1c38d517b84d60a2a77dc4d720dd3b3672e814f1ba9389610e82191c493ae6708821b1e393986030805b0839381e298854e8fd7023c030833702911eb6328844b20de19a484a86910f5a1a0232dc06100ba134432d47e585161ede38f875e8cb7113426542b18cb60ac43f58015011e040c197917d0fca1eda6fdc5b10d011fbe2b6864e8fcf1fb435688048fcb043408487ee8fbf348411f47db8bd208f23e2c7870a990ac6158865b8fca196c3ef83210fb50ac6158918a8e473bec76842b18fd64624047832f0e461fac3f2801502060224030805b05621f1467284d1035a1fbc08487e71df60b6c8bf47e780ba3b6476882db0fcd1fbe02d805d0fd31fa46fd4723811e005408191850e461f123f4d17b1cc2054470347c58d661fa2391c08f0fd61f9419787c505630ac432dc31d06521fba158c0e72312049c32d826f00be01741788ecd0e521c8c12582b09bf737ec75c518d8eba11928c5c6b30fb5462635987b8a30f3b64780814f1c754616030805d2307114c2655109804a01443fed109189d1fae8c087fc8fcf1f9c24d87eaa3031acc8bfc6a70fdd1ff600a808f020645fc08681a722f21fb435c87fca2ff0054047810300b601740b9810922fb45e43e54dff82a605346ff47e58fca1f826fdce5302a637ea8bdc14d029e377a706c1511c191f9635687e4a2f319a43414efb9c56053c77d5177838207da8bac0450105241e48b890706ca23e28b9c1c70392193a8b8c64f039240d21a7c34f08960e642d4839298e70d2c639516f836207428b6c18905fe05028b5c0a122d3060c04a5167814245960c28094a2c710ac1da51618446457e0dd820c95ef16742cc8af695e7164c2cb858f15e545768ae915f0d521ab4561515f97061adc563515d8d5e456e35386b31589456622a848306ae193a8abc453203545562988550a2a732fc04a805d2069454620083ff1bc1453e2ed85e107e5453625683dca29716140fe5149921210ea5cbc035172d451e81b8bbd228b17842ea51438792014236dc3c308c21b6c0285141814e02ac6e846db8db6032289fc0bb20fd42ee09490bb01d544f60258020a27719bc3275139811a182289bc08d03ee004402c5135830e02d4081513388520ed2879c42321e544c61388315053944be17f820c85cb19ac1728682a25b026c041512b89c201f40be5129916e22e42cc88b2a24f0ba414e512589ae14aa74ccf5105523a62891c445091a1192890c4db0a49446606c829ca22f135c350511389ae11ba887c66b0b621a12881c453098d44060578140a1ff113483a50f9889a11ba87ac5dd0d4143ce1a983b0a1df17a42dc50e58a9a1dfc3cb50e3851a18ac2a8439b8bca189a1c8c39100260e6a870c34d0725352e2d88d4aa1af1c7c14450d58c96158a869c4f50a4543461748682a19f16c42ae90c98c7a1a0285fc5b10ab942d6268844d08e142ce1399034a15f113423a50a98b661572853c671059942562258472a10302842918185203141ce324855f0aba012c1a78392a0df112c23850558712158a823c67101f60b32821c209061140ae29b85d2a04f134c1f584c4a043135480d501f8ce203ec245501b826e131a807c3832085401629d80209ff714ec29c80209fe711342624fed8c7a158a6b1c30f0d41358606d847082b303140ac4d558e4e) (ReplayFast.packedGroup 6 0x24c1f69023098e05ec82681c70c7e041408992f4a5f3131c97bc6370d414bd61678334a5e7201c70049db961e1aac58f49d193b61aac4e852f184be4a9296ac01b041d48461ad834d24214a8e2b1855f0b660e4a85fc04301011e6e187868d25aa4a8c3cd92eb173e12ec18390350c9609fc13c83350116024c1fa8013069a020411f90bf03cd4bbe06292eda5ce4aae35992aaa5d74b84974c95325cb1ab447952e18d661a9c47a52dd8f121e2c38f875d25ba0a32506c2dd14194b763168466a56f17cc949c58b0c3d47763ae84688f371e6c93b865125c22ca23cdd2d525460c3c34692dd0ca22e7c97084b909764b9455681ff07b22d8455485c90f2e1e6c3ac87490a32477443c86ad108d477653280c507b207fc55485c90f2e1c64102929323ba23a4950c6ad254228da8eec20504f2477419692b6a5270d6c2a345198d721aac4288a8f018a0da428c4abf957e1ac4949451988d2146420352dda5ba4b32973c8870d5a213a972c5b10c4e088c734c55f236a187a72dce5b1cd2053c6f652e38a6a16942af52e1899e358a96fc45b027e131a96ec4cf0a454b6e2178406a0830da4820526186a64982951c4d5026e4a8a96ac30f0d1a134c96a4fef954e3fbc54f486f892221ba6b1c68d1ac54b660498334a5af00741fd52d58d421944969c52325994b4696886ad0d4e2a92968caa70d662d42943d2cf259949de93b86ad250d49de54c86b316692d8e9449276955f2abc35b86b30d722d8a557d2d10d621abc55752d195861ad455852cf89b2148a966cb5f25971ac435986a715652d7e5af86ad0d722d9a5afcac70d562ac255fcabf0d722d7a964d2c90d664942964c9e90d5a26d2963c01b04294b163c985c8a587004c0f352c1833e025295fc3fb257b0d6c1a6855ca57707240dd855ea573061c05a8142a3fb169c8fe4feb89d23faa95bc6510d1a193c8ed866b06694ad638c828e91a323c416b88d0a5670b5c46a4f879f063bdc28a8f8696b717dc2fe8b5a93bf17dc2fe89dea563125424f8ad2a55f008414092ad88ae193a955c6a710a14aa631886a0a54f15cc30652a5884e188a923c65122b92d5e923812095532aa435686b916ad2aa655c86ab15514a4635686b314f14a1693590f7a50a1ab44eb4b3396662a643548a9496671ab435b8b32965343dc35686b9165143de54986ab15312b1656286b70d724a42562cac50d561aa45574ac5958a1ad45594b7f953e1aac54d4b61a50a275c35689ae93a71adc35c89d2958326bc35a89b2957b2af43568b7e957b43dc55e4aad955a1ab45b04aad95822ab2951c4c70c6e1a2c6b152a185ae45ea94fc04b08412b063558ac0a53b0b648bd529b871a4a660ee85629107220c0628b3093cf279c35486b7136d279e4f386ad13654a5e0bf8094a52b0e342104b5596ae1aa45aa52938d662ab2948cb650d5a2aba947c49909362172506c2d914194a36825828ea3f747ec234528b832e055a944c6b915324a1e3538a96a50b1ae435589b6a507070410a52818d6a1aac35c8ac4a4ff02bc0724ae18932126c2468ae0a4fb0bac08e527b8b4a183293cc6230b5a183293bcb270d4e2ca2937d26f0a22146c649527583120252939c49b091a272a938c17f035949be64885151aad49b624c849b137d49ae4da92518d4e26da75cc03524a11f7e34a87de8e830d243a04e259c4a3ae2934c0a10359490602d9240a447178c9115205815248128ffc02f23fd2f2626c8bc8a347134c8d151af8caa46ba890c1a7224145be014916e95ef163c57b50bb815642ea688c4db1a21019e0168066a4cf179c313510d804a443292fc4d524bd07e60e181f8a457062c91552658316484a88cc3152231487e04d921ea41300b49044d7989c235e2929c1910669455e26a91569a9717946a548bd812e22f2861c09f218548861399252a057177c81544bf831612fa2b8c5712441465e1899196a263036489851b9807246e267dc18b19f52c2e2e68b0a8fd71a343f55257a4ae498c041501b87ee0fd400f83592036084a931c011041d498621183f4a4bf04dc264525d8d3a1a6c92dc137098e193481a52598d36148a92bc08d041e007c1fa48398d7220e292ac63f0d01494e1868302a4a31184065524f8036003c0f3524d80361a34185830320e20c442298142a417026c90541f9856607e2925c5370bbe157a8a7d14f0ba94926139830d0609491e6158122a48710b40c885089d7f011c0724e0d9f623ef42e08f769c030da48aa4b6b9c02383475f4ad789ae11c24dec0a10a51166e2cd92428b3f19c433783b28b2b166c2ca859f16d521664de8ad7018a2162922c8ff2487167c49e48f786d20d9c47b4af38b1a166c2cc8af895e32bd45798af08f5700943d5507d88fe41f225fc0bd097d490604b9016a47f0f2428d843e9a1b025c686523d8376079291dc44d098d48e60c59100a46f193c11a92358a820082919c34907fe0f72918c57523a548be0e0820ea45b315c883436d806e0ef42a5836ca45710942608508a1ab0c4c86a4807900e205c0e78808a453097c2f4826691df136c18b88eea44f489c54984911561489e2468495152d48960c68334a447082411c52218c7a18d4321864920e207da90fc227243b011403f521b82be020290cc15f0285485e2238462a40700b4901521582fa050a909c4c10285)) (q (ReplayFast.packedGroup 6 0x4c1e16e82d9117d4136047904ca6030b7447152d385ba24d2958c4250a1549ee93d92d295db017497f4ae195da2b8495893009e133f8c78485151fcd4c16979830295db4c1c9828aeca60f2c84593849715a94c16248849d15bd4c0e02e801720152bb6576848f16754c06591849315b54bfe182830700be4bca97cc05d00be0c1a97ac31125e60084099900a9f8f02342824f03a5ea3f1c28d8f02a5eb144c2888efe9f933c047e285151f914bce13f828100414bc602e805b02f54b6e0d2817d012e046a969ca3505ae2ac295bc3031616193a8c8c65323214ad6329868d04fe14ec32752ab89be0c44329868d0d42179456252a1963e2c041ed92daa38b137c8e2529d8bca2e7a33cc55d0cf21592949c44b08dd49ee16c82dd141149762c4925b88560eba826c1912099496632985eb1095170e26a925b07da17ac2e152378d1a008413f9236a4230d341fc51dd808201fa8e2c0db08ed46a62f48d62a00b40dc9308409200a113426884c70caa1a342f386a105ee4b7c03091a90cce11bc1c59236a3531024226907521e543e626890f895571ab492b8aaaa327073c44b518b871211ba8c4cb430d562d42891c66f0a82193a80dc041013601fa805c20f20693fbe3b58feea00b10249668e0189ae148a5b9c64b06052dbe16e88f496a71ae443b4b1b8bca14d42d2855c956f2a3c032896c951719b4327452d8a5a455223ac4d1089a012c023847493171794908474b8bca1d2a4c2c27906151e263c491a692f711144bcc36723521e268c987888d8317943604967839e223244dc6b10d66124454d46d18da22d12425c68d23891dfe58086ab15d91d265b986ad156d1d1602583968d83484493183fa8cbf026403f45198cd2193a204c409206d1196213861e8813119420492591651102623285e70bd20f6436085191096179c34d89b10cbe1d142048b1b0d5a2a2a3a2c5e516de1aac92c8b528cbf17a44b3451988ca17a42f386c107b2197c3bf889b0e8a073c1b48e01104a1e243a4875d0a321ab43559259108d14662f392590a3221e24b7c5b70d0d1f963f284688e8b11942f2869b0e89226e232889b0d5a1aac2f392591511226e2f3925916221ae45474825818a4b748aa48218d662a3a3cbd1dd0f111dfe23285e90bce1b0432f877f0f2e1a9c35685e914ca25aa3cbc4650cbe17a42f386c10efe25b42f486b314ca262a3bfc5e50bd20f644bc896f0f2e20843bf88248f2f17a434d83d9018a261435386ab200a1e5c3c0877d24ae148c4bd479786d214c42f4854d0b16402c3cb92571135402e38c875908ce18b434382d50515401629192b6930b17a44b685e90d361ae4949496f8bce17a44ba86ab24b225ba4bcc5e50bd22614355925912f11e6e00881f48eff495c3cb877f25e51b0634d83ed24b9197e232925916c1153e2b2855f071a4012232c46524c2134c2918b28851309ac144452da2fa0a3a232d26109a60f943cd854f08ca170c95589fb0a4e14b432f92e68b870c4426983e5026e496c26386490c9a40ec1828563081a05e42e191a48cf3192c81d4465a4c2134c29184648cbf16c4317c25f0c4d14b6050862724f6188a232c0610d1a1e6c93084d325be153c33c865307d20f645b092cd155a1a8406285b1201618bc355846508a619a4881868505ee0b54327853b0a6a0084555838d24ae15943cb81cd256911963558a7f259a16c45bf8dfb088a197c2478a0908ca09ac3ab875f0d821c7c296462fa0164b342d88b61018a141c55992cd0b622dfc6fd84452246284c3af875d04d6199438f862f0a5b0a3429681cd0abd402e96685b116c2141c35686b915de031459e8dfb088a123c8c492a09bf70b9c8874ce98cd237ea33cc37f0b661574325865306fe16cc210855d0aca192431e804319d1153e93084d30a9e19e429189fba01627ec423500b8d5a1ae443c46798d1a0c4409b92f88b8701cc0d281788a9f49842a785c28b931bec8c545c389a6148c556454f8f36498497a84d307b2172433c854f0b86402c0e78523018a0f6480d92f1051a09ac50986ab1411406e26992d28b871ab435c9293039e148c35c86ad0a62031496692a10e361e1c3c991550b860d9c2f9906115dd153e29880c507b24a7480581cf25a619ac980871b0f0e1e4c80d854ea5e314c438d87930b8617cc3c3915506ce4bfc355925715564bc453f5301851e0b5434152ff956614c438d871d0f0e1d742a791230b16141c5bf500b8d1a0bb44b58b9f20161aac2918964a53b1ab435c8523126d4a4e29189808cf3134c3a245c9818a0f6435986a7157214c42e4896d039e4a4c2f985c30cf21e5a949c531018a4a7438d87872526153a94ed29d11a9172629886a70d6619d426983e512da073c2e486798e321dfc14786790a9d172613c853100c20f6437c87970b92170c0ff85f3259a149c311819522d6055c092830aa5fb16ac34252fb85ce1a1297ac4d30a462d82978c5ad0c3d4b5613582d70511435e0e7852f04d60b5c86b855088130da403284089103010c043484b91021ab4425525b89aa0c4492d52b793161aac4bf474b8b62187a3a2c5231551102606284090e8a1d2c3ac86fd08ce05642218125098d25864ba86ad12c1484600f80132421498e04692f0a4af14cc2fe85c2a0374adc2e143eda5aa498c92b922f00c2406c188813702f2) (ReplayFast.packedGroup 6 0x296e9878a5a93db0c844f65341804e014299fc8df05ba22a283bc8d511ba0c7447a46c7a0ee1b1c45f533d8bca4cd41095301a60222b299dcf8d1e6e08647bd53398ce24ab299bc55f0c960a6a99ac20d0bb1034e0698020a66714dc2ec91150abd4cc613a827700414cb613d932ca65f473c3114fe9831e04827f3c4fd0a4d234e46985d49f973fa47e586a51fcd4cb613e8020a65718343125077864a0ca446b4f7da0ee0522771cf7d1f960bbc771532985ba22ba52dca5b0652284206ac0d5054209d401052d3a5a622c25b7c8bb16de254a993c67108ae09f432753258d5623a2991c0f7023541b6338906c9df301f48c74ab181f60b22542c0d9054527ce190832513e528d651a8a26937f126c4f8433b86762a1454b849915610cee4df849d093629fa19cc33906763be298cca4f0652280a987c325064227f2981caa509d22ac297ec0b10166193a97dc5e30d121a82962c1850a154b060d292c0a56719ac97d4ffd91764acc47a48d3862e14dc32985e30d12176421388d30aba0d347fe91e307e53ff618b85e30d123ff2469c5e3062e4b1411c861d11a54b1696285e30ab64bf48fe92cca5fb4b1429b85e30bb2109c30592f58b624b32969d2d311d14b5622d84c691a70c5c11f823900e2099a452c8a511a54b1632985e3062e1a244c448d391a622e24c4c4db0d41229698388a492d3262435686a912d126264c486b712d94ade3368588a5571d5421d5235826e132a913c21f0f55485e26d852aa3131ab44f45185839e22828b8c34b0765455e78682451e3541962c88b76a09b16742cc89009e770da479d502196021ab45424ff789b643c27f7c73f0e9d3cf6046850c83530c4498180d7026e06a404a83e509ee497a79dc36715a131fe26f847096ff06ec8324b4587b64b1259ec66d0c9e14fe29f92349537179c1be841693af489c54d462d8c5a12c241fc7550e0d1e1655282d7145d1996914862481af035c96645f18bce1082298d0fd087114b63b59310880f163c49843ed8bce212a11dc66725f908463db846683bf073c45140d783be2aa40ef84070cca418c10880d7155a2b1441f8b611fbe464c11d84df0a5908ee3688ac5155a2ca41c8844706d20f6c8aa87810ed612bc272900506d20f6c0f18f3a8423418c33284070ca2077c188868d0422137c35085f107da2ab4368883f0a062d841ed900503c608ec27fc6ad126d08ee54d8ab312ce13b479e4211a0c6199420383ed155a2ca4368883f088e0f6c8f6853116c220fc10886ad15362824276823a8423084455944078ca2077c188868d0d561ae420384df0d4213fc2f883ed154e2a3c556896d07b6418c4db81cf0f0a14b658b82d50a591e1635586b912da26dc0e78aa716fe140c273900503c63cf227fc40709be0c4434684fe880f1ae4355866516521e148318aa7151e26dc5568ac512da101c1b483db0a62073c54385511fbe3fbc3c0478587da1996188868d09c213fe3728ac487db035c1f6423b8f0a31fa108cb45130214c451b8b3d13ae073c13584490cca08ec96a40d7a2ae04dc27f84d50a021a3410883110ca2114c09b86691fee13548c2926109aa04dc18883e901ae4bca5adcb5b26322d923c2c26b0cca1e127efc66920a114b6949906f06ba03042964b3789d213ac59b46e58bce2e7a2e2c5310b8908860e782210dca0a3a1f6c4d5026e0c447ef863f0c9a402c81a8011245e4c3c1f6904d0a164c6c04682e701060b3c08281789fef1a348b8900a87db135409b83ed09913f7e26a813706224084265904d2561035e06b807902f53f4696a917d1c0d2aae1b38aaa8a0b10942824aaba42e4c424e3c1cf05111dbe65683b683bf077c9664679891610a428441df83be496495583110d1a2ab45628b29253a135441f84470da20f6c3b79063158a16c42f28311138e19e23b7c1251fee1dbc3c98a65155624da368ca890d5a2c42360c3631fa63f442008e3e8b870b5c47441dfa5562ca40ef92590b864b3435c86ab155a2b143688a8f0d820f6c2038a8722222dfc281848d09ce3f7a4edc55d009607823a3c68d256d077e95581df20c62d8a0efd2f50d6a1ac4355925920c6276c5c1918903be1d1a97ac31104e604dc81d80d905412e4e046850a8b870c4409b84d50b8641345c9931b0c9a4984265529588aa4002888c5b50a0d077e2d9831104e64c0c0ef92950bca4bd485491110abd4c8621283f6a22304cc888531f88aa193a0efc0e303be0a8290bc76d0eb2485a98ed19f0ab94c6e19a830497274b3417391e9259919e633c8b930abd495e1ed9256a63317d45ae5317912e096c4745315884a0fd22e1c13709aa170c26450a98bca42a297ac5b30bca4bd433c827f0502467a989c5350ac14a862f292e2957f17942b24747888e1aac3588abf160212641b192a10e8e118a5c9c04b1725101e22383db09320d8c2178463080e1d1e3a3875aa623111c258530f82ee05ec04c8082a40f03ec903530d8022007c1c9530b81f62b8297ac9c72076157a89dc6530a6a44ea94ac53b0a724bd2936c3790ac5229645282db114d2a4e4d782db132929ee27085eb00f24a5251aca35093228624e3c64b0a76402a4dfca7b152526e64dc89bf13aa12644e349b9a61649b424f89b8a61726ec24e89c494f7127c53d4a25944a127450b5309a60e234e46982d711e5)))) (q (q (q (ReplayFast.packedGroup 6 0x194c40b858f074a2062454c8a9018a203a203c69721e2194c47e892f074a101a389d43b0b16030432986510cae22e43e5893d018a206ca20858d128a164448192db074219443e586950e26189aa20c6512876195c45c80c5103603041d28903093224d40d394408e271a5c34c8712a5b718c431b80f9033e4b6c24554418d2e1a64328865702fa46e4091811b287f03ec175543d87222eaa96dc6970d324b6c34a8ebb03164062a1dc6530ca2195448b891b0b3a163c47c83a5123150e632a8912a09f1a5c82754378cde0b4aa1ac20904160792a19cf551d4a0ab47cf4747860233ec3a3435986b212f41fd5431a4721312a17c20506112ea60088ba8a85b0104043542b8bda076c6c354298bda157a8c5c4dd23154dfe9bf8020a84f10b48b3525f87d6497a7b7c18b1edd50962298a14a847194c0b584150bda45d2a10c01f002e00441889304a83f195434584d10d41507626784db0285506e34d869f04794dee01c937aa83328941a68148a82f04248374fd99df6135c75bc04908dd399e29e8fd89273399c49c81511d6d50562f58564816702bc05984c6a827180468b4ebb8d321a5c0bb4e6782a624e24b0c21d08062582731c4dd08ed38261b2854c989b38246268153179538260a8814d179d37f66fe8151029a38226fecdfd02a63aea72ac01300b138166f38e59029e399a6fcce55029e398a49cce05029a37e22c6c939127a253c2c68944a30b24f48c288b89273504c49d85931271504e2c78599128550460fd81f7057a41c2a07c0ab01d50a5e0df8296a81b02ac095540ba2e60832a04c4250982472a66cc18905fe3362a03c425239550160e0857703ed500e2558142a8031a9c49353ff98e204829fec02500a14fee86f819ca7f302e408153f3801e4fca9fbc26f05e14fd60c58140a7e700741ca53f1803e00741418234a7df1cec36b53ed807a079c0f093eb8bda15727e4cf031f914fa629a85a70abd4f9e0e081f4a7cb108c1a983b686b70d6c26584c70ac24f8e1a69314a75b177c9d653e18d3a189a9efc3eb1a65269e27b85229323269c50082dd1321269e16d82d9134d4f76062917aa7b703ec09053d98cd21a129ebd3310042033c14e53d5861a0a829e9c0e108e50d6e32484c709960d6c98a53d1884a0fca9e7c64d0c82122a9e6d2a50c06174a9e5c3f109894f260259356a0af415c25853c7a5fe02d401053c5895a3b229e1c17f02814f060b08142a77f1a5c26347c180be016c11b87c0a77b15ec63953bb804e02a40a6812b26e601429dcc47d26a14ede054812aa76b426c10681c90ba54ece289819aa76302d493246db804e1b6a9d7c46106d534a66949208a75b14dc2ea523b89a248ea9d5c2ad1f354ea618e90eaa74f173c1fa41998332437e86f8050a74b0e0c85453a383321c0c86e90cd00a2000407553a189a213129cfc1ff0b8935261878d489a9b178c6a6539d870643e29cdc58503ed4e660f381e5062609c4171829c9fb317747ec4a85862a2a129b8c4d90a5548d626a92349ac3137c6b04a9b89ba2a6a94dc5ef253541562f59054a48306449205223861e488a8d1c5e1234521fe267887ea5ab135496a535b8bda4dc2926c30d26b5106e13f924c8833106c34d8418a72f0efc9cac02b00a14e4e01e9066a7234ab406b538f818a43b29c6c3130d414e2e0248392a713183430f5387812618220d0c5230a56068480c538580b6018420f538380ba01842655381a69a122a9bfd32d26714dde9bb8a1305b226da4c9c993135a0b64503499385ba0b6c4c9537d8c7e190405f4aed8622017402f808f18822bb24f4ca49158e0b5c4f4537b812e020a9bcc53906f6157219cc3391f1a0d047804a93a4f62a4a9bbc2db05ba26629bac64b0c7a0b329b9d0c10d893da62238466946b179429b90e11ed1127e24f8a34a6e314ec0eb855ea6df4a0c9b68588a5774aec10a536d8c0208529b5c17f20fd4da653c8ac6a6cf008409992fea63f19c498f5365842a08fa9aad24903064c6a43fc4f5220521f67998e35043a3dda439c87f10fa21ca956c68d062226227ecc6010ba93e5633692ac9ed34d2c9aa4f6780ba017c81a4f119fb23f0270ecf671e1e087c70e4e259f2a3ea43528fac9c3f38947b48e1f043e3c429abc06126ad4d8e18a80d9034a05f27b7c1910609389e34593609c2b38547b78e27043a3c9270ace150432087c7104e159c2a086c78b4957864a0c844ab5361a65a46b29afc08904bd3f667ec86a51fb94b8e18e8998a56f4adc50d52d5826a4b528d6c4532359261e350898702f13e1629b85e525c618048b085d49c673cc4719821f1f09427629b909ca6673dfc715821f1e5942762af93331cbf012c2ae48938bca169472f487da13a224c10d887c979b00c45e6535d8376084a4edc64b037a276a9adc27305394d660c4907e9a7b006c69e5357869a00829aac5e50a6e4cd4008801f25454d4e2f2861ea6a3029c075534981364cba512cca7029128561ac83f291a714dc469449f944a127c50a52958ca64d24329933925293cf60458f3ca0db07dc83652b1a562132a9a7c15f02c2048a9a6c429076129e653c831d14914d2e29b85e50bb206ec99a534984e246b29a3c3e9082d4d161f8902aa6870b6c46a4a19a3a6189250bcff7259904c609884c6942b285450b849b14314c3e337932d0c9d) (ReplayFast.packedGroup 6 0x107411f85cf069a109c65f8397002251ec10a536f8b9e18d431886390d32195c215834b128a02548e9801126de51ee7b79004a8f334fc1e38d3aa8ef1a5c32986550722012c20e834d072d51d666a9397195d51ce1848189060551c60d18528a8df062c25b814493b7276c0f1546d8fd2207aa35c321064a27daa34c6b90d5623d2a33c0bb02812a7e27f88e893db0c944f64a679452298c18e8a989457299c515831d153d259e453896711d5519635688eaa0b3049c82c5463a8c62a1c35c8aeea8c71ab43558a7ea8c3177430f86012266120c3405407813e42128c0c40b096a501a3f3d1810fcd517e2258a8aa8bb018402f8be8a70b02443064e058bd64e125b5cb6b1c094e1626e83892709516e1c19292987b016c02f8c3ca8b3003400b81e6a3a3016c00a800d00ba039408981788fcf024400c858b0f221f9a766c5ef1ffd3ad6030805f23a11f6e02d805f0fb5393e7668e4e9cbb380c75a81511cb9515e2f58e60a8ab09e47b3545380be017413c83089adf023c19a4d6d9ada514c6b582191add514e10d821d1b2951466ea854b1bc1513628584cf0995512e914861ea31b0244030805f231951160a7819aa167199c3404d9d80be017418783069b27017c02e830d216535b66b68d93043e3672a1fc0910c122994306454f8bd6153a994c69f0d3a0dfc2d984210aca43649335307a1e61072978c01f003a0a0a96dc5eb0ab94a662f48b9ea51f007422c8d3327ea131293ac30f044e49d481a5289861e49cc1029304a4e7008409f92fea4a314dc00e8209050235345f88309084e04fc1f9515380be01845f8438f8bda0e3c94c505584120c3c9118b3b847e2b5604d8080956b14ec0eb9054953b2904926804728692a0e34d861e8067125401941a5956a2a0c16e81a501822b544724a83834a03043288a83153a2b5616a86510cae229407d811c95072ad414389c9196a2cec0d28ab51506030434b8699018a411c56a817ca08f194440d4ad58ca6195c56a4b3b834a272459d4ab5834a205c55a4b3b9a120d046484ab58ca2195c94249c3844e2ffa4d5c9c926a2310a0d2c9ab034a030440c86510cae06ac94241a593860694541c6510caa246a4e1c0c50ca2204c0d392ec935706943288b3a8f730f141e594451a7106960d286b30cae49420d2c9ab05aa030432886950cae0b7435781a511e2189c4e588a501f6454a0d2c6af05ba26ac3298695034a162c3138ab50b3a2a0a0d2c2dd0caa238c16e93071386030416e80c50f720b5431c9047034a49ca3dcc6970d324bc43dc41a5834a2032939c1831356272434a80950856188c6ad91938ca619442de515387a6047a64bc1b927352d8e1b488aa96774b6c0d38b3a93871a9c54f49ab8ca2270c4d589cb924a0b7447249ab8ca2195c4e593291355270e05080c11033194432b863905aa229482391531386206416a86510cae22940d680fb013a047a4e1c6970d32194432b863725e20694452901f0852248a0d0c6510caa195c0d089c296772d8c59d49c99392204a0f8c1b103e127264e486510caa49da4e4c9c90066069c32892ee9393195c32892c8834349cc4e44033818200cc09186510cae06841754b21a32624ba0d0c0c10066046c07d81a10ca22c8424d8b638d722a72590c0c10066046c07d81a10d2e14ac328889b16752b5611781e283430304019811b0ca2048c40b81a10caa4a220d0c6510caa195ca1f8b20806700cc40b8b628067030434b869908c22b540d08c9700661a5c32886570a564a3c32886572895325e64b83d5190d512e1ea89b91a714a3e6a889b98a364b4a019c1a10d2e00cc230944b251e347c69f810f189214ac6a89351219a1c0c5dc814b07a226e2947c03307a6030434b869915ab46e40be852b1373194432a8657137203149478877093a2b52a25c6530caa325c643803f0f5d00ce0d086970caa1a54a258033192e0f4c8dc8bcf289a33c46438c8d08420eec2028ac8a89b2f3c0e686990caa1a5463e8241043e2242019c8172896512428d8033021e3462019d4490a36068401983d31aa100cea24851b187e46e4a24851b0066029c9a886e3214203240a98beaa8970684a26944b1952043c61380a726a21b8c37590a10ed251448dc8bd3005a054c06454518772128428d8cb2a8970684a2783b92896347c0878c4926a21bac3b486b0a897195c329944aa89f195c329803d03ce06ec0f186990d2a46e44fa823ca89b194c32b8c9718ea512e0f1803d03ce06ec34c869507a6430c8dc823ca893195448a54478c6218dc28081010915427e84f854ca88b012c4a2544387860f2469c4ad595aa031442b46b189421ac42525441881a0e62a1dc651155d50e61fe8a6aa5b7194432b92da9fcf068c7f35153a87218e434c8637203e13ec8a98332a8731a5c0d181910a494b6e4e586510caa2c8c062887096c7194432a8b62a1030434245504f807e0d424a2c6530caa0d42491d2c1012a062c75d48198c6218dc0c281810915205e34b852a9027194496646218c4245723e4c6310c6e03e4245818502351c4e215861e8b331a5c34a858e880f509c30f41a18b161a5c32986510d2a195c2039439115e24943e48921018a126c2cc8813123e248c82781a08b1f189c840852a880f50ec389849d0936101ca1d86530cae22a440b80c511660e942c788b4902f)) (q (ReplayFast.packedGroup 6 0x300486e9340a3ef0ffc88585c10e9e1cfc1ef4a6b845e32ca3d0c5e90f4229ac1dc87b90c3a47dc1179439a8f632ba8fbd0fb19660f2465a50fb8772088ca3b8ceb049e3502535c7a10ca6195410b8a6b196634e487d822300962fac3ef8bd9a3ee4422535c7a101da195432b821714d650e45ec8c8717ca44340a581531d7e30425ecc6530cae012c0f381b90caa088c3ef839907fa085c8848bd904962f523d3c7a70ea150e632a865718ea32bc5e9910d0296054c6008ca980920392535c7a10ca619541178caf008a29ac1a6944094d71e841178caf008a089c6508c7501da1a5c32a86570c6e183c6588ca900a200040138c0101ca05840a58c5109960934655852b14d61bd4095824f095a32f49218cb699531b34535c755247e32d23d0c2170c1e00ac53587a1045e32cc1df805121ba1b343a88ca9221632c2654c22f196603b43078755223e32dc6548bbd07fa10ea654c4ab0982314432a865700a24eec3648c010e0a0104072814b177232d23d0c21714d600ac1ae80ed0d2e1a6432a86570bd2183c21087a117d62f4c1df82230fbe01443668755223e2fbc654842d22162f9c1f984ab09822f2c0bc93bb1d7e2f0a885c3ff087532a631a85d5262a10ec1ff8be68f4303b410b87a10f720efc30e8cb31aa6088c1278cee8f4300ac65487a1196532a601586550cae014488686c50296054c86d8ebf19be3052535c02b18ea323487d83bf179e1e868858cde886f194c34c865704ba17a46618cbf01e3016ca2c823e81db194c32886570c1e493c0788437015a02bc65482eb02260a940768cb5184e314463a91070dd640b43aa86c91966194c32a83c90a3651d4a1c844081db1954329947914d6003c00e83970d2e10dc32b86511952044c29583b907fa0bac15280ad01e2029430787a119aa248436186cd21961d540768c23187e146c220547981e2195c3288ca905d60a9421b80af015a1e84a3c8c651876441c81686c928863352a3cc6570ca232a417582a5086e044c05680f1014a1a5c3d083c319aa1b0c36690cb0eaa14ac49080ed1846183c91f8c3e8f43195c3288ca905d60a9421b80af015a03c4636947918861e8466a4ca9886e02b432b801b0c6218e432885e919522294167948903ed4cfe32b933f290132a621b80ad01e2097432b8653249e32a4014948b291e52460268120a91f183c066948d835a346c28789ab1a31522e0498437015a03c402680150036522c8b58120a91718c431c82cd1a1e07d41288cc6a9134e6c66254818ca2240a21bc43701e2195c329924f014a32d401487c9054a03cc62180e9205a1b24028947981e2007400786530caa0ee41cb8d3b20f70efc6a747c98ca2195c17588a51a3510de078804d002a18c431b84370f9203d483d8cc2886f03c412e80150d2e085c21b852b0a4610a48b349ab87922de421f44378ca2195457083b9086e195c31c86510c6e26ac05f80f3021a2294a24c917181526ae938814b02be44345e189179242272221bc921122d03c60078437218603c2490c6511242512424889349243194432a848d092a246a48bc9c9182a2ff428d891e81e30974007843700b2195c329924f002a194432a85e90c3e26ac302809501e25204a43947907a20e9417588a51952344c68d854b122e24f42488920a90f161430f54838ca2195c6a78d1b24de4b4aa40d4810b0a51e631886390c6e50dc1678189022a02fa5dfc47d139126ae2f4825d086e006c0fb861f003a005431886390ca2195c31b842b076e025407c848b0322520c9038115114a248e66382511a1d10de5d9800f0ca619545df87af0caa194c5df8a6b07fa26ac491948501e62e2c15280a5002a17a4307861f284e2eec07486eb0eaa10dc2888bb6977f248ca4280f317160a9432b8653249e2e540528217175600dca3c8bbf0a9603a437190db0e12337c5c28227173a06cc0e95479a90a03cc5c58015003618c431c94790b5a07dc16982cf22d6044c5db8b890852272423e8bbaa8f3521432986510b7603cc00a86970c6218e432886550af60b4c8b583ad08522edc2918ae09357003c00e86530caa0ee41cb8bab07762eda491c6530ca2248c1dc94790b7618745e0857b04a62e62491cb91290a0a9412e80a50c1e248c0568b8b01d21bac3aa89aaa90b194432b82eb290926ae06689ab0882146c5db5485914a2e924d5c01d001e194c32a83fd073202045d584051709248e5c8865304ba003c00e80150caa17a430789ab29061874a42874f08760ff41cc8bab07fe10145d78b85084a248c040548597822e2410b90db00ce2e14113824f173926ae5c48b910d2e149c5dd911f0a2a1d443a990cd0e0a194432b92d3033605344d58c5f016a04724d5c6570ca20bac15280f303d6512406289ab188612444ea5483802a18e431b9019031e062c05f547fa1fa10ea644c40102a63222454c8a911f151f632986990caa08fc3ef8744a6df45dc844823e8f73520c3f3947f28fa51e41dc86970ca61a6432a825d0bd2187c5d98d390f720e44a3d823f26de1072a41d4791aa15206328865705d6229468f47df803e004c3ef547fa8f20ee412e8059007e34e4a3ed4791aa20f046a75479a8f20ef41dd8d5aa8f30ee4a3c91b928f634fc1e58baaa8f701144a254798bd2187c1dc86970ca618e434c86550cae0974a3c839128ee) (ReplayFast.packedGroup 6 0x60c0dac24d1a5506961138cf30c72057c184824d215a34aa094c6570caa03b400381290342089c02d80770ca2097410b81b5114a0694521818101f606dc0a5815f034e032c6798c1718da06cc84c8c0f0dbe1c2a0dbc69720f206b20d2c6570caa06920dac0070252089c67381b502be067c620824d1a1d06d609480770052097430781b5030252320dac6570caa03b40038129034b0684026811e834305a4a204129902e04a46408077000e089c67381b3005203b412e85e9042e013c36286c90d9a1c24382875503a606940d0814b1072066a0d2c60f07fa06946898d1908760ee4a3d41a58c1e34641df843a83431a5c31a86550cae18dc3078d310102344c009854b1a3e187468c85d5077e0c9c8858d148253001c02680ed0caa195c0949441024504a60a586570ca201dc4528007044e00a40268639269e048418480f701f6032c6488c7b066634aa065c6511242272c0d0400780ee00a40e680ed0d2e1a64328865704ba17a411f81290f42014436190cb05be001c0658bdf17da06d40d28bcf0a5626e20d2c1a7034906d632886571012203416e881a834b195c32888a5054a4b4c4908511034a2fbc5e18185020a06b45e3815d0369032e0658bc30d2e2fb44e489210a56069c0db400785be1e8409480770052014436687550d86432c2f48699039a08fc076825d0c1e052c00381b7179e48fc5f641b78cae194417582a5021a10245e381b5a20e2f2a065c6570ca20bac15286970212044c5f68bc70a562f62003c14b05be1e8409480770052014436687550d8a1c2485085e90d32073411f80ed0d2e18e432886550cae18dc10b860f17be229499f81b506ba442c2108be7000e2f0c072801100260c9c2e7861f0b5a41b49f240078ca6195c84c8287000e22cc5b180ca836b052c32886550cae2f946548bc321320a1c0d28007036e06d406588b9088a1964248919485bf1e8409480770052014436487250d8a436c2f48699039a08fc02680ed0ca2195c10b9109221a337c1fe84010296166449188a5267e0a945f08a6b050e0b7c35988b897c3195c2f48699039a08fc07686970caa18dc0728013009234dc19385cf0c3e35042d6936f04a633322ccc25d0252085c886814b0f4201dc01480510d8a436c66f91090d86432c2f48699039a08fc07686970ca2195432b82eb054a166453580e50212044c024852b1a7630ec5ecc92101dd29ae0948217221a052c3d0910908020ff403b802900a21b1486d8cdf0bd21a640e6823f01da1a5c32986550cae18dc6088c1307220d3419385cf079e187a2ccc14b07fa1a5c32a86570c6e054c0a8859919123134643916d069a320c19385cf04aa32622ccc05f0ca619542048c6518da0e444e48921079e1662204c05f0811248e0a586970ca6195432b86371a2634541a68327073208240248c0b02a2048c9e18c5e8f4304a42f4869900ee073411f80ed0caa195c12e82170f42248c5ec80e5002601245f59109221a29ac8b68c8d029e31a2535c3fd0d2e195432b86371a4e327419385cf04aa354a491c113020a248c5358bd9829644345f54a6b8caa195c072804914d5248e31886390ca2195c16688a527ce248a535c697030632fc0d68beb0a4644242128c9c8f43305409485e90d3201dc0e6823f01da097410b87a08fbf45ac16647a180be2fac886814b02a605446468c69081305fc0a192710d2e269c04a41298ca619441dc87b90c3a16ec0948d5304a615ec66941298ca2194c1dc87b90b76187403b81290e220f241df83b90ca6195410b86c521b6313c1fe83911a7504a65f9857b04a62f5203bc5e900ee04a420487a10f720efc30e90fa8f43102403b812904461f7c2f4860f14d62f643d08be522924e5a3d0c5e9025229ac329865500961e843d7861e8f4301dc09486530cae012c0f381b917aa17a434b865504461f7c1cc841d28b21e84213916b04a22f825ecc6530caa0ff45ec8ca180960e625ecc3fd009a2f941ff8be71942109c5ec83f51cce474a650c6350baa49825ecc61d07ad29ae20480770252088c3ef8657009a03b434b86350caa18dc2f4821714d610848848401080a34dc886814b1d7e0c9c60885d50c3a0f5c4544a6b8ca619540258bd8881301dc09482230fbe194c32a85e9042e1024a3e804b07720e641fe910917d51026204812904461ee430e8cef049e354a204c07717d6085c884807717d60ff403b812904461f7c0768217081229ac64ecd43080634e2535c6970caa195c31b832702964432204c2231cce4224669824b19dd0c9e1fa931507f2024c2048141098d04a6659807717a604a410b9109080a32bc03b8bd3004a17a434c823f00be1e843078327079e187c65a9427196e14444d54327825201dc5e986530caa085c307839107fa51fc62741298ca619441dc87b90b76187465e857b04a6327203bc22f14d601dc1dc83bf287101de535822f044e1e84329865504ba17a43078ca1029601dc0af816900fa314460081290c3a1ebc6588cae8253009c054805b0c3e10ac0288a4322d61b0c6138cab21961a8c094832701d13286535822f044e32842f4860f2682004403d8045195e32c49cd824b193932c665086350baa32f49308cb1069247da9a0c25d010229ac11780ed0c1e4d02a20c04101c922a632a865711514d0632a865707fa01f421d80e50ea2))) (q (q (ReplayFast.packedGroup 6 0x140423f8bbd28221a6434b83270c3a4ef41e98239084201fc0a582cf0812124421b8ca5048e32aa248cba1067a2e9a21bccd50d861b24865870501de2ee461f4409881231e2167c2cf092210dc63c8c7d043231d2248cba1173a08645ca443783324e8c0158c3a864f499c00390b085bf2a5c42780c513690b3e4b18965093625aa143d32d214d07c607c811e83d704040dbc671091504c626a81308343454474040ed81da3a142018de481db10141ff8de28067161421580330bba1832065cb79221500ce2c2842b273607142ec860c800f001c01981b71722032c089810d17122edc5c589c908fa07c45dd40cb800e06dca428033172218c431c8ba501960b3c0c0843708522ecc5db86970ca2195c2918bbb0a224b4a065c033000e06dc5c8948501da09742f48327176e2e94a4286970c6a18e434c86550cae4dbc8bb908900b606845ce8b95023e2e2440c80cb050e060452182c50a46069c4d38ba7060610b42128143178217545d78b8d0b820bbc4cf41b783d61f2432b865103d6229417580331902042c61981b71816272423e8d1d03e306140f841eb836e00cc318863903d6045c0878bfd1922308c16f89c908fa0b4c649819103e107ae0f582a5006612440858817093e3242248c25d03d6016400891b90c6218e434c85e9059e4e6c662936e83d706dc31886390bd20f4c30f842b086e023c07b87df023906de01986970c6218e432886570c6e097408a803b0222041c02c852b1902324445282cd0196122c1d08191086d00ce00380ed0ca2195432b825d0c1e00cc15282eb114a52140db803b00b203941dc814b0f92346428d8bb918c61c1a0dbc6570ca200cc15288a505d6302c0ca86970a56245c3e44033832a1a5c29581eb036e00cc08384910ca2195ca2488a501f6032a24fc6510caa4c2c24f4491832a1a5c29587c9290603dc0f8c429086d00ce0ca86970a5607ac0db803301da18c431c86510caa195c12e85e9023a00ec0728129187a07c411381610612124416688a50f9234646738c5f1a1e146c17789f68923065408e803b00b218dc24881fb14be30e480f8076892322f4a4341f182521a5c31886390d3209742f4936f047e05e43d981c127ce187c16682ff26d906de0ca81b7024107ae01980070d32194432b85e905d60adc0f58ba703e24dbc193c1f3291107c6113824d173907ae08a80330cae194417582bb03e22fdc15b8c0d182e065431886370bd230540f58479091603bc21490cd086e1c0c0c58bb917f2053c5e18227049a301a0f8c1150cae194401982eb056e0aec0ca821705be07c46958227049a33ca16fc5e9139211e40f5c6970ca219542958ae114be01de21580768253194c32b81b903cd01de9cd8585003e0eda019c195000e18c431c86510cae17a410b80771732335c01982eb022a043c1698c0318522724696847d17aa336c8dc924114bd00ce0038b9919ae18c431c86510cae331c45282cf020e205c601803325a501de03b8129036f001c0ca86510cae2edc40b8bb30a364b4c5d28109122e2e22094c077032a194432b8107021e205c0948c1718164b4c28d8c148253065403b8817021e194432b812925a6194432b86ab16dd00ce3288655139200cc0d2c48d123504a648b8d1a80ef01dc0ca80070d2e18c431c86990ca2195432b825d0bd2085c09482eb05a606dc5c58b851a5a2e248e88bb70a562ecc28d81a50c3a094c5e041a5976e18dc30f8c39203e06945dd41b78c7218c432b865100ee04a417582d3022a085c0f881950d2e1a640be86510caa14ac0f5851b036e2f1c5fb8153139221a42488876836f146c0ca86970a56245c0db861d04a6307a0dbc1950d2e14ac31b825d0bd2085c30f8c1b08561f9c21b8c390312407c0db41f197da310c6968c1683d72fac60a8d2d187d06de0ca81b7014e34b46268b9b17dd06de60c81a588fa247a094c195000e1a5c31886390ca2195c12e85e9042e0b3c452948517be30cc6968c0b0076016468d852b07a234642108d130a36101450e4077832a1a5c31886390ca2195c03b8129059e22942958d1b1192146c68c41298c7218d41178227039618c432886570bd20bac169861f0bd2001c11380ed085610dc0c4812904962e72094c05b0d2e00e48dc811507a2008475d8353082e343203bc2270c3a07aa003c6510cae001c113812905d6069415b80770c3a06dc0f5c24b04a633e20dbccc1049e338203bc1290cae194417581a505720adc1528007044e01dc01480ed042e1ee466a86c30d8a432c35f8709036e07c412985670362092c0e98c2d19ee03bc2a58cf908f233ac2158b8e836f195432b8c2903d6441c6018c5502c251020d2c1a50cae194409482eb054a001c113804d01da195416f81b7023651040a58161064e31646168cf318f248b428d8cee864f06941938409849a320a193c007009a195c3288129034a089c17582df036e046c32a80ed288205840a582a5049a30dc6308d2b245a146c69341b7821206dc60342df834a195c328812905d6001c113804d0d2e030408d82bb05be14ac48b42df99e6092c66b41a5800e016c34b825d034a068c83c8094834b04a432b8651021a044c1758007044e069460b8c0717ee248416f814b02be2fe485d82ef181a0adc1258c0285bf49a40c181b7849a30320d2c007044e245c67981a524d2) (ReplayFast.packedGroup 6 0x29566f587e712bf013c124895e94774d3451d8deb0aea27e251dc429009e1f9c122895f92d6376a027c95f1aca013c1dc8de50116379c84283bb1bc1257e0278de50d5f0f246f3404f9bca257c6e9804f1bbe06340c481911b9e45046f485151bce11f407586eb0eaa1da488f86af094d013e02782511bad257e0278dd70306257a516c1bb0446083a50ec5cf0c1928268528052939745cc10a41938a7a173c2c440f78d36189a027c04f031a377c07b93e7049a376207bc0f7009f064c0278dce91af09546f6476591b21ae446b42bd805237520c9c9cb03da374c0498bc51786047415b82b3057a377c0c98cad273625b46f68deb0eca376c309833d0c4a23c24e5c093032607d23d1c24f1bb1013e4e58ded009e0a942c281fa809f35945048dd500521e8c0278dd10d86062c8658de901de11f46f34a099396325c6f649cb9aca093c12a82491bb2377c6ed81c1031a06246e78dd11396375401487a3054a07d24e5d08b065a4582497c42b076d23060c681028ecb027c0fb82672452522233ec34907bd15c61a98061178a2f0c2f986111bd615ec2b8917703f64f949b091468b471f9c04a41ed83da19f42d18dec8cfb07b421581932735168e2d182551bbd07b66eb89f91bae07b4156c2451bb507b66eb81ed1bd61f9c2158a0922d624bc6ec41ed813a0f4c0f68dd71caa25b20f6c9cb1bbe07b41e9809d19da379c6f0810b022e373c16482ad11820eec6f245a3813a19f402c85a307a637aa33ec01103ee168c2bd8dea8b47045c6ee809d03061f9c04a8de5085637b430884291bd2162c50e86251bce19f41e38511087e1d443b285a319ba15242b3908928a20d2c1e8803f072e0ecc77d8aea943b02740c187e7012a10ac2c592291417187c5234a09885602748d2895e939702741e98183139627e61298dec93ef027467649cba46210ac00c8094937f373c1628dde9373092c6eb81f7013e359400f808d07620edc1dc847919aa1b0c865824d01de377c1528bb08aff2f145e1801b017615fc32793390cda07f22bfc01b0afe07da4d3d0cb1fea0a9416280ef1b9d267e0c885cf289a14324b6c3d30af644dc1d8496b813e02524b2c04d02460aec4b1c2b91bae257e1288dde92bb08d489e470b978a2f0c388804f1baa008c0dc802b004208d46f04561811a182a0e9c243048a09246ec8dd7280a37b20c9c017037237544ad81c1002201641e98deb038a0f442b09451012a378401b8dd9035e257410b81d30e161c140c98183125f09346ef41939bca379c0e181c1003e374c28d892f033a14a427e818b03220edc49f83091bbe07cc0c9495d837207040088dd512b601641e98deb038a0f442b0945104be37646ea8ddb046e086444c495b838a07046ec81cd011a027404f8ddb046e08644ad83d307a237ac2b094511131256e0e08dd90432379c6f28dd30a36007c5e28bc3075e0404294889692b3023402c49578ed2129a49cc619087d1e6e3cd805886b310941ac492387a24212490c4c1206d22f623c80ea907310fc2888de6901318543f7cc6700a515ce2b987ee86af0f3c91840338b0a10ac01983b727ca0d5a019c809006606440c18fdf103314a496648098b0a10ac87983b106af0d5c5f4860c8fbf146c2888eee8f7301fc21046df8896122a32cc9391ca1127e51d8ab9063a29d221bc19314160ca452b4193864a0c844fc416782ce25644ae832912d9059e4ab895b063a257a080c47f090641c2019c03303260404008939a8203161401993e502ce04040fd440994b64da2193ca5b064e0c84a358325137d0c9e98c849b059f28241948a54836b2a64559849b158d04061a9808f2662040417190a6832716149f290f31862112c5de850103d607ea0b3c0330b0a4f940fd81010ce210ac0b383fd177a5094280848a82cf0b3c047803306a616149f281fb02024e6c0088287054a06e400d842b0c1a17740458a2d036a0c9c204816719e650420b3c217011618dc23f9425086e138485881930d42059c70a4409842e039403f8cf31cea3a7471084371a523bd2193c1b5042e0b3c047803306a616149f281fb02024e6c00882870372070c00d842b0c1a1774879808b145a0c9c0f5863708a6509421b81930cb210241e790b124cd10de10b90531c2a05ac03f4327842e16149cd81b9011628b423f9411196a086412f8d08836b0b3c047803306a616149f281fb02024e6c0088287145a0c9c23f9411036a33ca193c2cf011e00cc1a9858527ca07ec080939b00220a1c15281b9085618342e5847921e60ee430783270326045c36f84370c3a0f5c8e687b9221238ec1268e20886f1ee424f8f171d3a10dc077449f893e03bc75482471d3d1ee66d6824d1b411e8631b848a8dbf114c9df8e26864f00cc2c293e503f6040433883270d7f114c245432782fe00cc2c293e503f64e6c00881c3003610ac30685dd21e628b45de8659064e138480f93230c6e058e0b186a0864f05fc193465980360f4c0f592670c6e42c47ff8658859f00cc2c293e503f610ac8798fdf059e07ac94394248cb3051c2ccc30f28e5127e375902d0eaa1b241268cd508763cd221bd02d0d923352204c637064e1384350842102de4c8a193c0e526450b3e047803306a616149f281fb02024e6c0088287054a06e4215860d0bba11e48798fdf0772022c516818509fa)) (q (ReplayFast.packedGroup 6 0x64c7334a5f8bc60824187823e94af179c7fc4a558b6217746a5804b189528ee7728f390a263cda504c5dd177a504a4fcc68921e926fe1899331054126e61b4854c934f1a7c7f3499f856607cc424941926722572177cf9f1eee0bbc76a496580c210948b2421d92ca086c10e8f1f080a3c8a4b2c965043e3dac2028f6c92cb3c4c2028f1483a7074c7148e170432388a4b1c4e7167d257e5a08b37169d256e33782cc8a0b062c28249438ca647ba480cdc91b9a1a946d648d7818a478423448398d16134c404c65727191ebe1c184730c9242a23d1c5ed0ac51dbe36e80c886b7492c1ad470d8bbe082c8cf8c4a8e17199c96646f58322142a378c5e304121762357c3eb18b91746822820e8ae30c44346865519710b1e2f78ef8840702bc9e041ed880212b409586f50de6080c36a83dd000a01a20e9c1d31ee2087479441d3843e086c78c40e995e22bdc5798afe809f013c0e9811b03da02846ed82471bbe090c6ec82491bda09146eb81ed011a02240e98d6501d22f145e185851fea0b04163876f08f21c2c4d386c286db09cc9ea42b7837225720f7c51509e5013e02780fb056e013c0f681ef1bae15c4336836c83df07b415b80a11ba6013c2428de51bce146c0e98d65079226f40f78931074a23f20f7c1ed056e02846e98de5009e379c28d8485137a07bc464436d809e2f145e18481238d0d5e2ad87ae856f376c3d1804f178a2f0c07d84810912471a027cde501d2013c08181ed03a635941ab8ddb0142048c15b896286af17446f681d31aca379c1e4804f03da023412b80a30356014c366875506da24e41ab8deb1bc215d49f28a568ba3379c35785d11bb51abe0e98d6501d2013c08181ed014225922e8c1d31aca0f2402781ed011a095c05181ab10120db6288850b1bd107b60f6836d0f45172e25b814286db37940f68257009e0db46f587e7012a17440e98d651bd60f2c0f6861904ae16141d183a98c4a24021b6c6af0af6013c21591b283db074c6b28ddb03da37ac6f2836d1bae15ec2e540cb80560efc065436d809e092c1298dd91bda10ac65f42ad8e1a1b2a0f6c2ad03da37b43f3804f012a03a421483a91bd20db40118a6b20450db60e98d650de23792156c1d31aca0ab46eb85cb1bc90ab64fc81ed8fce013c37741d383a620e446b8dd503da0db46eb41ed83da37b451d82ac91af20e40f68ded1476376c84487a2907307b46f68a3b1bb616143d1c2451bad074e0f68ded0856074c6f587e7009e02521b6c95b03ed07b60e98deb03da159c2b48dd722ee1e8a0f6c5f306da074c6f58de50c2209246ed81ed1ba610a46f48de50a2a074c41c894312622a0c29348398846378c6f2808d03a637ac1d189f5210a514420c9151262624321b6ca5503a7074c6788de103da374c6f283d31bce146c1dd836d0a5223f22e8cddb03ee07041218dd88b97172c6f490891baa00a42e8842b1bda1abc6f586f18796184402886cd0eaa20e2357ca5f17a117462b8804f2365172e2148bc5178615fc08083b68aff007c0fb457183f642246ea91771bb209344dc89be856f0a9415d82b71b9e235c6ef4357869624e421f8deb0c2a0d5c6f643fb8a6e158a1f1c34b06ad040608081f685a3282407542c587f60fd426984c6857b08548ed820e83d316042c3864e81d30b441f18bc5178607a46f182bd1bda09540748dde857b007400d914b0b0a172c13e82bc81d30f8c00d81f51bca07a46f1842305a2093c6ec85d107c6029400e800f178a2f0c152827d058a0b1c99c864f1b9e0ebc22d80e907722ef4375857107fa4aaa0f4c2d107c6006c1ec86f104fa1abc6ef82c503d215fc6f6824f1bb208342f18d1703ed15fe00e8585125e115c2bf80be8d5f09f416883e3003a2f145e18255049a37b46ec85850b9a0af699c892e83d30bb437882a507c602941628dcf03d2359407486e321820af421584291bda37a412791c31bb20bfc6e842bd87c6007400a804f012a257c02b8ded0b0a0ec20f4cde50de20f8c1628dcf054a029415b80e9205a1b2492683d9003607a49cd8dec83d30b44007801b0be6093c8158dd904121abc0f482bc8de30f8c00d81f485a30f8c00d81f507c6267c6f6824f1bb24a0c12a8ddf05fe374400e8015001e4bcc17680a5009e0a941628dcf017e116c83e90371bd2378c8e182d10de1267e1f1801b273518268ed922f06150f8e00a801b009e375c1298245049637b46ed8dd914ea0f8c1078cc30c110f8e6eb824b1bb209446ef8ab905fe007400a800f25e629d41298ded0036013c5e28bc30b9a0f8c6f4899f08ae4abc24380be933f267c22d850c87c7375c1258dd904a637b42e78de30b7e09446ef8ab905fe374417682451bb6013c00a8a7512d635948b58dd31bca029400e8515095a470c37886f521ba080c39783e309de001423c925b159f0ee40284ab99bae013c12883331bbd29d66eb8253085637b252fca5f1bd929ae1298dd714bf07043d148d791ae1abc36190cb01de11e412a80771bd91abe357805091af00a46ea90890b0a235a52bc0ed087128ee215804f12d600343f390c31bd50db651d836d1bd6004c86181d383a6376a1b6ca3b06a60d2c6f08347083203b46f283bd0b1607b46e98de70a362b2c21c87510e6e0db46ea89f51bb6186456780f70a5528ee214934d1476375c2c2857b1bda) (q (ReplayFast.packedGroup 6 0xc4c34c8693042e0cc437b88270a0e45e4089810d022e3bec3f08831131a39646c18e7d1c9a3a1ca07902d04aa1b2474793970aea31cc741498d8d5a268a417c98d105e03144f849a3934621040628a62906311e441886ad11ae0c7476c8fc51d5236b4a078027205a1b24028939707723f0423f8c730696169c814839700222a5246bc999106a031451448319cb239f424f8321063a049c51847e1828a1f8441688d71062263c5038a03018a27b246bc3291db23f146d68ea90d52503c81686c9272e3f046398a65109a235c4f3435780960d5a3f0c7e10129209e4d383310d3e14ac29184e5028a209c9488833a0121a9c52e4827904e20cc18e86b31db2268635689de9067209c0ca88331462266441a81271db23b4c0ab8113018a3bec53348338d4e0c844198a2f024e3b62413c82714261a9c5084827904e044c77d882d06521a9c16f8e7c905b2a9c4db8a99181e27b2413ced31f36127c1948127154d1bde234831706260c3c10b82d522f21e1437b89a1024e209c418882905b2213a413c8270d660b5c4164827904e0b7441949a195fe26844c682dd13f9268635982d713412bfe4f5899b05b2402237cc49f19451bde18789a7066211a418b81451db20c4c16a91790df1127e24f86f710a12a2681f8ca88df327a43538a5a8def0ca4418462d8896444a0abc1570df21bdc38c876b0c5a0a2a53fc56f18e527b68f0905c88d31a7c86984692599217e97189a2908f0b7c87689b48ecb0c749fb449f86420c7441a4469862e0c3c234866908a621fc27a89ec88d31a7c1878313062e217c24f866916522b145b089fb0eca03147ef946314fe45e416a90ed0e361c743c3875d108e11a423384990c521a0467486d10b1626e45544847a8c60d8c42386ab151d29fe35686b9162228840628ac50cd243b438d868119d229943c3858b15522fbc5ae484795120d8c53f484390861264423449f88a64a4c8378507093e2bfc5f58423074a31ca42fc507061e0c5c42f4a95801e0a0a42fc69f10be16ac8698ac49503114c540485f8d3e217c8dd8c870761217e34f90d31fbe2b1213ec64b04fa4c72429c85f10c2126442948d794b2235c54a4afd8d321a4c0f482d2951b114c93881ad0a02131a540ccb10989288616a917893db33fc245499185aa45e44c849c1950227b457e49919322270454682d7144132de128824d1e8532c6229910319fe1e6224fd45b08a64a4c8378507162e0dec57f81090b4e4d343cc4437886e127a64ec32121d5326632086390c8e19344e54c97816e23025e1cbc30995323e35a8b1c991b034406f802096d300ac5b44c898caa517a643c3e9251d320e2ee93cc8cfb0ffc33e4c338c6a30ca41cc5ef10712de62f28b7896ff08a45bf479b813e1e6a439d0bd10e532062f38c8e98fb05349db4aed80322bb263dc5e720c12bae2688ff282d305a45754af382ba2bca625c5df189531e62ee941298db112c7ec4c6986224d9a633c5dd266931962f4936498c71794951441b8382106a576c00d15d93186269934695d31a2c8d64add84f6448a275cadd15d213ac5724c5f83c6079c0dd941a98b30d2c08f83d1013a40bc4e7c0930359264e04c8d308f0b264c3c289ce98ab112c82f93a10285310e04c921a8a0b13042824c41808e419a61ec3ff0a2a48cc7f78c9e8b9701141a6840d072905960c580af02ca172a61dc4c1203930de2e79038986718f43258643152530b6070906e985341d431f9050909717bc4254a0f8bca283a611c4df2525307e5c783d69707037c1c2847296fb07cc0e54b7789ae47b49fc8c2b08e12b0e1b9846e948b17bc6b147c586d21f148204a3f8caa445a507c5b30c4d1f163e2875a88d303142344a0d818a055a4f0d4612711277e5a88127110d26ce7bc8e3704363e2a4cbc9df1366279416d899693bf277c50782dd1489277e16b82d9158527765ba89df0bee17e450689dc93bf27844ef85fd05b228fa4f0ca0d13c12dd65ba8b770bfa2df25bac5f70bf22dd24f4d37713d12e065bd8b830bea2e0220fc4d30bd60fa41bc841e98330b8c9eb80dd20d1303e54c80c510a130363288669284a193a605c0b705052ff61bf90a8880f101c3134bfb89ba11ba545c53515152fe69788cac97ef0a6c5f9c6410d052fbe29789b897d7112c837846f00920d2c1ca4be784e24a521fdc5df07f52f96018836b27de01a25f0c6af0c924f7a5efca9717b30b9c8bc4bd583c6079c2f4911c8e2b1c545f44bd18a0e0baa5e7d15b129d2f2e5e58191179e0ccc09b852b24852f3e6b481789797135426d92428c37186c3504bc78c9609f413d919f23e9174629b86af0bd60fec8d181bb045217425e2c37f28292f0e0a0814703161312486cdb3080236c247fcdef1d5923de47b88ff12192f06031821b1c392ebe65683ae920f006c00f930d0a9e0e5a47fc90711ee0d8c47f48f791ee241a5d3c09901092e7606291fa971b01145fd4b858b66492a5bcc5b30abd2da61e18b63a1be4eca5a7cbb921462e5a5a0c0a90db52cfe27d852895ff50c48c14af7815e050a579c0af15e305fc0a14aeb81322ae60208080952732b41d94a058cae4cc4512864e93ab27cc502459595262752074c0e90b2a2ae42ce859716d12ae62ca8ab916e1275693d89d4957315242ca9064950715143574a758036003c0f24a6ba06e) (ReplayFast.packedGroup 6 0x43ac19f906a86772d0c09380c5271e1c5c38e87270df6209a16fc6b90201056608086b908d2030c18b830f06261fdc080826f042e24a434986990d3e1bdc46c8815122a049c23c8447018a28849c787170e3a1dac39386fb0eba12cc2588c9d02b2119c201803100d613cc3ba86ce8203030c474846911ce20cc08086930d321a7c18783130fee1bdc0618b28820309bc2e480c3062e0c4c187821705be27ec34f80c520ba1d5c3af876b0dfa0cec08090088677049c835851726210b7e35a826f01860c5c187849905be19a48bc868105aa14b419d8a4b0b6e2962296c8430b6e213219dc1270fc24e3c289852d0e2d0b7e22e826f0b92030c23483170626085c804884f0676049c16f872b26221db43b987190dfa211c50682d5032a19ea16fc5c9042e40241378317109e049c22e831305be1ca487580c3061e296c0da410197b2288441b810110621edc82e426f81860c4c1378ac1062609bc06189d28def141c5ec866925261cb49f883cf269909be061846906260c5c187826f0e121bdc35c882a8def0c4c18b830f08d209bc38480c30dee1ae44ce46f786260c5c187846904de1c2406181270ded1d667ef8ce90eb11c264d68829024e266a137c0c308d20c4c13788b121ee1c244d6472d8cd2112c3df426f84de3f7c061846906261fdc187869f19d21d644e88765135e267439689cc8ecb1ae44d689a51352126455547598cd2112c9498b17282e2fac1bb93808e5b271422384b10ee61cb43b28bd913291cae9818ac68e531ca439587590df61dc482e8a0d0a264c423fbc7f71067030c9664827993a4a2c5b347fba0de2c9a3fbc0c30fb3299456247bf962e505c245470989d226da37bc6b9139919ee07d811d0cf6006c05883a520d9172606192ca89f70d2c9a6426f81860c4c94241d1813a28f20abc70903a104060608837133603148378a4e81870c5c18980c302ae0404359826e85e3109c1f9426f81823bec96486ad166a031444341018202030c27d831d04de055c234831706260bc48c482d705161c5c39389a127ed0bc635980c28203030c08081570d5a1acc52441578202030c234831706260c3c34f88330dee27fc8bc82d5146220d44cc812705e243b40ab871d0b921492178c0c11df6235a0abc4e5133209b441a8a31024e45e416a90ed02ae1c5c393833f05e11bde41980c308d20c5c18984fb117609bc8bc82d5103a24b409393a90e521c64145938f01823bec48e44fb90660c3c46e410186260c5c23480c30dee20cc34f852b032a21440808a650a46139418784fd0666268c3df87f709f606ac04a47bf832a19c42258c6d1df6030408283ab15fa4cb43df87fb104e1f624d1c33305aa2ac42bd8585199504065ec81010dee11a418b92d1024e4bb24c6c7ed0235255e02d8236820304044ab869f0a560c3c77d90ad02262ac24abc95709fa227c187898d0666227c34f852b03562f640ca8101061e11a418b895709fa051437b80c30626268c19087f70129268e76782451d9526361898bd90d3e14ac0ca8469062e13f442886f70186330c35687f682031a4c34c810112af1a7c291489f8d3e41e23fbc7bf100a1fdc3fd87d905ba1f82257c4af0ab921465ec915c8def2f6437b48338d5a030a3f6c01d0026039237bc30f2522030a33dc0fb023a4f6c01d80e4818720cc4c689570d261a7c06187ed106619ec37b47ed913e18b463687ed13464c22419c693061e030c4ab898d136a1a7c18b8469113e3bec060862d18da085c14587170e4e20cc428884f154a1fb44d3485185161c7437d86a710a22a9c83581950a5526d6134826b04da46bc4f549a7958e049c8758a5b134746bc1a5932c931b1a7c061889f131a030c34f889f22ba3bec34f89a3020a14aa4d1c63d0c5a112c34e848b09fa13ec53f898f9986189a4abc3130d3e030c935889f9df647e48bc40c38d3e030c291482d821a14923f0c127271e412c50644af9ff607742b244a3a6b64c72061c4e508d20c5c189830f0d3e14ac0ca87e1018620b416a917913d1030e18787e10d3e14ac0ca84e508d20c5c189869d042e1a9c44f917905aa044c0868117018620dc4cd8a53149e20c406284470e2e1c743b586fb0eba12bc0ad846707b2018c20190151499030e10b8313062e11a437b869f0a56065444f917905aa0c3c27e8331028a139428784790186203222fd05727ed030e22f9319152226a42518957024e1d9c0618ed71b161b248a1445f88be263c50380c5104d117e137832912ae117c06290591359255e7298e7b1c9635fca0783c912ae1baa44fd009109e26d45528a971422049c5068d55113d20c64f593dd133520b64288a5d136e2a9c6078827824e055a3f0cbd909fa1a7c29581ab09f6268a37bc30f042e1bdc5ec883110660c3c18b8469134e1a7c291852b09f61bdc5ec8831028a0c4c41387e105aa20b43538bdf136a2a9416f89ec934702544c6d17f0fd920c64d3869f0a4614ac27d81ab0dee2f6404a86ad0d6620123f0c9a70d3e148c29584fb03561bdc1878469062e051441387e101f6047c0d58333012a2ac402f80190fce25b4771482783563bec316811306660254558805f0fce4ef477147e1861e0ccc08980fb062e0c4c34c869326ea4c9c65f80e528823afc0069167046d1bde34f852b0356148c27d830f08d20c5c4d3814508f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x97c31041c185ce42ac8dc8117022a07020e9c1d3209a491449d41d3929e166c48141c58846509450d41c18c8a18dc35081c11546178c94141c182fa19341828cfb0a4a4b320b3c167038224cc9f382b303d107060b380f30022070434781c4838303a48dc810f0b0216142ea81d3143640dc3cc84b50381074e0b380f3002242ac0a481c583d20acc0fa416781e600448558055001e00348dc8117022a16042c2812901d215fc98986570d2a1a6431c869702fa07140e9823f0606451c0a3842102ce31344038caf197632d41e088a883a746e434c8117022a1a5c0be86390d2a03cc00890ab001e043c2c281d3154648bc1828d1724ca1e6450d41d38d321a540948241000e291a0e2c6970c721a6434a81c527ce074c5e184c51ede287a0e9c4231436511c65f41c58b02161418185d517860706210926081e746e40878117022a161c2c2812901d215fc02c80890116023404f83af0c4a11e4079801b08ae07d4855848b265a289457e80bf03d21a5434b881704821084284922b027e4ed40b389c91a9e34ac6ad8c910f7e3422079c0e9022a016404683af08f216142bf809f0c4a022c04491b9021e045c2c381290042070c0e080f30916071434584f5287607a20e2c2370b02161498991470832074c0f486990d2e48540e241d3a17205220e2c1730cae059c62689c9100e32d20b3cc071826013c6088961180103ce0e0823703e60ebc84a85810b0e1614989863708a611fc8a3914f0a5203cc5508167066a106a0b3c4190a5208dc19b821905d2074c16c8167050e087472d87e91bfa071421b854b1c310b6611b8e1516d61ad440f4287883208dc0b3821d04aa1fa210ec23710a6201c24f821d1c21074e29482370682074c0b3c1671e0651b210cc625104d07160a981511d8103ce0b980d720fd03a62bf8129007e0f441a580e900b2023408a83b1059a0eba074c34b07a200fc07481c5043207cc02c808901e6008210cc1290afe00fc1e8834b01d20714160894504320ebc0838093020602dc9fc84710d2207a210cc3d10f3603a40e2803f0afe04a41d682d8838b0f4401f8945069615fc0949171076212242408091020e03ec0fe890720e21a4483740e987a200fc1a5857f02520a1c3cd82e31fe245c49a683b121e62d3450c8091012607f400d81c3038a241c62a85db0896417c575848b066a19a4304859f0222038459f8219071203a417789e90f0a13cc7f5859485df0bbc7dd8f9f1f7a38343528a7684332ea4686935b086608642cb897f0d4e26022cbd33310fa26cc5ad84bf16b2165c4e042199f923e1c0b38bc11c3a0864707443393d21e144c884f30b2a265c27484331fc9167e82f8efb18b20472171c3d1050e1e6c01f857f0252256416cc34b0582161c2c28945075e112c58382cd01c20344171907100424d5c02f805b0fce3ad411b81d30f9e1f4c3ea87d105b23832171d0b928310b36160906f1af61a6c6c3839485830e5c1c985eb1b0d0a1e01f83d100b20d2c1e8859f007e2514044808d265a0ec41d782cd03e6160484387ba825300f40dc8129058201640fa8089011a4224337857f0b020b8c1a5932d00420ebc079899f0f76421c14342e38cde022401e87f705c609c40838299105230648438cac85c70b8c3b693989067179c31142c18afe0b0225ec4bd084a28523b5c5e90c450b060dc81f705820f440dc803d0fee033c3b5808f218d1dae01e82c103720f443fb80cf218e0b0408a81b907a21fdc1498d9321160ccc3b54831861e0c0a160c1b9058207da416c5b50b6645723b8c5f7163d0b060dc81f50ee206e41e8857f0fee212416080e710511f86200843921fa01aa3ddd31f26fd1dc601e877100ae46643d9915c8ee30f440dc803d0ee10b061e881b9007a15fc1608107021e42243b8c7f70f7609c40fa42c183720b040fb45f58bea2532160c57f07a206e43fb82c1105207d2160c1b907a215fc3fb803d1092422c16087bb2262044414c839f27ae017402d80610fce10643f08df51d2a1dc474948298cde20a2415cc8d08e520a613882e30599209e2948aae902b007493247fb8d16193c22cc45b08b2008216dc80b10360b6c40647f7807a079c29a93ec8fc337bc47f8df1080a3ac23ddc7bb053a1a746f947bf8c320cf447847bb837220ec0f3831305391ede4a788a104b623ca3cbc42d0a190dfe1a6837f275a0fd23b9c615087d1dc60a787ba8edb41a434e855c8ed74224083895a8eb329943ac4765899e114c8bc866909ea20b424547578a560614291472d9d7e32a42b1472b882634c2394c6f1084e3532393c1ab01451c3e63e93730e1d1c6621393a68aff25b42bd857e8e2f017c80b470988fa503a37cc18905fa519a35ac8071476127e37c849f108119ee78a8e1304363c8a2e4c4e909ce2b8a296c655170d0d067e58e491e12260443c806516210c7e1a0831e8a2f0aac75541df83be22ea1b8c37118c113ce4ee89e8897f2dd45c044b389b2189c20e809b067d12be2f685b3095e4d6c8cf44b186d21e5c4dc4469897e48e4a378470867f107490e841686771a7495085a505bf08b4313426f8d3e1a742c74159884e472a080c5910a5e3822061c31701861724080815916a6030c2e4846902b204041378313061e0b7c53792d30d3e0cec19f80c10ff50cfe5a1812721da1c5c38e87270df6) (ReplayFast.packedGroup 6 0x293e50d85752055292e7ed8fd3079636d241ad41d0a551dfe41a877e85570efc7a742a794960a9c9d58ea2854f0aac1538ea894973a647ad44eb88420fda274c4e909d6172457745c19b4237342e08dbe92c7367c6dd85c11b61257e4b1895e9493243c1ed892a92bf2ce45b284ed12bd258e59b896312bd28be3458a2e9427135c8898e010eae41f209ac13500410a8618982a1232e076c86a829b01ba284a523c05f00b60224133823c9477017c02d823e8543076c2f782a11476192c9364a3b83b6465c15089bf0c964a6a078c5e900be03c2518c331029128be2f6865323c528a634591e2943346e4678824092f7036c1878f6712f632321c5ce05156a0e2c8c54a15861e25ea4dad197136925ee13f8205206a166457b4497892e25ea509c3792661284649890010a9d28362d98bc4941708144334a07a6620a6a2c0d0030b01280e80e900488371a2c267841a9153195c45449ff87660d561aa846e8f7f1a343df42c7862e0b1a483c017120d153e498854e9083196c42040e38312038a1fdc30f07f527f627e9470856716d415949318a7224c24f6c2fb19311a4e1618c968c671a4c3478633047d1d1e17f874693d71a3495749e980b649d2386c05f0e19241e008890693bf178c82a49dd8132508a4e9d2f9278d27462ef909c91a7178c46949cf8b662f1a437cd9d2511219e97c9304892b21bc24d849510cd25b67e98f910c2a3f724adc95b07ea024c880896c846b193c11a846b271527160708efa845f08bc896447b8242271446042af88f60aba4e6c1110a55271609180ad024127062388ac3191907b67cc8f971f3a3b440f68e2a899704f426584c90c9a3dba265c13d099526d62578313136926e680284c8936b076c13b80cf054104e6140845701fa04e405f42778c9609d413b89b3a33e42a24d7ca8f063a29822c4d261098a18fc2c449ada68623d24d4c047004126564ca82388fcb03143f249a7813208f24d2c95b216914b62f7852c850f14d4336844b18da18b41bd82869347323483749a18d5a2b8a439c8732831267e18b894292630de496d49198a6a0d2c92e491387124b6a2c9c593123224c2251c5ed0945226e44d891291530c544c4460588a20cce6468ad68463179432988a924ce13641998231084e4e24925822d13f108c680a8f7d0462295a199c8a90ca62c6c950860506760de452b83331449267649981489337391c770814f1e0d266630191ca90df21bc4344997a62a40124cad0bf0479264629d8c8c931f02344e743338bca1a343488ca706660e6c20e822f2161210685a884121f1116622c84cc9303133c350497f8fce162c2f4898e9233126c48c41e5803e004c0f2496da47610944ad4961a76a175a4adc44d09a22f0c05784ca92b31924262494f81162e4a4a2c5dd0c02187a49dc6550c9e1a44238493380da21ca48acca90235244e489849512290cb619680949253030c11f490d8d2a189a47fc077286d12ce2f384b291b30d2c92d437789ba0e2c238846f06ee32321c5c4dd089e1144646838b08ed235e20b8b8d083922a62f3861e910f3adc23840f7937a03dc29148798d3614aa429c7e70b16179c9678851880e4dc2427cc6d072a18b2426c0af028d211e0d59168908704541eb45898c921622420c373191920ee22a8b3c906f111c10890ec8efb1df481048358d4e4412274c4eb09d213b456f477d8d4e1acc543417980fa13840bc46078c0e02522e2c7810efa1712414c45108e1209e0a8910c90132024413840107fe38b2413cfa3080a38ba2edc5db103f35d41ff84051ae520267188faf08063e923fbc267046d1fa604d82668fa7137c87847d182862bdc53a836c8f9f1114330852f23291e6e1ed90e48ba317745f882f9283d0e36329838d0c7e17421c6c3eb0a6e317410593df0f32411417c838d06f249ca3ccd3df027e409c1f585dd05fe1c542eb8c3900de48321fdc20916e61bc2043c087233a010c1fd46af8d5e0bfc9ef46af8bc20fac35785d70a7a2fd235ad02724be19243cd45d1a2a614dc35a87990ba11efe18891e28f37134c1f586af19b213223ccc6af071a082c17a87fa8f0b2b6c79d8af48edb11649e580208d6b134c376469d835a2d5a310c5eb2019038e17f814481a7038c06942c78bd201f411f858104ba1384895817b03820b1c1f3842507ca1884632836d2009188600d820526d5176e4868d708b3f179c296459b899e27e22cbc4d1215d1656340863f15ad161e0558585895604aa2c0c31700fa17bc120452581b2493228bc5bd09e716e4219c6670d05106e2f4880885530aa41538e9a8683145c7ae43378c9e0c04a0542ef8bd60e2426e920085c716d434042d989be11da159c63d0c7e403a143c6530d1a4ad4957421d8802313a0f9c69d084103a60f980e8843300ec02c41f38b0a15fc312809f289507a659088b082cf059c72741c5838a05440a78e64838b013c0a68e0a8383017494b41679cba054c0a68df681e738d40a98efc81d315fc0748b0722b903a6079801103ea059c32680f3002242ac02a91b90b0a15fc09482e701d245747338ccb0606319412f862481d3059c31b91b90b0a03a40e0869d0d3e07a49178d17084207120f4c69f0d3a16146b180c32506286c68b41c185ce059c079801100aa46e42c281290afe070434d81e9141609020f4c5850d36)) (q (ReplayFast.packedGroup 6 0x84c91e83810086403420c8c37070f31ec96640d384e630648588aa280f306ec1f680d30bce01e491e821397fa14dc10740d387da034c7fb85b72599034e069923d007a012c1eb83ec81a7194c2f280d3255a457a069c3ed0b66295462581bb00be034c1c3916104261892069ca5507da16cc2f2805f0376312c1ba804b225e187c3018627045e45ac0b980d303c1319664a8c8287db0fb450b4c6188fe40a262cd1d30c3d295606b935c87db194462c85e50b62457c1f693910ae2312c52a839320c6420a62cc1e320c6457a4f4d0430c961bc2039c31109aa0fac4f4925f099619240394c55890611fc0df4c4f8aea458a626c3ff193d30ce82f8d7b1a612f1e04582668d8f1b1c83b4baf8d7223d2530ca61175d294635b8950920b133c528852915e64d5246fc8df0d5a2412537c00f14dd225e5e388ea846b195c11a4065912e019448547cb8cd64b32100c20110050b7616e87ca95ff0ed48b18afe9827443c9664c0fa602246a0e2c1c51d7a07146ff8e5690eb11bc1bd8c8c8a9f4d6c01081dd0a9d218642b886110e9269e2f6853b03ae158a1c7c649071e11424c8c9a71329244e0df8bc28f5f42c464a850c8b9b17942d993a50f5e4de44c842ef85de14ec4894213a1361734109933c85df24c464682ee980f30cc8b8855c8f7715742af804b0f75261e27085eb130d2fbe97091ed25d12dbe97092e516dd2dee2ee8b7a904725dc062882292b743fc4ad4bdf97be23c64a886ad11e12f7e3548bd98d6e23d247dc48d093223ea5e3c8e306ce237a5e2c6b903d125e6222848f12f12f0e8b98a8087cf179c61783e70ba51f7e3ef8f409783017c02d823c97270814a104b8da49e3afa5c3c0930c19255e02f8956970302840e04b7d807e0e5a5bdcc2f0c3d01e62708079253d01ce2f090150ba63174039871696eb1784270868906224bdc4f446b589aa4b5435a4b73a5ae41fa5b3c9df18812d4e31d92a893d30fac91a49df803e4b0a4cccc690416219a3a6c7310e991abe1be8a1287f70fac37883fb0c921aba4acc2730412410c5b28599003a050a2cdc38508ed0fbe91183ef000e166a1f7c3ef13be192c0098b648f3326649b2476d86d2119a1f7ca5f13be410c6a4922313d2003c0c48143283a1ca427b83ef12b115062558bbc87b701941ed8e40871b454c1c645198ca21462171c54116a50ace15982e28def194437b474785f21d1a1c6c68907190cde87383368d6b13243b646af8f321abc35a427d84f609f24f4c09b13d12d96378872907e52d767b7850a8aa745f42a94b5b822a11da509d0f914251c9e02b8726960f0fbc80244c980ba018426447c7899e434a3e1cf3d13790b763e382dd0f8526660208b069057112c41545df8a6e177c2ec899927592d6659b852a94032e14500495b934a42d487c834d12b52d5e97e872c96a709ec5be4b438a1610b43114387870e0dd46344a2f862e28ba108c0c504224f7259fc5ed04811ff63fe86e6967b1a7c1204b3b8cda27aa59cc623166f068c0d58c2e966b03d43394b278246047c0c08102964315d45de902a962308145404b07842a2a0257fcc950c452bf6829932e95eb133c2634aef960601944bb4ae39f9a093c7bd47f780be016c04487f695bf005c00c8546958f195c5d14ac381163f1a560d0f323a6175a450c81b121e01944504a4f9a1a310c08d417589a605d21f3c3e7012928de06780dd004117162e28e068fa309cc18687d1201526ce2cc81428fa328dc3e8489b837e3342117c043045d16a62d48a4e90ef076443b41a5913624d40d2892490ef3fec4d9487190ee21b424688709577323c58747e38852307a3c2c7e30f09218621a843110c12ad64bb8b0300ca21b2148cdfd1bf2013a11ac2910469150e2ea85d70a860fca559d34900fd2ac60308089067d28ae515945c8e2b00841f88714945719249c142cf945651ac1674a37841e28da538c4d5227d29467b781652635293681c830386060cd451bc303031240d2500d0f3169a174a3b8c771163127ce8b1861e93df123c4364961a1e6258400f89f282af055c362448989120482194c89f07690c967f48b5686430c84194832514990c864f78321140107ce34f81f283db3a8476880ab03d9146622a8518945729c4559831d146d27ce2a18c6693ab275451542138b9e084a4eac9d5065227cc5284aab95761ab45bd469d811a024c34e447b830611ea540cb3b04711f8e3f18aab16551d26970874894cf13d454049f194ce4c64190832513e12aae1b1836716251f8e1b28367160508063ea82010fc511962f0900c858b131c266869b08ca0b12376c6890dd926063458980954f0ecc9a693ce92c3474c87989609547050c98d4a97a31a1eea54ad2b1098d272e1f78d0492bf18644af4237846e09042f189ca909f18b41a5884e89d71a44345868f0d120524a0c84ea952314ac29484fd28392926524894a94ef2eb41e2ca77078a0f341e083c71b6514f6344853d10752a3e61c862290773e5441d8020834343cc8e9902a81db03b40d08e7e94ff0eb404a4a77878a29dc1e183bb1b8d29de6dc83c91fad29be00e839694c706146ac4a4b88de1a6c2b143c594960f141de83bf1b950f166e183c51fc52986214852694bb48440a490bd211e42fa52dca1b22c640aa52ccfb51f56101471a4a5380260eca156c2ad22dd) (ReplayFast.packedGroup 6 0xfbc0e6852309b61bf41b181010eda18a496e855082032b6c080878b0e3e0a345f7826b144d04068aa8101165e180459643638eb61d7c3c3871f21c5056e9648e0107de073416e8523099e136c96784670c36056c93b80c510ca0d8c42e415b8c360d741f781cd05ba148c26784db1c024b3c29481950a6621b456d8b03181e0a3c38e86fb02b6018c57781dd03a229dc9188bbd0fda03b2299d2cf1c02148c26782dd0c361e4c1ae8b1b07de14cc57c85c70f3a4b3c56887f10a522cdc57d9257160114ce9678e010a46133c16e861b0f260d7458d83ef0a5217cc1b187f3162a171c3af878f20ba0f0459b8b19163e14cc32e856a8f272c94584836315cd186e29184cf0c362a943568b508c3738041f7852309b6186c37ed2ef24ed186e2e3875f1ed2246a2e3c1cd0e3e2dbc14744678f0a21ec5a38b2b088e0314233875f0e3e0a345f7826b14710fbe16e8523099e136c34f869b1c024b3c29481950be6186c3e587850fc221ec58989d9168e2cac22380c520b6119c8d880630eb61d7c4c1823f0f261bf40ff906b0b8e29cc1f78b6c8fc31f2c3f088b890372cdc4d847e18a524b3c700852309b60b7430d87cb0f0a133c34f869b032a17cc5b787e08feb15d42dd47e1921e246c40d892b018a20dc223905b0eda236c03188a10eb6297c11f8793273e252a3e5c2dd0a461a6c53287cb0faf141c4f947cb85ba14a422acc4f246245e433484552101186e95082dd169a148c34d82dd0c361ad62b185392461186e95084bd969a2afa16ec523097a14a40d5869b05ba097c2c4c3e30c4d0b76294852309b64b3c25e899328e20b7434f869b147609042158cc2897b14a4a38852309b64b3c16e84cf0d3e1a6c70081ab25c210ac25e8a3b012912f65de842b03562e9c12f86270b6e025400680150f7a1fcc3eb87f501ca031407642dd8a46133c96782dd02b251c429482dd0b1226f429184db1c02143c86c861d20a6085c1dc860f08560f440e0809512fe005475f861b009e391472484bd1aed186e30d86b51d163b7c4138dc68d6b1f847f089ab1b81186e012802d1b090b762c489bd0a46136c86c861d099e4b3c29483d708562ef408b8111038251c43439053012a25fc16e8e791f763b547da8fb11c6a47247d545898a461a6c2948a0f0c4e51642d6842b09ab2cdc30644bd804e26aa1a0c4c127a102fe324864b017d0aa6a1982a9068112ee26a8508897349045e544b58c2210ea24ac70121821c0c86680ab281e04ac23c84878956140a23ac34b18950fe60a78e3487eb208c4aa437fa41a4054819435b8d1a42dc5184327934229f214ac2950fb10a665e28966852b113470081a320f909de0ee886e836b262c1f985e524c504ee30e82232759046605a85b30b4a43ca05ac0610bca4af405a83f907e602340498b7a816b0e6c34585e5257a09bc0308653036a48ac26184bb04ee02d458d853500964c3c84581190c023e1473392b725be1c3208cc3f5084e162205ac0b504ee06d425d84c304de48ac34585e5257a0184329813b25aa04dc098900122c208b464a83f50a6e312c51a85d50096414c4b5861b236e0462116c1dd03ae008209dc277036a12ec137868b0bca04ec1168b9f259904ee05a8277036a12ec345813b2162179495e8295146a0a6214ac5e5257a0c9c67f814122020a52193cc4b053332541fa42959a7a45843298c9506fe186c8298295023904ee05a8277036a12ec137922b0bca4af403092df027a400475f9005160e14dc625896b21c2012c82981198a6e01843298c1f0246389c5e840b584ee06d425d826f2456179495e806108ea02d496f8ffb200200849d2900503762b0205ac277036a12ec261826f2456018414c8ccb084e46d430693a513ea08b48b08475064e1c5435a80b3027602d418c8095052a028408c4327845a07646b08318853306d425d868b232109de2f28e68836b179413b855f04ee179495e81b50d3e332c14c842722060fd44a293e4857f125443842778bca4af43248537262a0b120dad3530bca4af421383f5128a4224a0f90e10d16194c30d84b904de0a648fa804b25fe4584030827703b6330c0da8b8f03d63f7c5e888a51ee6092c7a441b5971e07ac7ef8bd1059e27c445282bf064e126c53c81b4857f09347ba4277a6a6179495e842707ea2514a0f90e10d16194c30d84b9145209bc8fa804b00c2097c82990b1013e0d6c00d8d3d140a09dc15f8a3726f90afe056829d057e0ba459a435b80961a2c03086532002008465481bf122a1f2c0818bd102450a6634584c1097a12d41ad85e52322187c8da822d186e0184137842523ea0d3402582992162217a14cc22d140a0a64800825f26fa121c4a74881a5e60c2a42fc22d084a09bc2f2850b13b61f446068a168a4f133c2608b810a4d09be2f2861f236a109c8fa91cb00c2194c13789808fa30c644ed830a8f8706f4605472790be26da370c099217d120e2f285b113c10fb6370932a84bb199c2d386808427012c022936483cb035c84d40f784ba0702069c1bb01a6083c32b81bb13f20c3410640d38d361a7c07b85b30b5a01e41f681e50426220402f80d30e4e188c61789fd125d034e53a81e50376017c069916081ef1a4434d915f0c4e187c58582730cae1f0c8f280f708fe120c32747c38f8647921f6c1bb0fa24d72109c1bb0bce))) (q (q (ReplayFast.packedGroup 6 0xc8c0598d9905fa0b0c74b42fd9e9e0d3c779851b05fa1bac86687550e0629a491f42fd88f20bf4059434f88f202cc303808d0116351470d93fd0d86432c1a78e9705fb503c76482fd21890d3e05982c385862ec2191c08d01123d241918ef322ce0d3a191cf490646366404f834f848e3d12191c34f1c3611e405986071e9e00947a8851b05a2014436186c921961c1465b8323288a066c0778ec902963a5c1808cfe869f3d3c04b809b013236647a28ef3067a1d0c7a842d18a364fea059c5a10b02386c2b08f4b008a3d441d48d9901323bcc7a7851b01363d140598607198e3324168805113561b3430786150c321d547ab8f5508722fd41fe834f0ae50b4600085a108f20ea46cc80b30c0e12141688e968b4315847a583a91b32160470d8f4f01363d140598607011a0d2c63b83af0ace0f3c7aa861900a61b2c3bd92e10b4115867a883a91b32160470d80991de63d3c28d809b1e8a181c9ca86cd0eaa15822c0c6fd1e961714044808d0166160477991671e8a0ea46cc8f510c0e3d3c9fe91090d861b3410b821f04361cc43aa8f0d1e861ec481c8f570b7e173c33e8f4c8dfb1714044808d0166160477991671e8a0ea46cc84c38c0e442410b821f04363c347a1804b247a156c26145c58112023405985811de6459c7a285c501663d3c2008f4d011202342c08ef322ce3d1407185fb84863d0a2c0c3a91b3200947a880b30c0e3d3c28d80510d921b343828755288a3b242c08f4b0dfa0ff420085fa8dfb181c21c8f4e8b030ea46cc8f51004a181c02886cd0eaa1b1486d8f4f0a3602cc0458405179a313490485808aa3154473843a99ea202cc3038f4f0116025c04e8e1b1de6146c1d48f4b080a1bf40a58153029e39c4764855115ee1c567a684ab0e9a48ca37ec0971c363d3c1d48f4b080a3d4404e8ef30a36181c37dc53117991ad63aa84388753027c7a280b30c0e3d3c0468cc719920d2c1e8934d075e318423f8f550b0618641d4462995ee3b222fdd4091e9902ce7a78f53016614ce2888f508987181c7a78f5527fa18648a444bd820a3a5a071c3fd080a1c641a68f4a81673d3c7a980e31e9a0d4c0598e1b012e026c6cc8f450492090c2b08f571e861d4438c90dd081a1ad2059c60701661b4c36b90dd0eaa15847a2809f0a6502ce7a980e31e9a0d4c04484bd1b32027c04e8f451de609241218f571e861c642e783fd206e47fc90484d31e1a39c405981bb135112f62618f45014212f2261c6070ac204043a844bd81c63d347a78607198e332477984bd0d861b2436687750e0a1d5421c843f07fa2ef425584ef09e211e42fd93e51eae160c7a884c32766053c76444bd8c0e4ff2071c6070c521d443a790dd0e7e436c0718f450136027c2998e1a81c7181c7a78cc71992091c12482431e923d5c7a186fb1c3610048ff8f0d0376038c7a5804b27fa366404e86fd097a3bca071d233179a12ac256814b01c63b2237ec08d01120d2c1e88021076240bc2be92fc8df7181c04b80531b311ad69cb8f4a8c53181c7a7843908020ffc70d8f4b01363d1412486288ac3181c7a7843f0ee624e43078f571eaa15d42b0465d88fa3d42314c9391eae186e1f18f548c0f3d3c7a883c907760f1c6cc8f4b1eaa027c1f185c79e8a17161248f568b0339c42a88f4c8aef054c62b93508aa3052c0a78ec9015e484a2a7cb491e9114ce9fe8d98897b48247384455983a306c350437996ea035a163c2d711590aa64d3935b0b6a4c320f6c88313c9067e39181ec82f70524499817997de422a09ac653062e01f409a912b02f202bc4258ecd145e261c9ac809309d504d627083170ca61bb403e84e1062e17b40cf8a7b1af2463c7308379055205ec16381d7045a04cc09a92c7084e468480183ef8e96285a163c2c70b010aa66bc83790bda138473080cd0a9e0aa42d88a16855317b46bc837909c23984066822d0b0104d65b9841f02690a8e09f8714853b30d4303428d8a52115434085070cce458a0adc15b11be0a340768529053a187482983d708560d2c294852309b64b3c4c989bd0d3e1a6c7009471136a32fc650823e853b4b84291869b0c4e16dc974428da5c203b429184db0d3e1a4434d92cf0a52027408881d1051a04a401e8117021641a414e924d28e21934320827506624144151862704be10ac04a897f05521f72151c61d0b662b1c3ed853313210a3629485230d3e0a8c076415b81da148c34f8e01259e14a41dc815b051a07460e882a2851b0ee41c8828d07dd0a8e08881170545056e1dc85230d36056c95084bd07c60ee435a415b87724b8429481d102b64ba21f7c3b907de0e441e24533966e0852233c27306050fbe1dc87f486c715dc8444101a1ba4ff2076d2e105ba148c26d869f0d36380496785290be60fbc0e6810103a2056c1b1858b0b621874a2c81e3132207fc07688590b8a206c2338b3715b1119e0628b3710b5056e5328b4d051903b629485230d360b741f7810109b61a7c70092cf02b60d8c2d8861d0722493c4ef81e313223afc5bf871901d90d8e53285230d361f5a0adc5290a461a6c16e83ef03a2040453292cf02b62d3414690cf15990a3622a83c482b7152453289df23a504061f781cd05ba148c26d8e01259e14a40ad85490f0a4b2408087f310ca2c0c4128b37163104069648e01259e0b740ad85490f0a) (ReplayFast.packedGroup 6 0x2ae43628f4d10121cd410e419387723d447a7845d005e036c0c98c3127b22ae470d82ef0ece1b249fe8d9907a2044487c8ef30a360c92177c4790d61064e34380db1eaa1f9c017819305de4e741c185cd15722ef497088091575064e06d8f550fce3d447a782fd1e960f5c87c81111de6146c191839f191a0c9426e90750c7e0b2c81b8a6b0bc2064c210850323be43647a9895f1e890b2e20c82cb17fd0c966868bbd10124b845874323a7ca16347a68a9b07fe242a17ec0db1eaa0ee47a7802f06fa11ac23683731a620f4470d8d9927fa1b343aa82fd27ca24bc7a68f57080212d217ec3b91b324ff436487670fce27047a8845d198e33241d18add05fa3d4c288867709510bf696283248587286c7a64293877e00ac13ad39707fe0d248f586c484e3087c3fe421d86920daa106d40f1d9106662138a42820351645b340e3a8fe01a2059c40517c9028664d8a41028100be0598e1b012e366404d8f45005e3d4c0508ef31e9e145430380530d921b343828755033a096488f40b3805e3d4c0508ef31e9e145430380b308721d4c382819b01c639c40508ef30202022c0a5814f0c5102ce7a7840501663d2a071cf4f005e3d4c0508ef30a2a181c0168153066e3d2c059853100d102ce0808f4f011a0ff420091cb1e99028605980e3037a022c0468d451c3602746cc80a11e8a3d3c30393fd0d8a091c124824321b63d247ab8f4313da0bec10685cf042e08747a640e3811602346a28e1b013a366401280a11e8a3d3c3038f0d27fa087c36282490486436c7ab8f43043a01ac0718f4c820302cc255810103323b241388e1b02a239c40a78ef3005e193457a923b0c8204147a893cf0d060692138c02f016619342558199098e134c34f869b2476133476481010296022404c8ef3029a39c40588041285a51041498273266209d41f88798833302cc080814b0176022c0a083010df232dc7a441019e9e00bc7a985330c0e00bc7a981991c3609c4779809d1b3202847a28101016613bc23c83471d2e1a4c17e410182021dda138cf4f005e3d4c059851506463d241618e9704e20d1e017865d1ea50cde20286fa864700bc7a98f4f0a2a066470d819b005e3d4c7a785150c0e1bfc38387750eaa13c488f84390d4a183c2008f5722723d342e78cb685fb091c7a442c38d2611e4138c4ef0e5e1c1c0cd41999e9e00bc7a980991de6145404b819b0e06437417e402f8166181c7a782c306463bcc0178f4b04e236649ca802b0d861b1436486a321b61c141a78ec9066e2f340cc819b1c36143c04d8ac31e8a12ac19e812b1e9202ac261433785863cf41a38e1b06463bcc1a78ec9029a39c402080b3016200bc7a582710c0e36649ca86c30e620cdc7a78089095648cc7a68353266243e4a20434f805e3d2c30382711b324e543618731066e02cc7a7808b0176050c932834e868f00bc7a58607064609c46cc93950d861cc419b8ef301663d3c045814f07523b247a680bb028612ac9194271866e00bc1918ef30166022c04b8e1b04e2053c0a98ec91ce202ec67a8143007643e40724271805e3d2c7a780971c360cdc05982c3179a1b3c35182710d261be479e8e970b0e3b22138c09f066e0c8c303805704e10cde0178f4b06463bcc3038f4f02960d1c19b8ec9029600bc7a580b305860c8c77986071e9e36649ca802b18de1b0c36481991c361a8c382809b03363d14287833d15863d242558693025602ac74b4337829600bc7a580b30c9619043268f4f198e12e46cc8c6f1c36026c0388f45066e17ea25cc14b005e3d2c1918ef30c0e3d3c1a3c09f012e3d1470d8405179a1b5436b87050eaa30147ab84b90a9d00be0178f5084e33d147798c8b1e9100be1388d99012e386c04f8f4501660c8c779808b005e052c0a78ec928ce0c042fd402f84e236641a3834b005d0d1e7a783231de62ee438090db0a3609c46cc80971c36027c7a28c2100d20d1c200834d1e99130e3498e96805f025c70d80b30c8219340448cc7199200bc0168f0d1ce202c49c942718646013413881208753054c2a8427ba7763b22138c04d0646048c05982c3011602dc081827104f609e41918ef323823d441d4814b1952269479e43a997b63d3a191c3231e96022404691671e8a022c6a28e1b013a366405986071e9e130c1fe84011e9a0d341a08ec9068e44340a88e710162012401081c70bf50d1e0598089042e087c10d8f0d1e8606f402592f304190c8e044808d22ce3d140458d451c3602746cc80b30c8219343038f4f198e332420283231d9231bc8848151042e087c7388f0d0162011c6208ba3068e15248f94323811602346a28e1b1e9e101404491671e8a02746cc8607064644221a7c4ab0ac10c8e059864b0c821934663821704360c8a161c0b31e9e11e41618f4b069e36649cb86c30d921b3486587310e0a1d542428f511d2e503c7649351017639c41d48ef30aef2bcc25584c10ac348cc7a643a98a36066c626814b24ca3d321a7c2c31e9611e405986071e9e022c04f8097013a3d1470d8ef3090a3d4474b851b0aee09247388f5700760d3c36986d5219a1cf4382940f0942066c764845d029633d493f434f816619047a78cc7179a337c0a5814f042e086c7648f430e8e48e2191c3371e850bf66cc860700a50b0e7a88323058602cc044803f06964bcc996908c8587)) (q (ReplayFast.packedGroup 6 0x2b41a580491ea2058c029850f07924ff4366875501d60ff42008f4d00c2108c9ab8bbd1356183c0c98f570c223d541e78c73026a2ea41d7828714cd064e287802f07c63d5449c8f45178e0252075cf5107924ff4366875500a6143c21c40cd9ea23d3c0668d9907921e9c0c940cd939a014a056c34b1ea2058c029850f005e02940568e97019a386c55c8f4f024a0d3c07586eb0eaa064c8428d988327058c7a7802f15723d44029850f0792064a092c3b907a204946cc40cd815a3a5c0578ec9002a0d2c7a880530a1e00bc10c83b907a20f3c6cc8f551e9e4ff406686c3029e432c77987091ea6061450f4219815a3a5c0578ec9014a3d44029850f069e03ac866902d0e061b24a228ef3022236649fe83c91e9d08066638cc9046507be0b180530a1e04bc9cb8909193d064e1fe843882c7014c0b1921683132f5c9fe4163834e014a0b0cf4f1b3205561e48f50819b00941e58c6b27fa0ff420086c30d9a3d343518755281a12ac0ac8f570c2210fa055c1830241014e7a780ab1ea2146c0298ef2815702ac7a580cd079e1a1c970893480a7014c7a9818501563d2c066802f079e10a42d18f54824b0ff45f140539ea23d3c092814b00a63a5c0838d9902aa2f6c7794155897a014e092814b1e9e3d4428880cd077211f40aa8d9900a6432c0b080eb1de600045b1415581563d2c1e880cc824b3d3c7a88511019a049477981051d2e05840aa80538772014a0b0c47d21961dd438484ef1d9212ac57940538d86014a092c0ab1e960334092819507a20482092cf4f1ea214440558f4b019a0ee401781071b321e9c88f84390c1e0ff46988e1b004a0b4412c80ef84ce3d12055cf511e9e03341dc81251ea614440c98ef301563a5c0838d99272e2da4366814b0eaa04bc64f40ab8a2211f40b181ef09de12ac0778ec901561c245cd86eb02961d54097843881df02bc0b0812f028610e40c487511e92433419580ee82c3052c0b083371c35058e3bc872f0ea61c1c21c81630335064e7a781251ea63d4428881051d2e11f40c98ec915e612ac27781110eee366486e9396832704947a98f511e9e041474b8709205a1b249cb815582223662092c1251de604440928ef3020a3a5c7a78d99272e1b0c86587310aee3b24a07847902b904960928e97031e10a462d41259e9e3d4428d80cd0772080409781251d9202bc0c592650e2a050a092cf4f040204bc06681931b323d4428d83b902aa049423c940f0dd61d543b483d3074a110425385931ea904967a78f510a36080409780cd077204943a88438824b080410c8f4f1ea2146ca228e1b024a06740c98d99019a4334883842907a61bd47aa802f15720d747a4831d067a3d1486c89c3190a3c34a0a83070a9629b210ccf4f040204bc0668f510a360ee435a870684033d3c7a8814b17721c0486d8bcd1c36058424a8ec88327039c0ca949082c7052c097c02f07fa101455c8e1a819b03347a58f51064a36641e1877f019a3d2c017812f22f23d3c10c815d8a0612ac6cc93970d861cc49198f4d084a4b147f4850a825f3d4c8bc8f51019a3d2c0ae812f1de5057608881051b323a5c1e1847d064d04be0668f4b14363d340978d99078613a42558c3d1e9d04be0668f4b020e3a5c7a7847d07760c9a066c04902aa331c664835106960e4c1fe815d1d92033409a801b014a02c40568e97025e14d47ca92fd0cce2b847a8412f869643cc1d9934d169a06847a684791ea6503c25686e321821cfc09783e105da08548cd4135826a01241a8834b072617ac0178ca914224cc480092e105420a6c8ee869f260e169c2d287b704c23d1209ac04906960e4c1a8801700be00543f3915323aa3d0c6548f550b4e0a846c992e1040103360aa804906960e4c1a884e128ae03340aa804906a20d2c1c9802f0042016409a8163120e0f8c7ab8f51032600bc12f41939b323c341fe8f450e221b343aa87b11e9d058e7a8802f06ae3d548428d99079a23e447e849b11f64f64481415d805e0554024835106960e4c2f5805d015e3fec0ae819302c61cb467f90011481058e0aa804906a20d2c1c985eb198e3324270816283274214090415d82ba49c20aac0c108ba3d3c7a8819305de3a5c19183471b3208741a582c301c2036c09089bb10ae06541a784a10ec21d9c86586c9281e4ff466a928d02a90d3e23c847d075e10a47a942c3843a0d2c236846b1e9e0d1c6cc8f5103260bbc74b8323198e332428d85111de63d4c214934d075e40bc23c82c31d92503c81686c927fa335470d8f0d00b631544d142c3809201740ae80af246e48e210ec3471b323d3c7a8819305de3a5c191845d1e9643e49cb86c321960b0c28d82fd1de611e410e42c3a72e1b343aa86c90ece1284626847905850d1e0c98325805e0862191c02f07760f247a58d9900920162177cf511e9e0bbc1e481071b310bbe7a88f4f03260c947a9851101b6041c1918d9905de286a192cce321f240c2191cf4d1ea62bac57292b927890bbe7a88f4f0792117423c84851ea6144425081050ec21cf477987750e0607bc356819c843b503c5798ec883273d447a78193043a0bbc7a590f907a636649cb86cd0eaa0bf46268f4d177a0ff464f42fd8a3614447798f5308524042177c3cf032508760c98c3107723d3c22e802f07a60f3c6cc8f4b21f2308c0159397177a) (ReplayFast.packedGroup 6 0x10c7a5840d07a20702021c053029600b40528ec900863d4c0128e7101523d445cb86d921964ee474b8f4f169e068a029c0631c3600b401c80431ea602947648f51004a39c40178081081a398c7a78f4b07761444230807b094212a423c847d0cea014c74b82bf02160534779407b804a39c405487630ec242848658b972772053403d402d80863d4c1ec802c8087009473880a51d9202a40318e1b1ea202b42068f4f1e96010c6cc86db029a3bcc08f8485019a057203dc1a31d2d010e05680631c36010c03d840d08220d4c06380ef07a6430c91885c681df00947388f0d1ea23d2c2308e631eaa1594343854b25c22caa063c0ad00c6386c021840f0401010e0128e7100c6386c056840d1e963d3c731841107fa029476480a9005e331c664804300fe052c077816b1de5010e0128e711ea2118401a83bb0072010c6cc8f0d272e1b1439a90a106de3ae40e78890815b009473880a51d92018c70d8f51005e02b47a580c7010a4dec0a58b411b31031e0128e71015a3d2c21280a51d92018c70d8f51005e031c009803907e6366425583c32776259477940c7815a3d2c21280251ce2029476480a900c6386c7a8802f0102052c5cb86d90d4603bc779816d018e16141fb40ef804a39c47a880a51d9202a45a78f4e818f0c5c66392fa815b018c70d802f198e45d48c093e31a620c5c97d40a580c200bc0528f53084a02b2052cf4f00c6386c7a883d9004a39c428880c701de057c779819b0e061c1c866875527723a5c0c381231e96058c88f80a500c200bc04a41238a22066c383875500c20f6401783bb223e029404a40ef818e018c70d83d91e9e00b47a8851109ca00947388d0d081a103c7a58e6308c2148c43440c780c6386c1ec8f4f005a3d4428880251ce2052c68683fd081a3d2c23083bb08721d4439e92e10951018e0128e7100c6031c779406387b2018c0168f531b323d4401280ef1d9200240a593b1023d03be1a980251ce205445a0812302c63d2a031c0b31e96108c0318f51004a39c47a78009080a0544764817f02163a5c0778f53237e248426084650a1103be23e812a81770d4c2118a1b205e02ec93286bf028502ee1a98423205e43cc50d80610036003c05e80bb091614f449040e3804a39c4063c153001100b67a88f4d00c200947388d99004e00bc7a783c90a2201444d586c30d9a432c3aa93b908723a5c1fe80a5177a12ac0168094814b3d3421380ee805b00947388181030e09ec779400983de05840f78d990012038c02580251ce2031c0548ec900ba029c74b80a51e9e00b40178c6b07fa10047a6834d26ae0d040dd8f531e8606247798199049e3d5a071c0090166038c0c98d9902c24432063c0251ce200b4004816303de36649fe86c52142031c142910d042e038c0c9804b041a3d1410d91151e85083601782628327085c0178263032507be059800883830d349078bbc8347042c77940b3805e248a004cf4f1e9600241dd8f5080133d3c7a580251ce23d445e686d30dba11845cb80090165038e7a780251ce200b47a880e31e960eec2308bcd01661b4c004876e81c73d443078f4f004a39c4016802f0696068c7a6840100d2038c36b83b907920f1c3aa8d991eaa10f401f87b30a224d347a941a386963d443078f4f004a39c4016816303463d4c28880e313560ff46cc8bbd007e0f4490741a382c60d2c017812312463662091c0251ce200b49fe8c6b07fa2ef41a084ab02463b220c9cd991e1a489c7a24189804a39c40a985150311058e1dc802f210a0582095c0251ce200bc9a886e30382436c9048ef282470094738815101521b0c351812a80a700bc02989231e9e014c1a5812314363d340a78d99004a39c4013850f02c610f43cf875082c7014c7a7834b0246496c077cf57005e183c30a80ee829f0ff42008393008a386a09ac34b02460ebc2148a1b1e9a3d3c6cc80251ce2009c287802f1ea214a41e480510d9a1d5421c83fd0802069c6988e1a82473d3c6cc80251ce2009c28783b9079e01447aa86c30d921b3486587050eaa048c097c7e7005e10fc30886ef1ead048e7a8850f004a39c40918f530a524ee40c08e9682470094738818503163bcc764814d033503ae9cb89091899014e0128e711e963d3c0178f5100a63a5c05380eb1de614a45a78153029a386c764818b1a2214aa075c1a3004a014c08f81a701d6014c74b8f4b1e9e3d441dd80251ce2118450d8ad31e9a11f41ff8f531592148416540eb834e014c74b8f4b1e9e3d440128e7108c20f4c7aa868725c22c8c23e8f53085203ac30b8b3081d721b4429897f1a1a2bbc70d405380a6042c066cf4b1e9e143c0178d99272e1b343aa8c4d1e9a01842118a4280a7485c2948ef31e963d440128e7108c2048c408818f004a39c40178153029a386c7648039010234449d882ca804b033476480eb1de600947a5816300a6143c0178f4f025e04d470d8031029e309209ad371157103ae01280eb1e9503360128f4b019a03ae0888d9903de3d3a066c0cd0a52014a066c05d005e10a4056c18b01290096029802509b211b434f869b0092058c1a580ad07324e2c65483cf266e3d543f3900101c900967a8816300a6143c1a580ad004a36641e88111026a041c22e8e97069e3d3c294832309420c9c3b089fd09ea432c57b820c804b3d3c0668e1b004a)))) (q (q (q (ReplayFast.packedGroup 6 0xd02026c0d90156028416a80790d8e3d6c0268dad0222041c0668f01054e22fc4058197019e23240638141109a2f1c20d90b0818f461c12589c31ef5013605580a100f21b1c7ad804d048a3e32026c2d5015602840268105054e22fc35688d4809b013405580a105aa01e43638f5b050a03ac063867505b6048467f9186818f0b5403c86c701560a140508f5b01d638ec37386c90e4a031c15382e0818f0b5436380ab1c7633fc8c380c70f5645e410b90b1185503ae86c901b1e6e085c1568710819b02ac05082d50222041c19c82a7117d031e05582db0812461a03cc0ab05aa4884520924d2492364c0dd8047015e008406391e5145a088c045809b013e50d413080790286107c9a2887707e2174430e868714ee1df2063c0ab0142031c7c682511e8d031e1a182d5249a02ac92480a111ea22fc153818718561a9c8bc88f2815702ac16a83311482033447a8a5105aa26b44a98bb122f21a1c2db8a3d018e0cd2066d22501560cc4139830d06060b545d892d9197e46940c88121019a03ac40c40cd97624b6465f8191019a4b84a388b5e819b0b545d883310156290496c91a5024228f492680cf0192466430580cd00722a742da870c819b02847b28f0b1d660c7c7c9403980722522064c30d23ca119a055c2d517622dbc05580cd019203ae34391790b6e0164007803b11820472071c8b511da0b5c46640cd83060cd2064cffd01921aa445b40c98d522342055c2d5066a489405540a185aa033484582d527ce229406492210d8e4c2454280e305b603ac6d680ef03ea004400b801b003e070c5038313241642c482980a1230d03be0148f7b03664cec0ab871081d70b5445293e70192488436380eb267607d43e082d50022007c0e18a07053e0c4c0888339111903ae0fa809f0022005c00f825f0626281a071cf3725c21022066c43303f50326198908b1481031e5f782d508f502ce8fe93e900962eb2052c3cf22e101160228350810702441d2860c80f7018c92592a10bca0e849c440638a0e4572029c809121d010e0618b3e807317e42fb8940805f118448d4025811e062c05f8020801300bc779803907fa010c7a580091e9e00b47a684011c36264c664834b008a018c6cc83b9004a39c401380510d8a42840a58c431d9202a4064845d13ba0e6201cc0631b3200241dc80251ce2009c0218f4b1e9e01443668755079e3d547a8802f1de610e421d85111ea6061401c40439ea200241dc80251ce2018c6cc8027005a3d3423082751e9d00260318d9900123d2c15580091e9600b47a6807b008600940048e711e963d442308063023e03d40f8802d1e9a014c7a983491b32009c0178ef306d61ccc39d87310d9a0f748a693fd09563b2490c8e1a80a7010c03180a480873d3c0168f4d00123d2c0318d99077e4e5c07586c30d8a143c3988043246617247a94009804a39c40318d99004e00bc779834b001211e41d7925b1e9e10a47ab8f531ea214444d5860f0c2a400c7a240098166020c0048f4f005a3d341a580631b323d441e480c71ea61444565805320be053a063c0630106029601280a48167020c0318d991e9e0094738802707fa3d441e480510d9a1d5421c85111ea60296242811e81073d3c0318d9902aa0c9a004c063026a0294041802f1de600b40128e7119ca3bec0598e1b202a00242ab814b02a229bc5788ec88167009477d80a509b200bc7798cc71992011420a835102d600bc7798cc90cbe030c4a140a58a1e018c6cc8f4f004a39c401380a50c1e26ac7a840a5814a020c1f18f57004a02cc1a58efb22f20eb41c881a125c212fa059c063026902967a7808307c63d5c1a5802d1e9a00941d78c7319ca3bec8bc814f06ae0e449708b2125421dc458e40839e9e3d540128e7100c63664013802f1de60f2c02886cd0eaa020c74b818119c604bc2998f528107018c01280e7023d018e0598f511e9e00b47a680251ce23d2c01a834907760ffc230836b0e821ce4255876725c212a4252850f08f20bf2029c02f1de600b47a680251ce2009c07580511e961b343aa843907fa10044c98e1a805f3d3c0718e1b00a63d2c017806307fa34c40228083062e02940168f4d19920d2c0a7839509be250a031c0e31c36014c7a58045014a016c0318f4f0a2a1394012802f198e33240638e97019a3d5c124824f1e8a3d0c091921f0c1e052c21e883f033503361a58b4d07c610ac92d866d0afa02546388481140a193c0f580fd059a4bcc0de8282818f018c7a78515018e3d14077860f02463d5c06690cd0e0629a2066c0251ce2014c7a580a50199048e0718e1b005e093c7a1822704c903be0128e7100c63d3c28a843d0ea243349dc8f50818f009473880531e9602940318f4f0a2a09247ab80c7087a1d4486680cda6a211e446c40c780a63d2c7a786190c35014e05280e31c36018c7a78515005a3d340758052814b018c7a78515005a3d340128e71077202947a5803506920ffc21c87510e6e4ebc7a840a58772038c70d80631e9e14540128e71005e0f446cc80a5024a052c69840ad8806480a052c02717ae0142031c0a51eae018c7a48f53032a00940178cb70e2e063c08e40a580c609547a4407b87fe3d3a031c0e31c363d4c017805b0322287a029d1b91b31010e39f8487246500e63f3802f0c22405c7ab402d804a018c70d802d0072) (ReplayFast.packedGroup 6 0x7469e8c6280f3194c2f28069255a01cc29b91530d1209e4338864f263e2ba45b28a09010e3194a1285d92056274410591770c3a2a5c90382f3065a27e403a80a3007e00f42b1406997de01a203ac52101d901a603a80730662046481580690d12194c0d092f122b203b203ac537170a283c85487c722c2177a039c5370bca01cc03a81db269601e42d9861f21521f1c0ac407980e601d40ed85e500d2258203ac53700e601a42f28a010ac501ce2f286890a6e09cc075830d00e629041b6856316f208d4338890480e701d42d980730d12179407584cf177a056c81540758d12454c29b8be70bca22a407584cf12b215742ef80d300ea49245d8862e80e71a248a982730a6e2f9c2f288a901d6133c4ac808709ae0c3427e8521263620d403c903f013201cc35386b3150e2a6424e86c0813333a497440738d4e01ca03ac6890bca03ac26788a90a6e256426b855d207e050c858862680e733a44108b1e80df25cc2fe897080d33e14449402780ea179c269868b01d6009c03481e31a7a194c8c8838d265201bc26490051372131469a82f70c7e114c2ad82b712320332037c4d30d16009c03a85e701d601a40f1919100de34d42ad839b21b21072037c06f09a61a2c01380750bce03ac03481e323220e3484183e518760d6497a81e313b640e43e886f52712194c545406f8bce01d401380690d16134c07581e3071a420c037807318764012039c075004e179c034868b09a603ac0f1919126520e3484189b910fe13dc1d7406f8966156c640406989a61a2c1bc8137062201cc35086392075009e013838d09a6009c92c92a100ea03340138a0d254243ca013c075004e1a2c26985e701d601264b386ad005b077c49f40278bce134c345802701de03f4075900507d230ec04c835907ca012413c802d0c3e160c9c4402d89a600b42f883cf09a61a2c2f380eb004e03bc03a80fd07d2401461d8359013201248f682790b7615cc311905326e24b32024c02d09a6179c01380ef01fa1a2c075900507d230ec03a80c702220bb425583fd0be201bc929888100460e04024803f07c6101c0b3809b024601a473581051af9048e7618d89020b0f2c4074069815204b437986d500d2380c3878d6a813739bc7788ec71c2e31f4374920880df179c311807500de2ec412f406f8bce134c01685f10d16009c07780fd01d640141f48c3b00ea031c088830b11020e0432085e70c3e134c03782d50d062dba037c5e700de3cb41268f0e80df0bac2d59306805b00b407e85e709a61a2c01380ef01d640141f48c3b01321a841f28075018e044413c8985065a4d24037809b05c619bc3fd93e10ada188a016c0750bce009c07780c701fa00b4269868b01d640141f48c3b07ca0444929888100de0252016c4d30bce009c07780fd0d1603ac80283e918760264350835907ca01d406384f9032206148588985061619048e393e10c4618342d58b6f05d600b40918105100e3cb41238f1a820b04148ab4123848a3bda088c5e709a62ac2082c1e9032e259a07ec5e709a6107420b802700ea03bc063833f0136162431140ef8bce134c1f58a2b17c22a0c62e85d7054604f43248c2f098a01bc1bf40cd8bce10749a4833e818f04dc9c880998d3218e481a402781de0bd434c802707d6134c2f380cd01320d64063807507ca017c34580fd21fe04441079167216245cc08293710a15044634583eb07ca0d6441985730c1903f60778311004e0fac26985e7019a031c03a83e907ca03f404590b1041e004403f92790022134c1cb85f081fb134c2f380ef0d32009c1f580cd01320d64063807507d20f9407e41058cda19a42dd40fd80be1a2c107801122e64a9c04a85e709a6188c8b3809b0be20e5c295838681df1a2c2cf84d30bce009c1f58075019a1a8431c80991ede06a41f28cbf0dca031c1f492cd0c72402c00885e701de17c404d8ab30aea188a077c3970b5a2bf429540eb8cae479a04cc68b0132131a066c68b05f2130435086572009031e2f3802707d60fa402f84d3018e214403a802707d6134c2f383e9018e0d6410781c707ca1a2c3139389019a0e9454a8f6f0d321c2c8b940cd8392071c0088075245e134c34580cd197e142c04d8c89058217c2066c5010e164972063c68b058a0266802863723cd009e2f3920d09a601d42f380270f7e0cfc2f380270f7e134c34586a105f234cc226830d08b6510403a8bff0c7e460c17a84ab013602649f088d70b6e14ac05581a51d8a39b4776870f1b2d02ae8c286b312cd009e2f3920d0c6e48d432a86571a6604fca20807517fe0bfc269865100be179c19f8417013602640378627004e31e4105802106e216ea013c6570caa134c107801f072e0ee429582991956300463a8b95194a32cc65a8027067a0b4203ac5e709a61a2c18780c70156132c3508007019a090411c80750e2e188a066c0ab0bce134c187868b0d42464441c80c7019a08a490640cd800e18e418780f10bce08f44188075151d02ae063830f0bce134c34584c107ca0334350830f0c72001c7b79035197e01d405540cd818e0f942608061061e179c1408f6f206a32fc66180750482134c34591911072493a063c4d30992031c269868b061e179c97b84c4818f0fec41c900481570c3c2f3823d048217c410293c88143024c0468091245240641334079902a)) (q (ReplayFast.packedGroup 6 0x40468686e10911014e2258b831862417c56a805b25261a6c5f780c3073a425487c8063177a03449e9806d0caa4b840298669222241448bc81010326291c0c681c280a72dbc175805280c7112c02d93d321f230c40618063018e034c07880f480c7007c03140c7818e016c949869b08962e0c82f8c310186291c06a8a81040e03d61ce882a81ab016c84a80d108964f4c0368bef0caa02fe17586692222040202dc44b1706417c6188bef06e6016c06a84d709a211b403180f5017e073c4c7902481eb03d495c802126ae27a415840bf874a02fc06a84d100b6178c6189013177a0e8430585d2817f035426884d700b62fbc05f805d00c2023c048945d13d2142431e82b10dbd02fe618837300b60354268806308da112c5c1802101ea073c1b9844b170630c402d80d509a2018c01080f5074a11b426b85e320be263c8e5812f041202fc2e98a630dbe0f3c1f680f726f902fe809946f017d04be2f180c317d2150c4c894272025018e2f1854500c503560de805a80c7081c0e0405b828a04bc1b9844b1706030c02d801701aa282c03140d581c226fa031c063037e112c1d2905f1862016c0a28b8300da030c32a917315021a6c2f486f722b9031e58b915c80c73bec82f8c31028a04bc03680c30896195406381c3079e17a403140c79862256c90892e117de19a40dc405b98620514970812f06e60e0c1ae8bef0186112c32a884101aa3bec19989c501a24be414183a5018e016a06ac14506e60e0c06180d5185a268c07887f681ab051409783730706112c5c1905f18622fbc06186550d3611b451d8a81038e035407a83a5042a05b409c8669131e49f209cc0f5018628ec2258b8301aa417c6188bef25fe4bcc09c8a4f0f5a090493e8cc32005051609783730706112c5c1905f00da2fbc0618655036a051443392f310de06ec0c183a50c0a05b40dfc669259905160618bef00da04bc0da83730706112c5c18655028a06fc1d283a10a8e28140f34145a0be256c0e480f501a24df40a2817f039f0f4408d41c98cd230c482f895b2422030c5f7806d025e06d41b9844b170600840ea92e1037310245b782eb14923e5a0dac37307060d746188017002a023c32d92f905620e940da92e1018d06d62258655113619e44e28282818f1f9c33480c70fe61ffc3fc879b1005063601092f3285d060e7b381b5004104be5f7833518620f44930837317de060c0c8818d15d64f3c08d897b066101b66188bef0186112c344868f0c76190c323868b0d221fac49d9293110e0dcc9088149211e417c4d1812f15722a0412093e700d904be344868b242204bc0dc806d87a201b202dc01700b62b7c319864e838f030c83790950d360e1451d802083871e640088bc28383175417885d8837b030c32a92fa81af2e4c06b403f88ee00fc41441b5837a06ec4d9903c8367144c3ef41a9907a10a463b85af0f21068e50d84188333184c47841978aa6271a0c9c10902ca122a0c4c45315410206225909509f6122a03fc07f0102030c35e41878ab243bc0f14181876645c48eb417ba2e20f120b6c01b001e41244f5416b848200f462f415782ae4fca0b1c3b3003e07f20b0c1ab2249057e8b08a9d14590576447825b11c10566279868682af006c00a837714dd055600b800d03c1053e29b868914b614640d0414d89ba1d6209ec6b711e104ee35488f081d703ac4cb413797de3ff209ac3530846329c3ca412f8d162972096c3d5143104ae2ce8496824b14d432985ed26b6020c1d58b3a8247088c31341198bda189a088cbef1192170c458410584b623d207ec949007217d2077c2e9150903b65fe863d20a103ae0138a0281a714dc9d240cd89b22912043c44d20e501a603484cf010e14aa04dc82f051d020e72f855e80e73b541fc8efc80d301a4043852880d3026403485a500e501a604c80830bca034c07580cd0132020c04d80692642021c2f286530116024c0c58191031e0524477839b0c3e4e249508b1b28560cec1178223060e03bc51f80ed04fa23fa077cb6f25c20bac204872325cd03b651e8a89023503ae2d88099010601a42f280d314ca2e1c3a540cd80d202642f287af01d6169406640eb81321ebc1cd40d39e7a4062066c623170e1e5a04ccce925d5020e04d80692642179400b805f001a005400c805b0112033404180590132030c494817b147e0e4c58d91d4813301a404d9321019a33a450b85e526be02649c286228133016c2d292e10131020e03485e50b66020c30f40cd8122023c28640c7900220142fe880281374dc4043c08725d502663f387d50f7a200c3f983db0ff1021e2f285b100d21d2ca1f840702b501e62d890c880eb1a3407540738b6644ca034c5e522a601cc59c806920a601ca034c65300d2136437685370462089430e914480e74dc4034c073141e224c034853719060ed2039c07300d201d42d98a1a80eb09bc039c5370bca01a463c902b0c0618745c7855c80d314dc039806900ea01e481586f10c3a274203cc07500f2133c43f89cb0a4d01e603a806900e614dc03c8729036901e629b85e507e6472c4c592bd0276158a03ac0751126283c8794075a056454c03a89fd185d01d6815915300ea1a7c5ac40758116194c2f28069255a14dc3788087205601e40398ce90d1228fc4fc807516de0bac04c872d283a19649764099801e) (ReplayFast.packedGroup 6 0x17b42af81db004a4fac1ae81cd00be021c88886810662199c05a839b22c22fc400a9389131e3f2424f89d513e212343558b9d0e4d021e2af808721c240fc059874b0736057c8b084cd17e22e1c0a0408380f600c40c985ed00d20264271893101061a043338c58813317b46fd835b173d020e34081a716a501ee0c985ed00f62d4c340407b83264fac1598ce908da29940c0400d832617b42af81db0ca646a403d800d09ba134406340318bda00c42b8807a8063064c9f5850714ca00c41ba892f0e9500c60c985ed14ca157c01888d322c2189a018c1930062052a03dc1930ca646a403d863d0a6e1a14174800c80f7064c2f6855f27d6076c006915302da102c378405f80d22a7a012c06928d2044200ac00d03264d6c2f68653002a01ec04780930322009428092bf0292141c5b7805f25c2102417581f500123e7c04c8535010620ea04ccb87155615a47d0405f8ca61eec07f9206804b00340c9935b00f6024c047805f002a01a42f685030d1602b494e802503ba4e2432985350cce1fea03dc19300d217b404c850b085a187a012c18f01164d6c2f694290aca4d9429c82130e5605c4012405f832601a42f680c300be4a849c4809301422d0a02fc1930bda0b7a00ac193001a4d6c02f801517de0a0a02fc09901ea01a44a781930bda192c2af93eb001a017c03d90850242304c3e1407b895e02c405b811c80bf190402f9051139e0baa02fc1930c964fac32090850d0217b40c9864b0106285c17582b5265a4de44c6400d80f602f4006805f0c9602e202fc30f00d210a45ae400d8ca601a40c9935b061e003402f40ff8a6a07da02fd35b024a07da006c05f001a0064a2a812301fd03d60c28069129e03d41f781ac81ff023c048850a817b01ec04c830f032601a42f684290a162d7404786410c960a0425793eb1232301a03dc68d03264d6c2f68653017a0464a2982790f76192429c807b045a03fc0db407b83264d6c32985ed023209e405e868d28a61eec29a853900f6316208cc0bd032617b408c92a100f650a429c8c58823302f40998193023104ce0ee830f03264d6c32982230606192c9f5834b02470c0c325864113d635bc43340bd861e064c2f6819d0abe4fac09180b9017a2464320866f0696496c3128223060502f609181930bda301a05cc19326b607dc0c9935b03ea064c2f6855f02524fac346935b0ca6514c13c866f2276257497e80bd01721824424811e824717b40c9819d0abe05e4091825d0159048e0c9819d27d60dd42f680830abe0c3c09f8aed095e4bcc0998123206904fe0c9819d27d60dd40cd813f25b20eda09fc19d274a2ff42f68193010640149ad9453095e04fc0a280ac827f04fc22c419b83264fac1ba93a517fa17b4041855f061e1a349ad865325f24bfc13b89d3095e4bcc0a280bd0c9e19cc0cd82c8834f01a415980ed09c506760ce81930bda1c4a0cec535032617b49c4419b85ce02b20c9c06925e9060e9528a1c82db17b429b925104122fc425190e082d71ab409b415f8b620284241414b8b62179407090f318b20e9c5f89388828b0c3c346929900d2138a0a1c311133104e63298b56825f10b437a408981124212082c951020a228a085c08d210e13aa07bc38f10ea11c207ac42d258903ce04591190a4a29c49b140e997e60a7a064c33117620322070c3b522c627cc0468664817728f404683b4815b01a496640a992de2b12039ca4102be4882035d0d101c218fc32084710d3e449a033cb8d048101568dc816a8063179495d400f81ae31a2002c2e90d0d00068dc8e35001e0224045808d013e02747da8f8900aa019c0838001042e087c7578f330376445481c923d08ea28da000cefd1d4a3edc28d8e351a3e00040a5807315ee02ec2558fb108020014380874f033a096421e40058e7e436c1ee800500d50006610819b000200c43818fab219a22f45ee4067801e015404e8efd013e46e473c80a901e638d473c80670daa1c147da8bb91f6d02a67c48e35042e087c7578f3303760784926915e801f03a47dd80590076008c0079085237202b40a580a8815b3eac73c8fb708c238d468f80ad02163a949dc86e30e7e42849028ed502fe050c05d84ab1f62100c1a483dc815b3eac73c8fb708c238d477e80f30a26480c61080ad07fa4b8410b8fb1177a1a1c2cb8ab4815303a402c803b147a008c009800d237202a41d78fb71c6a3eec9608efd023a144c07c8c21197e21f2074c0590076004c007800d237203d421480e9107a1214960811c81eb39e471a814b01e605440c28ed50286499425b883d19ca2a32074c059007639e48428fab147a3ccc0118013001a004421483af090a4d344158ea51f6e4c4c07480a708c22e5c435800910aa1b640d883610d7502a602c803b1cf242147d591b9029603d476a81730152042c0d38fb705b23a945cb86d92196503c23c868715c103d60a58059210a00448dc8fab1c6a108c2158fb11f7a3ed452c8349179a1b3c39883df0b7e383410a82ff04aa3e7a06ac05f234a4ffa069c22b2479031e9bc8b64817f16dc2c7406d8d1a28c2029c0c30a5a014c4a18bea80c730cc84a405ba23a0902029c06d18622fbc061844b0caa417c5c1805b0c5a4a4c84a90f927a61a6c068806300a62f041ce882b134e285405f824103862ae4334866d26922aba05fc0bf18be))) (q (q (ReplayFast.packedGroup 6 0xf4c0158d5d000e34240cc8d5a8057006402783d3005e016c00c802b0d2a1a6408a810f0d2e11546ad8c49177e357a017c58b003200ac34a802f0ca6195c0f18115000e045c02792e10ca2195431388170b1a246c89483a5085601c4034912b208e03140d2803080b7006401586950d3200bc329865703c600f46908115000e016c087809728b2045c09486310c7230e4169805e80e300bc00c803d1a4206ec34a86350bb21a64329865703c6001c02d809728b24e1c04a40698056006401781170d2a1a64329865703c600f469081150d2e001c02d8d0d02ee013c31b83a5012e49842828bbd02620a72017c069009e4b8400c86510caa01c403b83d307a200bc69f407780e2013c00c83d31ab501c6034804f25c200641e8807100f6162c00386950c4e194432a846100ee2cc46528619196501ee4e484790b16001c34a862725c2194432a86571a0234e430c81a51fee07b203bc6530ca21954230854b165501c62c580070d2a189c32986511a1232d46a78d3b0c32152c5b8403180620062034c04f00320f4c02792e10056006434b86530d32194434a81151802115449e854b07a23042027c019000e1a6434a8069009e46e41204069a89e0062027c01923720064015811500d2237c97086970d32194432a817d00e2013c03b8c7517a632d40a989ef139101de97086530ca2195c8c2404f800e3004604821f009d01c646f80190ca6194432a8657130625dc1fa8367209e3042034c02b022e006202fc0190056043c328865724f900c608a8c16805700c40154051a6a2349490440338032194c32a904e8057006432986551a3200cc46f802b077a413c689402b806600ac32986510b7a347a019c01900660f4c68f4033800e33f468c8619005619445e7402b9a32001c4868d1b00320f8c1e98d1300530eec46f4027800e1a54311401980f6491c00386530d32194434a86570032008c2d68623004e0d8c8bb80691729009e00c8007174209145cc4023800e2434923401980f6491c30780070d2a243431185ad079e006469d8d091a9e032c6a38243030633ca00cc01908f201ec0039247121a0f3c34a8623004e194c34c86550cae27240198051004600ac0148bd51822078c92780711d7d0146019801908f2272403d8007248e24342d686950c46009c32986990caa195c02886c32196017c0f1924f211201dc75f8071008e2f52038c06100fa01c45de92610a0230ba03bc00718120914601405f806601ec92380070d2a188c48685ad0ca61a64328865700be060c034c2390155017e019801908f2272403d8007248e24341e7805f004e1a5c6008c27281e31448df818b0982080c2f84051959e01ea019d247000e01ec48683cf006601ec1dc80690ea243740418050806701ec0039247121a16b434a8623004e10a431a91770bb200cc8e791b280d301ec92383b90c1e01dc034807b0772491c30780071a0e442c6814077800e01da041c007005601de6808245199901a61228ccf2216334a00cc07b000e491c48683cf0b5a1a54311802708520ee432986510caa195c041807727ca00644ef802900a21b343aa8069034a01ec1dc802900a21b343aa92470c1e1a5c287852b0132021c21f8d38810f01ec1dc80510d9a1d54923860f010e442c1228cd28133333c12888471a4501a603d83b9248e183c69d8d4f2216351a02fc0270852491c00386510caa1a540c78485121a188c0418077003200740818069025e069402f4069902e211c034407ba48e237c03d8099000e1a54486862307c6510a04cc07b11be491c0038695121a188c5d983bb07c62eaa03dcbb7000e194c32a807b1a1234ec1c8947b06960ff45f6874504e232d203dd07b11bd009e013809901f601ec3e440998c621e82043d2470c1e001c6838ba10196340a041c42b1769009e03d92470106001c486858b0ca2195404380990142246c555852f0f8a243c32880871556254c6ab86610caa194448d84450cae22e400386950c4617cc486858b09da1e94495826d004e236a050c007121a195c32980870d2a188c32885bb05ba4b2a04cc6530ca21d22043c0070d2a188c486858b0ca6194430085ad11be1d243288655010e246c4bc894a810f1954353891d02562532041c6512802249203dc6970c62194432a86370a4601ec073848b034901ee03d86970a4630fc04189171829020e328865702122dbc68c407b8d2e148c03d8bbb01061d4c382808680f701ec1e480990f4e020a04ccc450d2e148c31c86510caa195c5b78d1d05d6043415c82bb240e49bc4eb407b800e194432b807b1a1631145b78d1d05d6043415c8c93067a34ba043c6550a222ca4328865725a62d845c58ba5021a04245c88b89018a2ee2041c511248e183c3298655087e10f41dc83c907760ff4a1e407b8cae1a5c29185110ca24b4c003807b17162e940868b9109220ae4a42407b8a22491c30783c90fdd00de35688e2805300a45d58037172901e604f8a5300b100a60158029195d01a63188639188d017e66b82511a55001e328800722b900c6328865716dd001e003869720a614ac409401580d24b34006c5b1256616c42838a6501c216c42f28a65002a00348588335192a03b44b780b505d227449c44025975e24da00ac5b10735003603c81930bda157c16f8dfb01061a2c329817500d201ec018800d0326) (ReplayFast.packedGroup 6 0x313a003d2eb00a6010434086670c7e015c00380190151015e0d280410d36028c05480570c5d02a697580a300821a04333869b034a014c30f842b183d028e97580410d020694333869b00a627ca02ac1e30a82015497585b703c609840518f211b2a3c8c1498f1e8147078c051834511d1028e28f851d1e7d01567758ee71b220a4c7744041a5d601042db81a480834bac26e80530d3e1a6c8f6806b00aa069400680a30d0618fc0208007072a11b49f989df025a2c9a051d2eb00a6069453280550cfe028c052800681474bac53280530d221934055408796c21adc586897d033628ca02ac4d7158a4bac029869b14ca2bfa003d2eb22264764003805501524bac341866b0cce014c05d80a280ab4bac003847308de1a448898053022a0154050867f010e02b600a8ac480ab4bac237869108e60acc1eb867f010d001e975847300a6001c34386810cce210c08a812a800f4bac03592eb015a11bc34f869b23b2444c0208053000e18f4333866b0cfe292c051900700a9028e34e83b4800f02b4237869100a6001c04c80aa800f4bac056805308e611bc3418c4f143601048ec82d517f61a7c34d8691000e2a040a280c1222609a43258a4b0ba6044c3cc8301158a188c56a89fb16c2162c145871b0f0e028c3688aa9155a04bc8d340a3890e028c094816d133502b688992eb0b6e2b12020d2eb00a6004c44380ad16960e14239803b008e010407d80bd0b6e314c1db40ada5d6221c0098053015a11cc0238041017a0ebc1d9808d14ca099a056d2eb110e135c3ec805322e1028e273812881434bac34086670255020650d807a80ff113c2288c8d0b3501ee07f80e680ef05fca0140639b023a1c0b88e8a80c309840514053a5d6014c2839095079e014c84a80610f6a069c0298b1700c219a404080f920de05142258c7f1af642549f99403021e048c77d808d00c606c44fd406180a63bec3ec405d9e4605d46ca405397de017403084d706b6014a030c05d0186085c06f844b1ac206d4060806b034e19a45f780610bd21d64532814d162e03c40fd8691028a11b400382d50212044c08a80ad1056122c5408071074e0d4c05c816503fe0bec10482690296022c55c807700f62d841458aa9155a1b445a2871a80f72aa403d807f030205d47e0808f84a23d8203fc07f02fa1ff4721407f9db638f43d48f0480f704640978fbf04a23d7a03bc5db11c21ab44884061834e01ac02e806101da034406f844b1ac219a41d581b3091601dc0b2846900f64a4a03bc44b0cd206cc24581a700d6017403080ed075632341d680d101be030c6b081b517de06341988a25015a01dc07a807f0296023c0a29261252617bc2e5823e80ff030c0458bc700fe0282047c14b028a04d2032cdbd095a3712030c1b5034e19a48d5405d80ba09840de84d70eb10176334868100c206ec02e4061837e112c6b0806b036a03040d3866917de1a4434f814509ba2c5c16a810909160594214814b03220674092830703fe2aa45b089fb00c2088484b406180ca1aac35c8ab680bb45e40d381b5089635843ac85b9252606fc06880df0cd204245f5848b075610a402e806100f6103484893f5026901860d381b500d6112c3ac85b902120eac0df8669091610a402e8c8d25260f8c2b78beb0b16078c5f7887300ee451414c81b70372385202ec05d00c2023a0dfc1b5034e45e4427811326e106f62258669216232541308759162e0514084814b091506ee08a9178837335b40ba867a836f2264446888b11123f4444e41b59fbe141c1e7862d1589069e12e844b056619a40d3929320de0dec9c081b3821245e20d8cb6b1ace05d40e241a7801a069626b8ac4811f023c09a419d8b562b12011c0230a4502be0579402833704bc0cb4195867e004c1a687b88327033401587ce81cf0514073418f8d5a23920c5c0ff028a11c20c1c35f11bd06061df88de82fb0f0c46f417b878e237a0bcc43511bd05de1e088de82eb0f2446f4171879a237a0b6c49311bd057e24c88de82a712ac286414b895614220a4c4ab20fd051e2558146804713dc011414589a2008a0a0c4cf004502ce229802280d301a4059413f832a06ca09ac50b23061422056d24f015903f62b380fc826751741f340cb923a235406588ba8263231c16b88ae825f0d9446f412b82f6237a094c6b911c9049605c83b08247044c086808082431c8415740fb87ae03ea08cc42f11bd04062c888de81ff1134011409b851243a404d40fb878a237a07ac5e304721fa411f40eda8b21fda073c4c5004503861528321135d033624788de81970a1409b881d0422111c22280230eca249a063cd8d095a36c205ec69b1679001e00389128173001c5fc40b5800e04d2059c00718c102c60038a60815b001c08040ab800e2a4a050c007046d02660038578812b001c52b4087800e0a5a041c007131101f600391a880f7001c91b4077800e45ca038c007195901a6003915880bf001c350405b800e193a027c6af009e30a4562404f8d5e4b32019c5a914b500c61ae8a12805f10c446f402b86ce237a013c0070199008e49686ad11cd00661e89170800f001c00c83d30045001e46f80270056001c32986510d2a188c019919303a634fc1dd8d50804f194c328802f004e00c40e98d5a8063009c0179192804f00ac013402f8056001c34a86230032)) (q (ReplayFast.packedGroup 6 0x7cc0b3814280c7006c045813500c2007c008801725e6014401d80e5176200d2028c52b0d3e507498d4035803e005c00880c88017022c1978147027a018404b8135011a06bc00f801b02960454087814501ce2df42bf83af246211e404780a1029a018c77f8ea71c7200d405380510306002a0a6c0291d5239f471d8f01080a0142050cf5904a63f0a047c9f101420534167815f011d05367fb8a910522127a0a5c08d003e011c1d741478182051600f808d0761050e430811902f2218a09ec007026a14ac5624061811a007c03083b081c3007c008801725e6022c00d931b0606500c10581e4810703841908a2280c3018407b813510f22b12030c0610182032c07380f70a2d0186054813500c2007c04683af090211fc029801b002203dc08d808301c90186046801f075e014c00f8011002e006c29f80e9011a2ec450280f7026a0184072811b090a14a456241379c3e25a2030c01f01d202345d88a2501ee04d403084850107448456240618916046c04180c302de0182041c08d0116020c25d805e826b06ac09a40c7805205d40638db6826b023400f812f076102ee05d88e4826305e4478412f81ee2b12050c9f1005610da002c0a1000a2f42096c0d3014104a62148127800e014c1db8b8f06a901360268fd4824b0674975412392de4baa090c25d25d504760a792ea82130aa49754107852a4baa082c28d25d503fe2ca92ea81fb0acc97540fb9fbe4baa07cd25525d503de53292ea81eb414497540f38cfe4baa078c66b25d503be33492ea81d3199c97540e78b4e4baa06fc5af25d503762d592ea81af1a0497540cb85ce4baa04fc6ad0049018e975809f0696035c9a68e89001a018c74580d91b02032c1f18e8d004a1a9473d82e725b1035e0318e8b0af639cc04f83e301ad0366975834b19da02346398bdd0b4e014c5be409f80c63a2c7438e8102fa36042bf8e73013e091473b409f9d02018c7458e8702fa36042bf8e73013e446c06bc2531d19018e06e858b01ae39dca03806281af035c06c8e810b1610ac0698bdc81bb3a0406cc1771d0d035e12b858b0c4a066474640d38a0e4baa065ce8702fa31cc74040c98286035a007c143001d004e7e282511ec500360068013007205aa05dcbef026101be5f780c8801b00340098039027604da006d2eb002600344b7823b00de239405d80cd01a2238a05dd17101a2225c7e94013a5d602ec00940c5a3d24baa009d2eb08664bac7d980131b4e05f47d2917922e1004e062801300110316975857f27b24acc0b140138026027c0624013a5d601640099179076503161228f8280bb001c18785ed0716291c07b801103ae0172060d0b325d502fe00f8080806303fc0a2846f00f600c2040d2f3040a20c203dd2eb028a03fc237837300a62d2c0d48075a7ca01ea02ec30f162100c60298845010100b60f1802d020a098402e81e3005a04141308f24804b009403a893f017e244405488bb1fee00c203ad2eb00ea23d205fd2eb017e03045ec88f114ca43cc64040bf91ea031497588f50f9a136405f813c818b179c09e40c1a5d647b4054835d01823fdc06540c1a5d60d7405488bb23da235409b84d900a6013c0b087d30712249c0ab9085103a24fc06281971146009c46e83310d8e036406080d322f50366975805315ae062c3ab8443024e051c5bb845f1db211f474840d382c2013c3e683770022016450992eb0e361e1c47a835d018a47c44a386b714ca23c2062c0530b160282018d2eb103a0a1409b803101a624741b480c501961f94335862b0d02162c2584031a5d60a14018891d06d247b40654031a5d6135c029892711ea1adc478803114ca251c8f692eb0cc214bc3e688f5050a04dc46a826b21ae228c03e85e90d8e02fc080854d213e04843c040d3a5d6135c3e688f523da235435b88f1006229944a390d7114617a405f80d1800e014c8b889fe80ff01fc4e040c9858e231201bc037123902a697582e9007101d6006813c80df2884975406b80de25d2032c0651b1d01367e784ad1db500e6a34803911d200e427f4047a2f24baa01cd2eb0152032401c831b009a1a1c2da86830c8201ac910924d061a011c069890500e901ae06486c70071013601c80c900321b1a01cd2eb019202a48bc86830d0e190433380cf003200ec198806b001a156c627832914b6449c01c804d1b5e05f47e1406ba5d645e4067803b0d06199c0648019066218ec035815901a20ca404a40d1872223dc7e08dab02ea3efa067c0bb25d500e601c80fd128d032617292ea81534bac05480bb92de2f7a054d2eb22f21a0c5fb8667065101360268f9a80e71a0c975403b80760ba4975403ba5d646e401d831501de03640e88a3d01e605ca01dd2eb00e628f402c803b01d101ce9759179013a02340458073129e054c0a0852a80e74bac04e808b00d646e45f78019066214a40398107220202a459482cf1436067c02680cd123d02a65f7801901470cc43638fc880e70274046808b17de0474081801d075d015e34392ea800b00149754019a5d60064002404183124c6a019d2eb0b5645e41da4019a5d60c341398d930d1a2fbc1749127019e0a6c00c81db2002155428c80331499006697582e90d064bac1868273224e0ba414d8bef0606037406980410032145a020c273061a0a6c5f780c900e5006631192eb0cd2) (q (ReplayFast.packedGroup 6 0x1c238863f079e035a006c00d0421000608a8000803303cc00040038002044c00180070039000e00080030182037c08b80e701ba0e442bd8019004200a412290031b4605d47c740299ebe05d46cd402782260002010c0c101be000c07383910aea00647ee857b04a63d8200cc0c101ce037c47b80038002030406f811701ce008400c86450c8e000c4f180290af602d444a80451339006605480010032008406080df01d204bc26c8bc90a461d5c06581ab017210a453f83ae803304bc00080c101be006408b80e701ba009c09d802c804300040038113003b041c238401380020074009928111e2014c06580a904c203442ba80e703c600844228bdd1c02023498b81e925b23c9c7958f1d0d4a421401640218002004c00e80d10196014c50d806d01e6001c23784770c9a044c0588124803b00040099281000e117405480fd009e037c00b83cf00f604a423b8e01022607a402a40178002001c1ea8b5a802700040038ac523f203fa006c2d500010016187931a800301340068005008e00e406780c50002007400b81110232004c2f38afe803b033c01c8047000202ec0628005004a015c039863b0c7a0074066802e803b162c071801d0b720144297802100261f14017c0d100b100867fb85e726e2136404a92cf030a06ac18c8133067e0654075401d802a04ea000c0050072033c0068025007646e4010801d002a09840008e332125000600680cf003a0054478802f0076000402b91b9008e00a4052801511e20014130862102ba3e0200ec00d019e00ec01c80050042012400e4001800a011c000804304c2501c01a4021947a05548418d3d007a002c010401d808e3cc401491711e5d0016062800517be048c0198056800b2f7c00e92d90072011c00280bb00b60054091805700fa01cc028858b000e190402c91db1a9203340158445226a1e2415388ce803b4b6401c8047000a02ec02686c7003a314c00a812300a203448b88059019a00ac7e0401d88561dac5ef401391c222ac16b88c28013001c238400580b6011c00480050246004c89a8041003a024c6298103016e476c36382451efd0076025804100260014091804d008e182c00e8123008e040c5e386c71f4209247bf404b8082011c0099135061e012c1824041808e004c89a804125b22ec4349833101aa0c22009c041009a011c02f8127076e004c01c811f1fee1fb202fc041000a004c214812318a600e402b92cf113e14a47008523105a1a6c26d811f02d2019a025c64100e5007600e83b68083015c1e9800480270104002c04d008e017c8dc804b00c2000402b85b90bda004c2958007028202f451e808b011a054c002406193ea501c03980570c7a1e8c2dc404b808e012c01c801500c6011c030800080c728f401e800b03cd01862f4862302b610b48dc8957017a1354295405f809a003401dc0470075016e02680c503f5016603788e280a323ac45982d7119501060918ac48003010c028800d02f6000406c80510086016402d800d02f6000401491b91f02286c627880900821854582816d1619016e02891b9034642140468bdc80b3010c07b8057001a029401ac02900e603c402b803325b200d2028c04d001a00ee01d812a8087010c026c0e900e5010e562812300ae012c62780428097015c091800d00f200ea021cac500ae048c021803b0019010e7dc80570246005401c91b9001a188c2f485e7030e38cc79881e90232177403540419f7200a47d6403b814a00ec01481751b4900ee7d381811b5100d621584291f52389428889368047036c4c7401782620442002c5290a461a6c00281170027027402b807313ee28f47f640058a46136c0908005008e031401c83b3003a1fb45934005807604b407980230a46050426c84db0d3e1a4434d852902420414002801521e602ac038811d076202340498c5317de07ec08681130916115c0c4801723aa0af44ca80850082012c00980c715c600d40418181103d01063638136807704b407980230a461a44090807107622fbc96c40238a46136c34d86410d22192c326852900e6043424580a9027204840fc814109b2041400a90f3076645c41da801d0ac602340498c530046032c08b90bf066a004c06380350302207c4808910806b25b47418f111c7e3b740a88884800b007c090934d0766001455380ad0a520434023400597de007c09083b1269a024c19a83b301de43cc036800b0022016429d801b00b646f40028019002e00d407281ad0235005e049889f0a46136c0204005803e04841d9853b17de43cc03680ef00b602cc1d8809308864d348e9833503f6005462981a10016004402c801b0292001403982d5002e426c0e581cd0ab607640098ac51fee2ccc4f38abd01361c743ae803b08c606042e0403b805205d44b14013809a01940be8012802f007c00d8017134e08b408485ef0086030c209805e800b2fbc005801100b2001402b40238126507403b80228017007c046800b01ee0ec2005cbef00c2051c031800d05aa006c04581350016007c008801725e601442c58097021600ec04683b1075e01a404c80d901ce02cc5d8808103c6038402481f31e7e3bac09f88e9010e2d52031c08b026a018404b810b001604f4031801b003e004400b92f300a2051c01d808d07620ebc04c80e7016603645d88081006a078c07081890092) (ReplayFast.packedGroup 4 0x2a404f8bdf01ee23b40008bdf004a0054a3240018002009400186ad0059000e012800500062f7c07d80070012002c222818e80170034356880d1fee4c92004c3690d5a23844299324800f14bc00385ff0cc609ac3d2400781f61ab40104005800a009400380d3031d001e080802b004a001c3c18028800f17fc331852f0f1a15aa002c00304d6064a001c09f114d000601b80030182000401391248003002c002800100110016002800302590016008800b0006008c029800701ae11bc443847101e219041b98c1f0122024c96c892f001e02bc98d8ccb0006035c07880930c82008c00280128023014c03a800300a61f8c02980030255002e07c8003800e000c00b80010016022423b4003800e00bc5f780a90032008c029800301ea004c076807f0022006c00f827f017e08140c6859911820074a01807a803b036c8e2801d0235000e00180f701a1000e003802f0b72000c8928ac4805f008c34680150026267c02e400b800e000401f847700164212011cbef0046009e0018027000e00cc23b40238046143c029802f090e00c2017c0a3004700bc001802309ae04a42914023805e000c0118033803a0342011c007000611dc0118126805f449454f402d97de22fa014c58b23e100864728449088a01ec471401d804e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31987 : (runProg 6 (evenMask 217) (s31987,get4 s31987 0) p31987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h23 h64 h76 h84 h96 h99 h104 h108 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u12 := (R u76 Z546 76)
  have u87 := (R u23 Z1129 23)
  have u35 := (R u99 Z1765 99)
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
  have good : Claims4 f s31987 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4704,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,(R Z5432 u96 96),Z1032,Z1032⟩,⟨Z1928,Z6114,Z1928,Z1928⟩,⟨Z2852,(R Z6928 u108 108),Z2852,Z2852⟩⟩,⟨⟨Z295,(R Z5053 u127 127),Z295,Z295⟩,⟨(R u121 Z1280 121),(R Z5594 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u99 Z2230 99),Z6310,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z7147 u104 104),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z538,(R (R Z5135 u20 20) u84 84),Z538,Z538⟩,⟨Z1490,(R Z5707 u127 127),Z1490,Z1490⟩,⟨Z2440,Z6502,Z2440,Z2440⟩,⟨Z3470,(R Z7457 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z736 71),(R Z5297 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1751,(R Z5871 u127 127),Z1751,Z1751⟩,⟨(R u99 Z2655 99),(R Z6743 u104 104),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3775,Z7689,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4932,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5462,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1976 u104 104),Z6172,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2926 u128 128),(R Z6978 u108 108),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5071 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1339,(R Z5625 u96 96),Z1339,Z1339⟩,⟨(R Z2264 u12 12),Z6354,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7248,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z5159 u20 20) u84 84),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1557,Z5754,Z1557,Z1557⟩,⟨Z2484,Z6572,Z2484,Z2484⟩,⟨Z3572,Z7516,Z3572,Z3572⟩⟩,⟨⟨Z788,Z5338,Z788,Z788⟩,⟨(R u99 Z1796 99),Z5986,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2691 u20 20),(R Z6825 u108 108),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3830,Z7740,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4978 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,Z5503,Z1128,Z1128⟩,⟨(R Z2056 u8 8),(R Z6216 u104 104),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u121 Z2957 121),Z7025,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,(R (R Z5090 u20 20) u84 84),Z440,Z440⟩,⟨Z1378,(R (R Z5649 u96 96) u127 127),Z1378,Z1378⟩,⟨Z2336,Z6402,Z2336,Z2336⟩,⟨Z3323,Z7306,Z3323,Z3323⟩⟩,⟨⟨Z646,(R (R Z5183 u20 20) u84 84),Z646,Z646⟩,⟨Z1623,Z5820,Z1623,Z1623⟩,⟨(R u121 Z2548 121),Z6626,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,(R Z7558 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z849 65),Z5371,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,Z6026,Z1832,Z1832⟩,⟨Z2735,Z6872,Z2735,Z2735⟩,⟨(R (R Z4124 u20 20) u84 84),(R Z7772 u108 108),(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5005,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R Z5541 u127 127),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2151,Z6258,Z2151,Z2151⟩,⟨(R u57 Z3032 57),Z7073,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z482 76),(R (R (R Z5116 u20 20) u84 84) u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5678,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u126 Z2394 126),Z6446,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3422,(R Z7392 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z683,(R Z5236 u96 96),Z683,Z683⟩,⟨Z1715,(R Z5849 u127 127),Z1715,Z1715⟩,⟨Z2610,Z6704,Z2610,Z2610⟩,⟨Z3725,(R Z7608 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R Z911 u84 84),Z5412,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1895 u5 5) u39 39),Z6066,(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u126 Z2806 126),Z6893,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R Z4372 u96 96),(R Z7838 u108 108),(R Z4372 u96 96),(R Z4372 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4905 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1058,(R Z5436 u96 96),Z1058,Z1058⟩,⟨(R (R Z1949 u46 46) u54 54),Z6126,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2875 u87 87) u127 127),Z6938,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5057 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5601 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u99 Z2235 99),Z6326,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7164 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5140 u20 20) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1498,Z5730,Z1498,Z1498⟩,⟨(R Z2451 u127 127),(R Z6518 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3489,(R Z7484 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),(R Z5311 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,Z5958,Z1755,Z1755⟩,⟨Z2661,Z6765,Z2661,Z2661⟩,⟨Z3782,Z7695,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4939 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R Z5472 u127 127),Z1108,Z1108⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6182,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z2945 57),Z6990,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5076 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,(R Z5632 u96 96),Z1347,Z1347⟩,⟨(R Z2268 u12 12),Z6362,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7261 u108 108),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5165 u20 20) u84 84),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1566,(R Z5773 u127 127),Z1566,Z1566⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z6584 u104 104),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3593,Z7520,Z3593,Z3593⟩⟩,⟨⟨Z799,(R Z5342 u96 96),Z799,Z799⟩,⟨(R u99 Z1803 99),Z5996,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2695,(R Z6844 u108 108),Z2695,Z2695⟩,⟨Z3840,Z7745,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4985 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R Z5508 u127 127),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u57 Z2095 57),Z6226,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),(R Z7032 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5095 u20 20) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1388,Z5653,Z1388,Z1388⟩,⟨Z2345,Z6412,Z2345,Z2345⟩,⟨Z3355,Z7322,Z3355,Z3355⟩⟩,⟨⟨Z651,(R (R Z5187 u20 20) u84 84),Z651,Z651⟩,⟨(R u1 Z1666 1),Z5829,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6664,Z2560,Z2560⟩,⟨Z3677,Z7588,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z856 65),Z5383,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,Z6036,Z1836,Z1836⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6878 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4156 u20 20) u84 84),(R Z7791 u108 108),(R (R Z4156 u20 20) u84 84),(R (R Z4156 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z5014,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1235,Z5559,Z1235,Z1235⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6274 u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),Z7081,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z5120 u20 20) u84 84) u96 96),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u76 Z1436 76),(R Z5686 u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2404,Z6460,Z2404,Z2404⟩,⟨Z3428,Z7405,Z3428,Z3428⟩⟩,⟨⟨Z689,(R Z5244 u96 96),Z689,Z689⟩,⟨Z1729,Z5854,Z1729,Z1729⟩,⟨Z2620,Z6716,Z2620,Z2620⟩,⟨Z3732,Z7634,Z3732,Z3732⟩⟩,⟨⟨Z915,(R Z5417 u127 127),Z915,Z915⟩,⟨Z1902,Z6080,Z1902,Z1902⟩,⟨(R u126 Z2813 126),Z6898,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4440 u96 96),(R Z7851 u108 108),(R Z4440 u96 96),(R Z4440 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4911 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1073 u87 87),(R Z5441 u96 96),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z1960,Z6138,Z1960,Z1960⟩,⟨Z2884,Z6950,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5063 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1317,(R Z5609 u96 96),Z1317,Z1317⟩,⟨Z2245,(R Z6334 u108 108),Z2245,Z2245⟩,⟨(R u126 Z3198 126),Z7179,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1536 126),(R Z5737 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2459,Z6536,Z2459,Z2459⟩,⟨Z3503,Z7503,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z751 71),Z5316,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1759,Z5970,Z1759,Z1759⟩,⟨Z2669,Z6779,Z2669,Z2669⟩,⟨Z3795,(R Z7708 u108 108),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4953 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1116,(R Z5487 u127 127),Z1116,Z1116⟩,⟨Z2042,Z6192,Z2042,Z2042⟩,⟨(R u121 Z2949 121),(R Z6996 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5081 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1367,(R Z5636 u96 96),Z1367,Z1367⟩,⟨(R (R Z2318 u46 46) u61 61),Z6378,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7278 u104 104),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z629,(R (R Z5173 u20 20) u84 84),Z629,Z629⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z5786,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R u57 Z2512 57),Z6592,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R Z7527 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),(R Z5348 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6008,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2703,Z6857,Z2703,Z2703⟩,⟨Z3868,Z7757,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R Z4990 u96 96) u127 127),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R Z5512 u96 96),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u121 Z2119 121),Z6238,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7058,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5099 u20 20) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1392,Z5661,Z1392,Z1392⟩,⟨(R u126 Z2380 126),Z6428,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3373,Z7353,Z3373,Z3373⟩⟩,⟨⟨Z657,(R (R (R Z5191 u20 20) u84 84) u127 127),Z657,Z657⟩,⟨(R u65 Z1695 65),(R Z5837 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6682 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3691,(R Z7593 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R Z885 u20 20),Z5397,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 Z1848 99),Z6044,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2764,Z6885,Z2764,Z2764⟩,⟨Z4196,(R Z7804 u108 108),Z4196,Z4196⟩⟩⟩,⟨⟨⟨Z287,Z5027,Z287,Z287⟩,⟨(R u121 Z1265 121),(R Z5571 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2185 u108 108),Z6288,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u121 Z3060 121),Z7097,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5124 u20 20) u84 84) u96 96),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5693,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z6476 u104 104),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3445,Z7409,Z3445,Z3445⟩⟩,⟨⟨Z696,Z5263,Z696,Z696⟩,⟨Z1739,Z5860,Z1739,Z1739⟩,⟨Z2643,Z6723,Z2643,Z2643⟩,⟨Z3739,Z7641,Z3739,Z3739⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5421,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1914,Z6092,Z1914,Z1914⟩,⟨Z2821,Z6911,Z2821,Z2821⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4916 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,Z5452,Z1077,Z1077⟩,⟨(R Z1972 u104 104),Z6158,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2897,Z6958,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5067 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1331,(R (R Z5616 u96 96) u127 127),Z1331,Z1331⟩,⟨Z2253,Z6346,Z2253,Z2253⟩,⟨(R u126 Z3206 126),(R Z7223 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5152 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1547 u96 96),Z5748,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u64 Z2471 64),(R Z6550 u104 104),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3566,Z7510,Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z5326 u127 127),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1763,Z5978,Z1763,Z1763⟩,⟨Z2677,Z6808,Z2677,Z2677⟩,⟨Z3806,(R Z7736 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4968,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1124,Z5497,Z1124,Z1124⟩,⟨(R (R Z2052 u8 8) u39 39),Z6200,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u121 Z2953 121),(R Z7004 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5086 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R (R Z5642 u96 96) u127 127),Z1373,Z1373⟩,⟨Z2326,Z6392,Z2326,Z2326⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7298,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z637,(R (R Z5178 u20 20) u84 84),Z637,Z637⟩,⟨Z1611,Z5799,Z1611,Z1611⟩,⟨(R u121 Z2541 121),(R Z6610 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3637,Z7536,Z3637,Z3637⟩⟩,⟨⟨(R u65 Z840 65),Z5353,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R Z6016 u108 108),Z1818,Z1818⟩,⟨(R Z2715 u84 84),Z6861,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨(R Z4072 u96 96),(R Z7765 u108 108),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4996,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u23 Z1191 23),(R Z5518 u96 96),(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨(R u121 Z2126 121),Z6246,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),(R Z7064 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5108 u20 20) u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1398,Z5668,Z1398,Z1398⟩,⟨(R u126 Z2388 126),(R Z6436 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3412,(R Z7366 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5209 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z5843,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,(R Z6692 u108 108),Z2599,Z2599⟩,⟨Z3710,Z7597,Z3710,Z3710⟩⟩,⟨⟨Z899,Z5406,Z899,Z899⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,⟨Z2770,Z6889,Z2770,Z2770⟩,⟨(R Z4312 u127 127),(R Z7812 u108 108),(R Z4312 u127 127),(R Z4312 u127 127)⟩⟩⟩,⟨⟨⟨Z291,(R Z5041 u127 127),Z291,Z291⟩,⟨(R u121 Z1274 121),(R Z5586 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z6302,Z2189,Z2189⟩,⟨(R u64 Z3089 64),Z7135,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z5128 u20 20) u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1481,Z5700,Z1481,Z1481⟩,⟨Z2431,Z6490,Z2431,Z2431⟩,⟨Z3454,(R Z7440 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z702,Z5292,Z702,Z702⟩,⟨Z1744,(R Z5867 u127 127),Z1744,Z1744⟩,⟨(R u99 Z2647 99),Z6732,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3754,Z7651,Z3754,Z3754⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5425,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1922,Z6106,Z1922,Z1922⟩,⟨Z2830,Z6922,Z2830,Z2830⟩,Z4644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4716,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u23 Z1038 23),(R Z5433 u96 96),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨Z1931,Z6118,Z1931,Z1931⟩,⟨Z2854,Z6932,Z2854,Z2854⟩⟩,⟨⟨Z296,Z5054,Z296,Z296⟩,⟨Z1282,(R Z5595 u96 96),Z1282,Z1282⟩,⟨(R u99 Z2232 99),Z6314,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7148 u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z5136 u20 20) u84 84),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1495,Z5715,Z1495,Z1495⟩,⟨(R Z2448 u127 127),Z6510,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3471,Z7458,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z739 71),Z5301,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1752,(R Z5872 u127 127),Z1752,Z1752⟩,⟨(R u99 Z2656 99),(R Z6744 u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3776,(R Z7692 u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z35,Z4935,Z35,Z35⟩,⟨Z1103,(R Z5463 u127 127),Z1103,Z1103⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6174,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6980,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z5072 u20 20) u84 84) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1340,(R Z5628 u96 96),Z1340,Z1340⟩,⟨(R Z2265 u12 12),Z6356,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u64 Z3220 64),(R Z7253 u108 108),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z5162 u20 20) u84 84),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u23 Z1558 23),Z5759,(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6578,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3575,(R Z7517 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u76 Z791 76),(R Z5339 u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u99 Z1797 99),Z5988,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2692 u20 20),Z6831,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3833,Z7742,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4979 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z5505 u127 127),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2083,(R Z6218 u108 108),Z2083,Z2083⟩,⟨(R u121 Z2958 121),(R (R Z7027 u104 104) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z457,(R (R Z5091 u20 20) u84 84),Z457,Z457⟩,⟨Z1379,(R Z5650 u96 96),Z1379,Z1379⟩,⟨Z2339,Z6404,Z2339,Z2339⟩,⟨Z3351,(R Z7315 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z647,(R (R Z5184 u20 20) u84 84),Z647,Z647⟩,⟨(R u64 Z1624 64),Z5821,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u121 Z2550 121),(R Z6654 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3670,Z7568,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z851 65),Z5373,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,Z6030,Z1833,Z1833⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6874 u104 104) u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4128 u20 20) u84 84),Z7775,(R (R Z4128 u20 20) u84 84),(R (R Z4128 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z247,Z5009,Z247,Z247⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5550 u127 127),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6260,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z7074,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z483,(R (R (R Z5117 u20 20) u84 84) u96 96),Z483,Z483⟩,⟨(R u76 Z1423 76),(R Z5679 u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2396,Z6448,Z2396,Z2396⟩,⟨Z3424,(R Z7393 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z684,(R Z5237 u96 96),Z684,Z684⟩,⟨Z1723,Z5850,Z1723,Z1723⟩,⟨Z2611,Z6708,Z2611,Z2611⟩,⟨Z3726,(R (R Z7623 u104 104) u108 108),Z3726,Z3726⟩⟩,⟨⟨(R Z912 u84 84),(R Z5414 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R Z1897 u5 5) u39 39),Z6068,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u126 Z2807 126),Z6895,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z4416,(R (R Z7844 u104 104) u108 108),Z4416,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4906 u20 20) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1067,(R Z5437 u96 96),Z1067,Z1067⟩,⟨Z1955,Z6130,Z1955,Z1955⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6941 u104 104),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5058 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5604 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2238 u108 108),Z6328,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7165 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5141 u20 20) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1499,(R Z5731 u127 127),Z1499,Z1499⟩,⟨(R Z2452 u127 127),Z6522,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3493,(R Z7485 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u71 Z746 71),(R Z5312 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z5962,Z1756,Z1756⟩,⟨Z2666,Z6770,Z2666,Z2666⟩,⟨Z3783,Z7696,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4945,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1109,(R Z5480 u127 127),Z1109,Z1109⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6184,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2946 57),Z6992,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5077 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,(R Z5633 u96 96),Z1349,Z1349⟩,⟨Z2295,Z6366,Z2295,Z2295⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7263,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5170 u20 20) u84 84),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u23 Z1571 23),Z5777,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),(R Z6586 u108 108),(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3595,Z7521,Z3595,Z3595⟩⟩,⟨⟨(R u76 Z802 76),(R Z5343 u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u99 Z1805 99),Z5998,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2697,Z6848,Z2697,Z2697⟩,⟨Z3854,Z7746,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4987 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5509 u96 96),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u121 Z2112 121),Z6232,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2962 121),Z7044,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z5096 u20 20) u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1389,Z5656,Z1389,Z1389⟩,⟨Z2346,Z6416,Z2346,Z2346⟩,⟨Z3357,Z7323,Z3357,Z3357⟩⟩,⟨⟨Z652,(R (R Z5188 u20 20) u84 84),Z652,Z652⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5832,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2576,Z6668,Z2576,Z2576⟩,⟨Z3679,Z7589,Z3679,Z3679⟩⟩,⟨⟨Z859,Z5388,Z859,Z859⟩,⟨Z1837,Z6038,Z1837,Z1837⟩,⟨Z2757,(R Z6879 u108 108),Z2757,Z2757⟩,⟨(R (R Z4184 u20 20) u84 84),(R Z7792 u108 108),(R (R Z4184 u20 20) u84 84),(R (R Z4184 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z5015,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u57 Z1239 57),(R Z5565 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2171,(R Z6276 u104 104),Z2171,Z2171⟩,⟨(R u121 Z3048 121),(R Z7090 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z5121 u20 20) u84 84) u96 96),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5690,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2407,Z6462,Z2407,Z2407⟩,⟨Z3430,(R Z7406 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z692,(R Z5245 u96 96),Z692,Z692⟩,⟨Z1734,Z5855,Z1734,Z1734⟩,⟨(R Z2634 u35 35),Z6717,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3733,Z7635,Z3733,Z3733⟩⟩,⟨⟨(R Z916 u84 84),(R Z5418 u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1905,(R Z6082 u104 104),Z1905,Z1905⟩,⟨(R u126 Z2815 126),Z6899,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4444 u96 96),Z7852,(R Z4444 u96 96),(R Z4444 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4912 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1074,(R (R Z5442 u96 96) u127 127),Z1074,Z1074⟩,⟨Z1968,Z6146,Z1968,Z1968⟩,⟨Z2885,(R Z6954 u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5064 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1322,(R Z5610 u96 96),Z1322,Z1322⟩,⟨Z2247,Z6338,Z2247,Z2247⟩,⟨(R u126 Z3199 126),Z7186,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5148 u20 20) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1544 126),Z5741,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2461,Z6538,Z2461,Z2461⟩,⟨Z3505,Z7504,Z3505,Z3505⟩⟩,⟨⟨Z754,Z5319,Z754,Z754⟩,⟨Z1760,Z5972,Z1760,Z1760⟩,⟨Z2671,Z6794,Z2671,Z2671⟩,⟨Z3799,(R Z7729 u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4964,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1119,Z5491,Z1119,Z1119⟩,⟨Z2044,Z6194,Z2044,Z2044⟩,⟨(R u121 Z2950 121),(R Z6997 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5082 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,(R (R Z5637 u96 96) u127 127),Z1369,Z1369⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6382 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7289 u108 108),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z631,(R (R Z5174 u20 20) u84 84),Z631,Z631⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R Z5787 u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨(R u57 Z2518 57),Z6596,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,Z7529,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z817 1),(R Z5349 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z6010 u104 104),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2704,(R Z6858 u104 104),Z2704,Z2704⟩,⟨Z3875,(R (R Z7759 u104 104) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),Z4991,(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5513 u96 96),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u121 Z2121 121),Z6240,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7059,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z472,(R (R Z5100 u20 20) u84 84),Z472,Z472⟩,⟨Z1393,Z5663,Z1393,Z1393⟩,⟨(R u126 Z2382 126),(R Z6430 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3375,(R Z7358 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z663,(R (R (R Z5192 u20 20) u84 84) u127 127),Z663,Z663⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5839,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6686 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3692,Z7594,Z3692,Z3692⟩⟩,⟨⟨(R Z887 u20 20),Z5400,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1854 99),Z6046,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2766,Z6886,Z2766,Z2766⟩,⟨Z4240,(R (R Z7808 u104 104) u108 108),Z4240,Z4240⟩⟩⟩,⟨⟨⟨Z288,(R Z5035 u127 127),Z288,Z288⟩,⟨(R u121 Z1268 121),Z5575,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2186 u108 108),Z6292,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3069 u127 127),(R Z7102 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1475,Z5695,Z1475,Z1475⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6478 u108 108),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3446,Z7413,Z3446,Z3446⟩⟩,⟨⟨Z699,Z5264,Z699,Z699⟩,⟨Z1740,(R Z5862 u127 127),Z1740,Z1740⟩,⟨Z2644,Z6725,Z2644,Z2644⟩,⟨Z3741,Z7643,Z3741,Z3741⟩⟩,⟨⟨Z958,Z5422,Z958,Z958⟩,⟨Z1919,Z6098,Z1919,Z1919⟩,⟨Z2825,(R Z6912 u104 104),Z2825,Z2825⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4919 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,Z5456,Z1079,Z1079⟩,⟨(R Z1973 u104 104),Z6162,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2908,Z6961,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5068 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1336,(R Z5618 u96 96),Z1336,Z1336⟩,⟨Z2254,Z6348,Z2254,Z2254⟩,⟨(R u126 Z3207 126),Z7225,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z5155 u20 20) u84 84),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1553,(R Z5749 u127 127),Z1553,Z1553⟩,⟨Z2472,(R Z6554 u108 108),Z2472,Z2472⟩,⟨Z3568,Z7512,Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R Z5327 u96 96),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1764,Z5980,Z1764,Z1764⟩,⟨Z2678,Z6810,Z2678,Z2678⟩,⟨Z3808,(R Z7737 u108 108),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4971,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1125,(R Z5498 u127 127),Z1125,Z1125⟩,⟨(R (R Z2053 u8 8) u39 39),Z6202,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u121 Z2954 121),(R Z7005 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R Z5645 u96 96),Z1375,Z1375⟩,⟨Z2330,Z6394,Z2330,Z2330⟩,⟨Z3317,Z7299,Z3317,Z3317⟩⟩,⟨⟨Z638,(R (R Z5180 u20 20) u84 84),Z638,Z638⟩,⟨Z1612,Z5800,Z1612,Z1612⟩,⟨(R u121 Z2542 121),(R Z6614 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,Z7540,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z843 65),Z5356,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,Z6018,Z1829,Z1829⟩,⟨(R Z2716 u84 84),Z6862,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z4080,Z7766,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4998,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1197,(R Z5519 u96 96),Z1197,Z1197⟩,⟨(R u121 Z2128 121),Z6248,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z7067,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5113 u20 20) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1401,Z5670,Z1401,Z1401⟩,⟨(R u126 Z2390 126),Z6438,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3413,(R Z7372 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5221 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5844,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2602,(R Z6694 u108 108),Z2602,Z2602⟩,⟨Z3712,(R Z7601 u108 108),Z3712,Z3712⟩⟩,⟨⟨Z908,(R Z5407 u127 127),Z908,Z908⟩,⟨Z1879,Z6056,Z1879,Z1879⟩,⟨Z2771,Z6890,Z2771,Z2771⟩,⟨(R Z4320 u96 96),(R Z7813 u108 108),(R Z4320 u96 96),(R Z4320 u96 96)⟩⟩⟩,⟨⟨⟨Z292,Z5045,Z292,Z292⟩,⟨(R u121 Z1276 121),(R Z5588 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2193,Z6304,Z2193,Z2193⟩,⟨(R u64 Z3090 64),(R Z7140 u104 104),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5129 u20 20) u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1484,Z5703,Z1484,Z1484⟩,⟨Z2432,Z6492,Z2432,Z2432⟩,⟨Z3456,Z7444,Z3456,Z3456⟩⟩,⟨⟨Z703,Z5293,Z703,Z703⟩,⟨Z1746,(R Z5868 u127 127),Z1746,Z1746⟩,⟨(R u99 Z2649 99),Z6733,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3756,(R Z7656 u108 108),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5427,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1923,Z6108,Z1923,Z1923⟩,⟨(R u23 Z2834 23),Z6923,(R u23 Z2834 23),(R u23 Z2834 23)⟩,(R Z4648 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4732 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1054,(R Z5434 u96 96),Z1054,Z1054⟩,⟨Z1937,Z6120,Z1937,Z1937⟩,⟨Z2857,Z6936,Z2857,Z2857⟩⟩,⟨⟨Z297,(R Z5055 u127 127),Z297,Z297⟩,⟨Z1288,(R Z5596 u96 96),Z1288,Z1288⟩,⟨(R u99 Z2233 99),Z6316,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R Z3121 u108 108),(R Z7158 u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1496,Z5722,Z1496,Z1496⟩,⟨Z2449,Z6512,Z2449,Z2449⟩,⟨Z3472,(R Z7463 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z740 71),(R Z5302 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1753,Z5954,Z1753,Z1753⟩,⟨(R u99 Z2658 99),Z6746,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3778,(R Z7693 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4936 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1104,Z5466,Z1104,Z1104⟩,⟨(R u71 Z2018 71),Z6176,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6983,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z387,(R (R Z5073 u20 20) u84 84),Z387,Z387⟩,⟨Z1341,(R Z5630 u96 96),Z1341,Z1341⟩,⟨(R Z2266 u12 12),Z6358,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3231,Z7255,Z3231,Z3231⟩⟩,⟨⟨Z599,(R (R Z5163 u20 20) u84 84),Z599,Z599⟩,⟨Z1560,Z5766,Z1560,Z1560⟩,⟨(R (R Z2503 u108 108) u128 128),Z6580,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3585,(R Z7518 u108 108),Z3585,Z3585⟩⟩,⟨⟨(R u76 Z795 76),(R Z5340 u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u99 Z1799 99),Z5990,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2693,Z6840,Z2693,Z2693⟩,⟨Z3835,(R Z7743 u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4983 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),Z5506,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u57 Z2086 57),Z6222,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2959 121),(R Z7029 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z459,(R (R Z5092 u20 20) u84 84),Z459,Z459⟩,⟨Z1384,(R (R Z5651 u96 96) u127 127),Z1384,Z1384⟩,⟨Z2342,Z6408,Z2342,Z2342⟩,⟨Z3352,(R Z7316 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z649,(R (R Z5185 u20 20) u84 84),Z649,Z649⟩,⟨(R u64 Z1626 64),(R Z5822 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2551 121),(R Z6656 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3674,Z7578,Z3674,Z3674⟩⟩,⟨⟨(R u65 Z853 65),Z5375,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,Z6032,Z1834,Z1834⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6875 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z4132 u20 20) u84 84),(R (R Z7787 u104 104) u108 108),(R (R Z4132 u20 20) u84 84),(R (R Z4132 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z267,Z5010,Z267,Z267⟩,⟨(R (R Z1232 u87 87) u96 96),Z5551,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6262,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),(R Z7077 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z491,(R (R (R Z5118 u20 20) u84 84) u96 96),Z491,Z491⟩,⟨Z1424,Z5680,Z1424,Z1424⟩,⟨Z2401,Z6452,Z2401,Z2401⟩,⟨Z3425,Z7402,Z3425,Z3425⟩⟩,⟨⟨Z685,(R Z5240 u96 96),Z685,Z685⟩,⟨Z1724,(R Z5851 u127 127),Z1724,Z1724⟩,⟨Z2612,Z6713,Z2612,Z2612⟩,⟨Z3727,(R Z7629 u108 108),Z3727,Z3727⟩⟩,⟨⟨(R Z913 u84 84),Z5415,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1899,Z6070,Z1899,Z1899⟩,⟨(R u126 Z2809 126),(R Z6896 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4420 u127 127),(R Z7847 u104 104),(R Z4420 u127 127),(R Z4420 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4908 u20 20) u84 84) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1070 u87 87),(R Z5439 u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1957,Z6134,Z1957,Z1957⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z6942 u108 108),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5606 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2243,(R Z6330 u104 104),Z2243,Z2243⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7166 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5142 u20 20) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 Z1533 126),Z5735,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2453 u127 127),Z6532,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3495,Z7491,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z748 71),Z5313,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,Z5966,Z1757,Z1757⟩,⟨Z2667,Z6771,Z2667,Z2667⟩,⟨Z3786,(R Z7701 u108 108),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4950,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1113,Z5483,Z1113,Z1113⟩,⟨(R u71 Z2023 71),Z6186,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),Z6993,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5078 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5634 u96 96),Z1358,Z1358⟩,⟨Z2310,Z6368,Z2310,Z2310⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7266,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z624 u5 5),(R (R (R Z5171 u20 20) u84 84) u127 127),(R Z624 u5 5),(R Z624 u5 5)⟩,⟨Z1591,Z5781,Z1591,Z1591⟩,⟨Z2507,(R Z6588 u108 108),Z2507,Z2507⟩,⟨Z3596,Z7522,Z3596,Z3596⟩⟩,⟨⟨(R Z808 u96 96),(R Z5344 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u99 Z1808 99),Z6000,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2698,(R Z6852 u108 108),Z2698,Z2698⟩,⟨Z3861,Z7747,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z141,(R Z4988 u96 96),Z141,Z141⟩,⟨(R u23 (R u7 Z1143 7) 23),(R Z5510 u96 96),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u121 Z2115 121),Z6234,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),(R Z7049 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5097 u20 20) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1390,Z5657,Z1390,Z1390⟩,⟨Z2347,Z6418,Z2347,Z2347⟩,⟨Z3359,Z7334,Z3359,Z3359⟩⟩,⟨⟨Z653,(R (R (R Z5189 u20 20) u84 84) u127 127),Z653,Z653⟩,⟨(R u65 Z1692 65),(R Z5834 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6672,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3689,Z7591,Z3689,Z3689⟩⟩,⟨⟨Z864,Z5390,Z864,Z864⟩,⟨Z1838,Z6040,Z1838,Z1838⟩,⟨Z2758,(R Z6880 u108 108),Z2758,Z2758⟩,⟨(R (R (R Z4188 u20 20) u84 84) u127 127),(R Z7793 u108 108),(R (R (R Z4188 u20 20) u84 84) u127 127),(R (R (R Z4188 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),Z5019,(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u57 Z1242 57),Z5566,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2180,(R Z6278 u108 108),Z2180,Z2180⟩,⟨(R u121 Z3058 121),(R Z7091 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R (R Z5122 u20 20) u84 84) u96 96),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1447,Z5691,Z1447,Z1447⟩,⟨Z2413,Z6472,Z2413,Z2413⟩,⟨Z3441,(R Z7407 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z693,(R (R Z5246 u96 96) u127 127),Z693,Z693⟩,⟨Z1735,Z5858,Z1735,Z1735⟩,⟨Z2640,Z6719,Z2640,Z2640⟩,⟨Z3737,(R Z7638 u104 104),Z3737,Z3737⟩⟩,⟨⟨Z917,Z5419,Z917,Z917⟩,⟨Z1908,(R Z6086 u108 108),Z1908,Z1908⟩,⟨(R u126 Z2816 126),Z6900,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4464 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4914 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1075 u87 87),Z5444,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1969,(R Z6150 u104 104),Z1969,Z1969⟩,⟨Z2888,(R Z6955 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R Z5065 u20 20) u84 84),(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1325,(R Z5614 u96 96),Z1325,Z1325⟩,⟨Z2248,Z6340,Z2248,Z2248⟩,⟨(R u126 Z3204 126),Z7200,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5150 u20 20) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1545 126),Z5745,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2463,Z6546,Z2463,Z2463⟩,⟨Z3531,(R Z7507 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z758,Z5320,Z758,Z758⟩,⟨Z1761,Z5974,Z1761,Z1761⟩,⟨Z2672,Z6795,Z2672,Z2672⟩,⟨Z3801,Z7733,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4965 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1121,Z5492,Z1121,Z1121⟩,⟨Z2047,Z6196,Z2047,Z2047⟩,⟨(R u121 Z2951 121),Z6999,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5083 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,(R Z5640 u96 96),Z1370,Z1370⟩,⟨Z2323,(R Z6386 u108 108),Z2323,Z2323⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7293,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z632,(R (R Z5176 u20 20) u84 84),Z632,Z632⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R Z5788 u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2535 121),Z6600,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7534 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z819 1),(R Z5350 u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z6012 u104 104),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2706,(R Z6859 u108 108),Z2706,Z2706⟩,⟨Z3881,(R Z7761 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4992,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R Z5514 u96 96),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R u121 Z2123 121),Z6242,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7060,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z476,(R (R (R Z5101 u20 20) u84 84) u127 127),Z476,Z476⟩,⟨Z1394,Z5665,Z1394,Z1394⟩,⟨(R u126 Z2384 126),(R Z6432 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3376,Z7360,Z3376,Z3376⟩⟩,⟨⟨(R Z673 u30 30),Z5206,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5840,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2590,(R Z6688 u104 104),Z2590,Z2590⟩,⟨Z3696,Z7595,Z3696,Z3696⟩⟩,⟨⟨Z895,Z5401,Z895,Z895⟩,⟨Z1860,Z6050,Z1860,Z1860⟩,⟨Z2767,Z6887,Z2767,Z2767⟩,⟨Z4248,(R Z7809 u104 104),Z4248,Z4248⟩⟩⟩,⟨⟨⟨Z289,Z5039,Z289,Z289⟩,⟨(R u121 Z1270 121),(R Z5576 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,Z6294,Z2187,Z2187⟩,⟨Z3071,(R Z7114 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z523 76),(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1478,Z5696,Z1478,Z1478⟩,⟨Z2428,Z6484,Z2428,Z2428⟩,⟨Z3449,(R Z7430 u108 108),Z3449,Z3449⟩⟩,⟨⟨Z700,(R Z5267 u127 127),Z700,Z700⟩,⟨Z1741,Z5864,Z1741,Z1741⟩,⟨(R u99 Z2645 99),(R Z6726 u104 104),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3750,(R Z7648 u108 108),Z3750,Z3750⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5423,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1920,Z6100,Z1920,Z1920⟩,⟨Z2826,Z6915,Z2826,Z2826⟩,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,Z5457,Z1082,Z1082⟩,⟨(R Z1974 u104 104),Z6164,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2911,Z6972,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5069 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1337,(R Z5623 u96 96),Z1337,Z1337⟩,⟨Z2256,Z6350,Z2256,Z2256⟩,⟨(R u126 Z3208 126),(R Z7234 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R (R Z5156 u20 20) u84 84) u127 127),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1554,Z5750,Z1554,Z1554⟩,⟨(R u64 Z2473 64),Z6558,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3569,Z7513,Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),Z5333,(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨(R u99 Z1793 99),Z5982,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2680,Z6818,Z2680,Z2680⟩,⟨Z3809,Z7738,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4973,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1126,Z5499,Z1126,Z1126⟩,⟨(R (R Z2054 u8 8) u39 39),Z6212,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u121 Z2955 121),(R Z7011 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5088 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,(R Z5647 u96 96),Z1376,Z1376⟩,⟨Z2332,Z6398,Z2332,Z2332⟩,⟨Z3318,(R Z7302 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z641,(R (R Z5181 u20 20) u84 84),Z641,Z641⟩,⟨Z1614,(R Z5801 u127 127),Z1614,Z1614⟩,⟨(R u121 Z2544 121),Z6620,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3661,Z7554,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z845 65),Z5357,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,Z6020,Z1830,Z1830⟩,⟨(R Z2718 u84 84),(R Z6869 u104 104),(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z4116,Z7768,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5000,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1224,(R (R Z5520 u96 96) u127 127),Z1224,Z1224⟩,⟨Z2136,Z6252,Z2136,Z2136⟩,⟨(R u57 Z3029 57),Z7068,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z480 76),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1407,Z5672,Z1407,Z1407⟩,⟨(R u126 Z2391 126),Z6440,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3415,(R Z7373 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z679,(R Z5222 u96 96),Z679,Z679⟩,⟨Z1712,(R Z5846 u127 127),Z1712,Z1712⟩,⟨Z2607,(R Z6698 u108 108),Z2607,Z2607⟩,⟨Z3713,Z7603,Z3713,Z3713⟩⟩,⟨⟨Z909,Z5408,Z909,Z909⟩,⟨(R (R Z1893 u5 5) u39 39),Z6060,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u126 Z2800 126),Z6891,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z4364,(R Z7814 u108 108),Z4364,Z4364⟩⟩⟩,⟨⟨⟨Z293,(R Z5046 u127 127),Z293,Z293⟩,⟨(R u121 Z1277 121),(R Z5589 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z6306,Z2196,Z2196⟩,⟨Z3091,(R Z7141 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z532,(R (R Z5131 u20 20) u84 84),Z532,Z532⟩,⟨Z1485,(R Z5704 u127 127),Z1485,Z1485⟩,⟨Z2434,Z6494,Z2434,Z2434⟩,⟨Z3458,Z7451,Z3458,Z3458⟩⟩,⟨⟨Z704,Z5295,Z704,Z704⟩,⟨Z1749,Z5869,Z1749,Z1749⟩,⟨(R u99 Z2651 99),Z6734,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3757,(R Z7683 u108 108),Z3757,Z3757⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5429,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1924,Z6110,Z1924,Z1924⟩,⟨Z2836,Z6924,Z2836,Z2836⟩,Z4668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4904 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1056,(R Z5435 u96 96),Z1056,Z1056⟩,⟨(R (R Z1945 u46 46) u54 54),Z6122,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2863,Z6937,Z2863,Z2863⟩⟩,⟨⟨Z298,(R Z5056 u127 127),Z298,Z298⟩,⟨Z1302,(R (R Z5597 u96 96) u127 127),Z1302,Z1302⟩,⟨Z2234,Z6318,Z2234,Z2234⟩,⟨(R (R Z3123 u108 108) u128 128),(R (R Z7163 u104 104) u108 108),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5138 u20 20) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1497,Z5725,Z1497,Z1497⟩,⟨(R Z2450 u127 127),(R Z6514 u104 104),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3475,(R Z7483 u108 108),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z742 71),(R Z5309 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1754,Z5956,Z1754,Z1754⟩,⟨(R u99 Z2659 99),Z6764,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3780,Z7694,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4937,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,Z5471,Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z6178,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2930 u104 104) u128 128),(R Z6988 u108 108),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5075 u20 20) u84 84) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1346,(R (R Z5631 u96 96) u127 127),Z1346,Z1346⟩,⟨(R Z2267 u12 12),Z6360,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7260 u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z609,(R (R (R Z5164 u20 20) u84 84) u127 127),Z609,Z609⟩,⟨(R u23 Z1564 23),Z5772,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6582 u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3589,Z7519,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z797 76),(R Z5341 u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u99 Z1802 99),Z5994,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2694,(R Z6843 u104 104),Z2694,Z2694⟩,⟨Z3837,(R Z7744 u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4984 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R Z5507 u127 127),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u57 Z2089 57),Z6224,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2960 121),(R Z7031 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5093 u20 20) u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1385,(R (R Z5652 u96 96) u127 127),Z1385,Z1385⟩,⟨Z2344,Z6410,Z2344,Z2344⟩,⟨Z3353,Z7318,Z3353,Z3353⟩⟩,⟨⟨Z650,(R (R (R Z5186 u20 20) u84 84) u127 127),Z650,Z650⟩,⟨Z1659,Z5826,Z1659,Z1659⟩,⟨Z2556,(R Z6658 u108 108),Z2556,Z2556⟩,⟨Z3675,(R Z7584 u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z854 65),Z5380,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1835,Z6034,Z1835,Z1835⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6876 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R (R Z4140 u20 20) u84 84) u96 96),(R Z7788 u104 104),(R (R (R Z4140 u20 20) u84 84) u96 96),(R (R (R Z4140 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z5012,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R Z5558 u127 127),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6272,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z7078 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,(R (R (R Z5119 u20 20) u84 84) u96 96),Z493,Z493⟩,⟨(R u76 Z1430 76),Z5685,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2402,Z6454,Z2402,Z2402⟩,⟨Z3427,Z7403,Z3427,Z3427⟩⟩,⟨⟨Z686,(R Z5243 u96 96),Z686,Z686⟩,⟨Z1726,(R Z5852 u127 127),Z1726,Z1726⟩,⟨Z2613,Z6715,Z2613,Z2613⟩,⟨Z3729,Z7633,Z3729,Z3729⟩⟩,⟨⟨(R Z914 u84 84),(R Z5416 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1900,Z6078,Z1900,Z1900⟩,⟨(R u126 Z2812 126),(R Z6897 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4432 u96 96),(R Z7849 u108 108),(R Z4432 u96 96),(R Z4432 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4909 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1072 u87 87),(R Z5440 u96 96),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z1959,Z6136,Z1959,Z1959⟩,⟨Z2878,Z6949,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5062 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5607 u96 96) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2244,(R Z6332 u104 104),Z2244,Z2244⟩,⟨(R u126 Z3197 126),(R Z7169 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5146 u20 20) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1535 126),Z5736,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z6534,Z2454,Z2454⟩,⟨Z3498,Z7502,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z749 71),(R Z5314 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,Z5968,Z1758,Z1758⟩,⟨Z2668,(R Z6774 u104 104),Z2668,Z2668⟩,⟨Z3792,(R Z7707 u104 104),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4952,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,Z5486,Z1114,Z1114⟩,⟨Z2041,Z6188,Z2041,Z2041⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6995,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5079 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1364,(R Z5635 u96 96),Z1364,Z1364⟩,⟨(R (R Z2316 u46 46) u61 61),Z6370,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7267 u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z5172 u20 20) u84 84),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5784,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u57 Z2509 57),Z6590,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z7523,Z3613,Z3613⟩⟩,⟨⟨Z811,(R Z5345 u96 96),Z811,Z811⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6006,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2700,Z6855,Z2700,Z2700⟩,⟨Z3866,(R Z7754 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R Z4989 u96 96),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R Z5511 u96 96),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u121 Z2117 121),Z6236,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2964 121),Z7054,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z5098 u20 20) u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1391,Z5660,Z1391,Z1391⟩,⟨(R u126 Z2377 126),Z6426,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,Z7344,Z3372,Z3372⟩⟩,⟨⟨Z654,(R (R Z5190 u20 20) u84 84),Z654,Z654⟩,⟨(R u65 Z1694 65),(R Z5836 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z6674 u104 104) u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3690,(R Z7592 u104 104),Z3690,Z3690⟩⟩,⟨⟨Z882,Z5395,Z882,Z882⟩,⟨(R u99 Z1847 99),Z6042,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2761,Z6884,Z2761,Z2761⟩,⟨Z4192,(R Z7803 u104 104),Z4192,Z4192⟩⟩⟩,⟨⟨⟨Z286,Z5022,Z286,Z286⟩,⟨(R u57 Z1248 57),Z5570,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2183 u108 108),Z6284,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u121 Z3059 121),Z7093,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z5123 u20 20) u84 84) u96 96),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1461,(R Z5692 u127 127),Z1461,Z1461⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z6474 u104 104),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3443,Z7408,Z3443,Z3443⟩⟩,⟨⟨Z695,Z5261,Z695,Z695⟩,⟨Z1738,(R Z5859 u127 127),Z1738,Z1738⟩,⟨(R u99 Z2642 99),Z6720,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3738,(R Z7639 u108 108),Z3738,Z3738⟩⟩,⟨⟨(R u23 Z935 23),Z5420,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1911,Z6090,Z1911,Z1911⟩,⟨(R u126 Z2818 126),Z6909,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4468 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4915 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z5447,Z1076,Z1076⟩,⟨(R Z1971 u104 104),(R Z6154 u108 108),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u64 Z2895 64),Z6957,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5066 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1328,(R Z5615 u96 96),Z1328,Z1328⟩,⟨Z2250,Z6342,Z2250,Z2250⟩,⟨(R u126 Z3205 126),Z7217,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5151 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1546 126),(R Z5746 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u64 Z2464 64),Z6548,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3563,(R Z7508 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z774,Z5324,Z774,Z774⟩,⟨Z1762,Z5976,Z1762,Z1762⟩,⟨Z2674,(R Z6802 u108 108),Z2674,Z2674⟩,⟨Z3805,Z7735,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4966 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1123,(R Z5493 u127 127),Z1123,Z1123⟩,⟨(R Z2051 u39 39),Z6198,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u121 Z2952 121),Z7000,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5085 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R Z5641 u96 96),Z1372,Z1372⟩,⟨Z2325,Z6390,Z2325,Z2325⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7297,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z635,(R (R (R Z5177 u20 20) u84 84) u127 127),Z635,Z635⟩,⟨(R (R Z1605 u87 87) u127 127),Z5793,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u121 Z2538 121),Z6606,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3635,(R Z7535 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5351 u96 96) u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z6014 u108 108),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2709,Z6860,Z2709,Z2709⟩,⟨(R (R Z4052 u20 20) u84 84),(R Z7764 u108 108),(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4995,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1182,(R Z5515 u96 96),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z6244,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7063 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5102 u20 20) u84 84) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1395,Z5666,Z1395,Z1395⟩,⟨(R u126 Z2386 126),(R Z6434 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3380,(R Z7365 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5208,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5842 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2598,(R Z6690 u108 108),Z2598,Z2598⟩,⟨Z3707,Z7596,Z3707,Z3707⟩⟩,⟨⟨Z897,(R Z5402 u127 127),Z897,Z897⟩,⟨(R (R Z1870 u104 104) u108 108),Z6052,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2769,Z6888,Z2769,Z2769⟩,⟨Z4308,(R Z7810 u104 104),Z4308,Z4308⟩⟩⟩,⟨⟨⟨Z290,Z5040,Z290,Z290⟩,⟨(R u121 Z1271 121),(R Z5583 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2188 u108 108),Z6300,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u64 Z3088 64),(R Z7123 u104 104),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5127 u20 20) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1479,Z5699,Z1479,Z1479⟩,⟨Z2429,Z6486,Z2429,Z2429⟩,⟨Z3451,Z7434,Z3451,Z3451⟩⟩,⟨⟨Z701,Z5275,Z701,Z701⟩,⟨Z1743,Z5866,Z1743,Z1743⟩,⟨Z2646,Z6729,Z2646,Z2646⟩,⟨Z3753,Z7650,Z3753,Z3753⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5424,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1921,Z6102,Z1921,Z1921⟩,⟨Z2827,Z6918,Z2827,Z2827⟩,(R Z4588 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4930,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z5459,Z1088,Z1088⟩,⟨Z1975,Z6166,Z1975,Z1975⟩,⟨(R (R Z2925 u104 104) u128 128),Z6973,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5070 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1338,(R (R Z5624 u96 96) u127 127),Z1338,Z1338⟩,⟨Z2259,Z6352,Z2259,Z2259⟩,⟨(R u126 Z3209 126),(R Z7244 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R Z5158 u20 20) u84 84),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u23 Z1555 23),(R Z5752 u127 127),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R u64 Z2474 64),Z6562,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3570,Z7514,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z785 76),Z5336,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u99 Z1794 99),Z5984,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2683,Z6821,Z2683,Z2683⟩,⟨Z3823,Z7739,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4975,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,Z5500,Z1127,Z1127⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6214 u104 104),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u121 Z2956 121),(R Z7012 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,(R (R (R Z5089 u20 20) u84 84) u96 96),Z436,Z436⟩,⟨Z1377,(R Z5648 u96 96),Z1377,Z1377⟩,⟨Z2334,Z6400,Z2334,Z2334⟩,⟨Z3320,(R Z7303 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z644,(R (R (R Z5182 u20 20) u84 84) u127 127),Z644,Z644⟩,⟨(R u64 Z1616 64),(R Z5815 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2547 121),Z6622,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,(R (R Z7557 u104 104) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),Z5361,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,Z6022,Z1831,Z1831⟩,⟨Z2719,(R Z6870 u108 108),Z2719,Z2719⟩,⟨(R Z4120 u127 127),(R Z7771 u104 104),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5002,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5534,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2140,Z6254,Z2140,Z2140⟩,⟨(R u57 Z3030 57),Z7072,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5115 u20 20) u84 84) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5673,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u126 Z2393 126),Z6444,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3417,(R Z7390 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z680,(R Z5234 u127 127),Z680,Z680⟩,⟨Z1713,Z5848,Z1713,Z1713⟩,⟨Z2608,Z6702,Z2608,Z2608⟩,⟨Z3715,(R Z7607 u104 104),Z3715,Z3715⟩⟩,⟨⟨Z910,Z5409,Z910,Z910⟩,⟨(R (R Z1894 u5 5) u39 39),Z6062,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u126 Z2803 126),Z6892,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z4368 u127 127),(R Z7837 u108 108),(R Z4368 u127 127),(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨Z294,Z5052,Z294,Z294⟩,⟨(R u121 Z1279 121),(R Z5591 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u99 Z2226 99),Z6308,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3106,Z7146,Z3106,Z3106⟩⟩,⟨⟨Z535,(R (R Z5132 u20 20) u84 84),Z535,Z535⟩,⟨Z1487,Z5705,Z1487,Z1487⟩,⟨Z2438,Z6500,Z2438,Z2438⟩,⟨Z3469,(R Z7456 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z733 71),Z5296,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1750,(R Z5870 u127 127),Z1750,Z1750⟩,⟨Z2652,Z6739,Z2652,Z2652⟩,⟨Z3763,Z7688,Z3763,Z3763⟩⟩,⟨⟨Z1023,(R Z5430 u127 127),Z1023,Z1023⟩,⟨Z1925,Z6112,Z1925,Z1925⟩,⟨(R u23 Z2843 23),(R Z6927 u104 104),(R u23 Z2843 23),(R u23 Z2843 23)⟩,Z4688⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31987 ok31987)
