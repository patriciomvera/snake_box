import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s13269 : Store4 := (node (node (node (node (node (lf 286727) (lf 105015642742935) (lf 2023651) (lf 131949449314368)) (node (lf 1695919) (lf 8412670172895966150788) (lf 3473717) (lf 738667310608580620)) (node (lf 85232590957989897410068490) (lf 135254830145686) (lf 9329164408) (lf 122055857782806)) (node (lf 57728185999369) (lf 135805726941351) (lf 1080962874132135988) (lf 828759094365454384))) (node (node (lf 4630618117) (lf 35737953542185) (lf 66527500640313) (lf 1008922872817385556)) (node (lf 1812111379) (lf 58829979623499) (lf 3342673) (lf 693635711844433940)) (node (lf 4228128799) (lf 122610245001371) (lf 1053941275965161512) (lf 999883785980166170)) (node (lf 7449468971) (lf 62129454227497) (lf 100063611715638) (lf 8781695110963702595632))) (node (node (lf 1122313) (lf 96111964126363120197550110) (lf 3383707) (lf 1035951068054077536)) (node (lf 14295408787) (lf 7449747535) (lf 3342703) (lf 7010456384819777716246)) (node (lf 10625756950164884652048) (lf 1843297) (lf 128649974513704) (lf 8781442900588476366880)) (node (lf 131953275011216) (lf 1925293) (lf 1008916274136809536) (lf 127556100358206))) (node (node (lf 81000834017453136398098442) (lf 1613893) (lf 3195163) (lf 128651317149802)) (node (lf 7896026205551422750854) (lf 14430134467) (lf 774704907143184412) (lf 792716003695263766)) (node (lf 810742502000967812) (lf 57731139018789) (lf 810742495222071340) (lf 1071944679627030560)) (node (lf 1387139475112755220) (lf 132507192058031) (lf 117656200593472) (lf 720976)))) (node (node (node (lf 1204357) (lf 9076653869361651925158) (lf 1859763) (lf 8265096218100487585864)) (node (lf 3288473613) (lf 44535120437257) (lf 3309887) (lf 96766418878476)) (node (lf 8043618172539944263818) (lf 53332287348809) (lf 819740898383806492) (lf 999881586957221910)) (node (lf 1417261) (lf 1108013067185963174) (lf 1053941276905127988) (lf 8191210149419573297200))) (node (node (lf 11074084997) (lf 12416639157) (lf 1040505) (lf 981902374564741206)) (node (lf 14161191059) (lf 8634058124478226456714) (lf 3359067) (lf 7010555462912068419604)) (node (lf 6375596059) (lf 999919527894007962) (lf 963870381587218472) (lf 111061009776666)) (node (lf 16040452263) (lf 66528037642281) (lf 1026920778652483638) (lf 107764488110136))) (node (node (lf 1138699) (lf 105015575691422) (lf 3260685) (lf 123153759010912)) (node (lf 12147925125) (lf 16040845519) (lf 3506547) (lf 7010483406417541988374)) (node (lf 1008894837821505680) (lf 53332287299617) (lf 112158239719464) (lf 855771896036704288)) (node (lf 3959873587) (lf 1876173) (lf 963882476215304256) (lf 1044939574134571070))) (node (node (lf 7527046286980976582794) (lf 112713432342723) (lf 3244321) (lf 675614716802023432)) (node (lf 10805764233) (lf 48933972254741) (lf 9329115176) (lf 828744800714293270)) (node (lf 8412526040113556504708) (lf 1603338648727093284) (lf 1026915279751872556) (lf 101166210285606)) (node (lf 101167217918116) (lf 1076488969238724782) (lf 1080987063388209216) (lf 15570108504)))) (node (node (node (lf 1204363) (lf 9076653868811560468630) (lf 8121147495) (lf 1008916275747618888)) (node (lf 5436219409) (lf 57729796874249) (lf 3244363) (lf 127552744914956)) (node (lf 18143888236565) (lf 66526963769429) (lf 1026906483658850332) (lf 1071939182068957206)) (node (lf 97318390243469) (lf 62129454243941) (lf 8264979114614571089974) (lf 11811881008))) (node (node (lf 13221601413) (lf 12752216242) (lf 991345) (lf 1080981566769725526)) (node (lf 14161240211) (lf 44535388921925) (lf 3375461) (lf 107762072190996)) (node (lf 14966595743) (lf 69825364451415) (lf 100064014286888) (lf 127553684439066)) (node (lf 62126769446953) (lf 132506789388489) (lf 1026922976333267002) (lf 130854232637496))) (node (node (lf 614411) (lf 35738356162593) (lf 3326223) (lf 1080989262948466788)) (node (lf 7822230220957683957892) (lf 5839167571) (lf 3473785) (lf 8191075027137100775446)) (node (lf 1351717) (lf 1843360) (lf 125352782102568) (lf 10738073632)) (node (lf 12148170899) (lf 62129856929895) (lf 1026937269984591936) (lf 13153992772))) (node (node (lf 1187979) (lf 125907840344261) (lf 3408169) (lf 7231799293808627335180)) (node (lf 12416360585) (lf 117112149942421) (lf 131948912050187) (lf 855766397941694486)) (node (lf 127005875364007) (lf 128108474179749) (lf 94566456688684) (lf 655402)) (node (lf 1499191) (lf 62129454063665) (lf 125352379449408) (lf 111056580640842)))) (node (node (node (lf 1597587) (lf 66524279136309) (lf 7986798647) (lf 8855401042256591503444)) (node (lf 11879456905) (lf 127556839309448) (lf 3211601) (lf 6493929535256949604372)) (node (lf 1279039888305586188) (lf 52232909840411) (lf 94566053412904) (lf 8191075029336124031002)) (node (lf 3288719403) (lf 66528037642343) (lf 963870381587300406) (lf 96762929479728))) (node (node (lf 188423) (lf 35738356244535) (lf 925761) (lf 1080983765792981082)) (node (lf 10182836931262867980292) (lf 1495237412451287052) (lf 3539301) (lf 130851816718356)) (node (lf 14966579351) (lf 8265145767599913156766) (lf 116553870213160) (lf 96767761055776)) (node (lf 97318457409680) (lf 61030076604459) (lf 8855401027962940342330) (lf 8781650079365475319864))) (node (node (lf 42334217805837) (lf 14161584323) (lf 3211543) (lf 1080990362460094566)) (node (lf 10256777044239291965446) (lf 14698586323) (lf 3416479) (lf 1071939182068580374)) (node (lf 99517413499043) (lf 15504007363) (lf 128650914381864) (lf 130852622024736)) (node (lf 1482805) (lf 110620845065368920025317422) (lf 1008923970718318656) (lf 13556645962))) (node (node (lf 1302667) (lf 125908377247941) (lf 3260721) (lf 693631311247785996)) (node (lf 101165808402580) (lf 14295793812) (lf 9329164352) (lf 107762206408726)) (node (lf 1035927981531652230) (lf 128108608643239) (lf 918833285130879028) (lf 5906235434)) (node (lf 105015777091751) (lf 811091) (lf 126452293746752) (lf 105015777091751))))) (node (node (node (node (lf 155659) (lf 135802505322663) (lf 2023635) (lf 131949851967552)) (node (lf 7600842271574581133446) (lf 1646665) (lf 3506485) (lf 8560027917512914272268)) (node (lf 120407060603027) (lf 53332287348821) (lf 85769960357916) (lf 127553416003606)) (node (lf 89464347826474012186542088) (lf 1108016365787996386) (lf 98964100087860) (lf 8781478938181588418608))) (node (node (lf 4630683653) (lf 66524816023605) (lf 13872496543862660726840) (lf 1080980466855444564)) (node (lf 1812127763) (lf 99740291179273090748661770) (lf 3391829) (lf 87970862596116)) (node (lf 6375612447) (lf 122060489244874) (lf 98964099989544) (lf 96767358402586)) (node (lf 11879702695) (lf 66527500738633) (lf 100064014368822) (lf 855785089639366712))) (node (node (lf 13490004101) (lf 96114251527134608588390430) (lf 3178765) (lf 8855491120846208843872)) (node (lf 10537312389) (lf 7449731147) (lf 3482023) (lf 693636811356061718)) (node (lf 10625756967207516225552) (lf 53332690018385) (lf 131948912050216) (lf 828750298272432160)) (node (lf 1466419) (lf 1974501) (lf 1026930672914726976) (lf 130854635290686))) (node (node (lf 6346382602072256233604) (lf 55530505183301) (lf 3490077) (lf 131949852033136)) (node (lf 10805764245) (lf 14430134419) (lf 98965375057960) (lf 8191147084731138834454)) (node (lf 1026919682631049378) (lf 1603338648727339076) (lf 918828887084367916) (lf 999887084515426336)) (node (lf 101716973740197) (lf 1080995317913796814) (lf 119854821228608) (lf 14898937936)))) (node (node (node (lf 1335429) (lf 9076653869361651925142) (lf 1728691) (lf 954873080219074632)) (node (lf 5435957261) (lf 57730333745221) (lf 3350935) (lf 107761535320076)) (node (lf 8043618171440365453450) (lf 66526963769431) (lf 819740902544556060) (lf 1044917583902015510)) (node (lf 26941055131661) (lf 1108016365787996326) (lf 1080962874669400116) (lf 107763951239216))) (node (node (lf 13221568645) (lf 12416630964) (lf 1040497) (lf 8855446079352376918102)) (node (lf 10403111059) (lf 8634058123378647646346) (lf 3473755) (lf 96766955749396)) (node (lf 4228112407) (lf 1826911) (lf 1008906378532012072) (lf 10335420442)) (node (lf 35737416605737) (lf 66527500509225) (lf 1026920779055136822) (lf 12348686392))) (node (node (lf 106507) (lf 35738356228145) (lf 3162383) (lf 8855473108646722584676)) (node (lf 14295408773) (lf 101553901283135817486237712) (lf 3252619) (lf 87970996813846)) (node (lf 11208532131) (lf 1843422) (lf 1035953265466703912) (lf 8191210140623480274976)) (node (lf 12282405043) (lf 1876141) (lf 1026932871938015296) (lf 999903577189843006))) (node (node (lf 7527046286980775231620) (lf 117111478853827) (lf 3277089) (lf 90169080578056)) (node (lf 12416458903) (lf 1531272257522516036) (lf 918828891312324652) (lf 8191183113528157863958)) (node (lf 1026919682631049348) (lf 128108474425509) (lf 94566053576748) (lf 11811553322)) (node (lf 101167217918100) (lf 62129856913489) (lf 123153356161088) (lf 15972810840)))) (node (node (node (lf 1335435) (lf 1515577) (lf 8121147479) (lf 109959619477576)) (node (lf 9731940489) (lf 128106595131529) (lf 3342667) (lf 130851279847436)) (node (lf 18143888236557) (lf 66526426865737) (lf 85769960554524) (lf 8781650060673777647638)) (node (lf 11879686309) (lf 66527500755045) (lf 8412553067204515938358) (lf 122057602613296))) (node (node (lf 11074183301) (lf 12550815898) (lf 991329) (lf 117656200872022)) (node (lf 7748434236364146507923) (lf 44535388921869) (lf 3391845) (lf 9932767252)) (node (lf 10671579287) (lf 123710025195735) (lf 102258876825640) (lf 130852219371546)) (node (lf 91880723694654925561987088) (lf 131957033582820) (lf 102262634971194) (lf 101160975990840))) (node (node (lf 1155211) (lf 35737953509409) (lf 3195157) (lf 1080989263351119972)) (node (lf 1237015) (lf 6107603027) (lf 3539321) (lf 8781370837496880168982)) (node (lf 55528357437477) (lf 6913040483) (lf 1080990361923141672) (lf 10738139168)) (node (lf 12550856883) (lf 69826572574827) (lf 1080980466318344256) (lf 13154058308))) (node (node (lf 1302673) (lf 125908377215173) (lf 3309867) (lf 82472767504396)) (node (lf 12416458889) (lf 14295908548) (lf 9060679744) (lf 855766398478565398)) (node (lf 819750800901554310) (lf 15369543845) (lf 819754092523339828) (lf 720938)) (node (lf 34638441930775) (lf 132507124957360) (lf 125352782102592) (lf 122052099637328)))) (node (node (node (lf 1597603) (lf 35737953558569) (lf 16577781975) (lf 963886876543598676)) (node (lf 11879587985) (lf 15570903176) (lf 3244369) (lf 675621313334919188)) (node (lf 87971467575444) (lf 1558297154224275530) (lf 819754091852234792) (lf 8781370839695903424538)) (node (lf 4228259887) (lf 62129454243881) (lf 1008906378532094006) (lf 999895880608383024))) (node (node (lf 1122439) (lf 69823350956091) (lf 794689) (lf 119855224127578)) (node (lf 10182981059645083369476) (lf 1495239061920055308) (lf 3457387) (lf 81369766690836)) (node (lf 14966841503) (lf 1008928926708908190) (lf 117653516058664) (lf 792721500716531744)) (node (lf 131953275027628) (lf 1630363545429098570) (lf 963872583295090746) (lf 882809985938522174))) (node (node (lf 80999653353768227677749252) (lf 15235326147) (lf 3227927) (lf 126452293894246)) (node (lf 12282159251) (lf 14295916739) (lf 3359103) (lf 7010555464011580047382)) (node (lf 125906229436579) (lf 15504007331) (lf 131949449314344) (lf 87966836457504)) (node (lf 1387139475112869924) (lf 110621361578709332567638062) (lf 1026938369496236096) (lf 13556711498))) (node (node (lf 1433739) (lf 7822338331541218279556) (lf 3309873) (lf 87970325725196)) (node (lf 101165137297544) (lf 52232775720983) (lf 918844280247222279) (lf 882787995705966614)) (node (lf 57728185999399) (lf 131407277777063) (lf 963869282075672628) (lf 127550328799274)) (node (lf 135802102669479) (lf 811059) (lf 1080992560946430016) (lf 135802102669479))))) (node (node (node (node (lf 286739) (lf 135801968320663) (lf 2023603) (lf 8456699968)) (node (lf 1187857) (lf 48933703852101) (lf 3522869) (lf 7231871351402665394188)) (node (lf 6862900449933387776138) (lf 48934106603593) (lf 810733699129049116) (lf 130851950936086)) (node (lf 58827831877675) (lf 9076870068535266394278) (lf 98964502741044) (lf 7231979457584931782704))) (node (node (lf 9463472261) (lf 66524279119913) (lf 69826438225983) (lf 116556689244244)) (node (lf 10403094675) (lf 120410282221763) (lf 3490133) (lf 720657309608706068)) (node (lf 2080595991) (lf 122060489244826) (lf 98964502642728) (lf 855768596964950042)) (node (lf 12819243183) (lf 66527500738601) (lf 954863185017077814) (lf 855785090176237624))) (node (node (lf 13490069641) (lf 860289795624386718) (lf 3195149) (lf 1080987063925211232)) (node (lf 12147990677) (lf 7449862223) (lf 3359091) (lf 693636811892932630)) (node (lf 15100813469) (lf 53332690018337) (lf 8053588008) (lf 104464342564896)) (node (lf 3691421747) (lf 1974477) (lf 109959216431168) (lf 104459510874174))) (node (node (lf 7526974222789667537028) (lf 55531042054213) (lf 3178785) (lf 6051162634893771505672)) (node (lf 10134659209) (lf 14698569923) (lf 9328656424) (lf 101165136543766)) (node (lf 1026915284114751620) (lf 1603338648727339044) (lf 954857684640202796) (lf 11006509092)) (node (lf 99517816152213) (lf 1080995317913796782) (lf 119855223881792) (lf 15570108496)))) (node (node (node (lf 1597573) (lf 9076626847213796245654) (lf 135255098540210) (lf 8265105225299742343240)) (node (lf 3288604689) (lf 57730333810761) (lf 3547567) (lf 9395896332)) (node (lf 8043618172539877081226) (lf 66526426882121) (lf 837755296893321244) (lf 1071939182068891670)) (node (lf 1351104630041640972) (lf 1108016365720846502) (lf 98964503199796) (lf 882802289357127728))) (node (node (lf 10000375941) (lf 1531963) (lf 1040481) (lf 1008923972329013334)) (node (lf 14161207443) (lf 8634058124478159274122) (lf 3318163) (lf 792714903646765076)) (node (lf 6375596055) (lf 69825498701915) (lf 1026920777309929512) (lf 10335485978)) (node (lf 62125695672361) (lf 128108608659657) (lf 954865381221597242) (lf 12348751928))) (node (node (lf 221195) (lf 35738356228129) (lf 3260687) (lf 1035953266674679908)) (node (lf 14295670933) (lf 101553901350691461298454544) (lf 3375481) (lf 720658409120333846)) (node (lf 12013854883) (lf 15101313184) (lf 1080989262411497512) (lf 107762877497376)) (node (lf 12550840499) (lf 1679533) (lf 112158239719488) (lf 1071961172301512766))) (node (node (lf 253969) (lf 125907571876035) (lf 3293473) (lf 101164197019656)) (node (lf 12416376969) (lf 1531272257522515988) (lf 98965375156276) (lf 8781478923887937257494)) (node (lf 1368103) (lf 125909316706469) (lf 94566456229932) (lf 999900278654697514)) (node (lf 828761849185206420) (lf 62129856913457) (lf 123153758814272) (lf 130856782774366)))) (node (node (node (lf 1597579) (lf 35737953558581) (lf 8121147447) (lf 112158642733132)) (node (lf 10805715085) (lf 15570903236) (lf 3490125) (lf 76971720179724)) (node (lf 15944730714125) (lf 66526963769417) (lf 85770363207708) (lf 7010483408616565243930)) (node (lf 96768634421388) (lf 57731273498697) (lf 837769594302578742) (lf 127555160834096))) (node (node (lf 13221666949) (lf 104466155454618) (lf 991297) (lf 8855446081551400173658)) (node (lf 1220629) (lf 42336231399437) (lf 3457381) (lf 9932832788)) (node (lf 12819095707) (lf 123710025162959) (lf 109955995140136) (lf 84668301574170)) (node (lf 91882494582086001678942224) (lf 128108541542600) (lf 102263037624378) (lf 999900278654894136))) (node (node (lf 1269899) (lf 5033730115) (lf 3227925) (lf 125352782266468)) (node (lf 10256632915856606773254) (lf 6107619411) (lf 3187075) (lf 10066673686)) (node (lf 55528894308389) (lf 7181475939) (lf 126451891093544) (lf 122056528871456)) (node (lf 12282388643) (lf 69826572574823) (lf 116556286296128) (lf 127556503011396))) (node (node (lf 1433745) (lf 117111478853765) (lf 3326251) (lf 675616915288408076)) (node (lf 828750302433935496) (lf 14295908500) (lf 9329115200) (lf 8191210135125922136086)) (node (lf 1035923583015338118) (lf 1892455) (lf 819754096281436212) (lf 15570108458)) (node (lf 30239992635415) (lf 974947) (lf 1080990361923141696) (lf 130849266401360)))) (node (node (node (lf 7158066364012550996100) (lf 66524816023607) (lf 16577781943) (lf 981901275053113428)) (node (lf 1204243) (lf 127556839309448) (lf 3260753) (lf 675621313871790100)) (node (lf 2214846491) (lf 1558295504352788506) (lf 98960341893160) (lf 828746997589950490)) (node (lf 7449485359) (lf 66527500754985) (lf 1026920777310011446) (lf 1044931877553176624))) (node (node (lf 1237127) (lf 69823350956087) (lf 3285391) (lf 1026943868799320160)) (node (lf 10537312403) (lf 5436465227) (lf 3285391) (lf 5903651740395191353366)) (node (lf 1318945) (lf 1008928926440472734) (lf 123151745286184) (lf 792721501253402656)) (node (lf 1080961229026328720) (lf 1974507) (lf 1026922978078392378) (lf 12751339582))) (node (node (lf 81000833945388945089052676) (lf 14161633475) (lf 3277079) (lf 1080992561483350122)) (node (lf 12282224791) (lf 14295916691) (lf 3383707) (lf 96767089967126)) (node (lf 125906229502117) (lf 1876069) (lf 131949851967528) (lf 999887084515360800)) (node (lf 1387139475112869908) (lf 110621361578709332299202606) (lf 1080981565829988416) (lf 127556905664586))) (node (node (lf 1302663) (lf 8412634141899923931268) (lf 3375413) (lf 6125057699778824273932)) (node (lf 50031738724379) (lf 122060220809366) (lf 1080973869248479239) (lf 10066984982)) (node (lf 31339370061833) (lf 135805324288167) (lf 1026919677798383668) (lf 7010591507102250238000)) (node (lf 105015642841255) (lf 679987) (lf 128650914381888) (lf 105015642841255))))) (node (node (node (node (lf 1138821) (lf 7010591510958326464662) (lf 1859795) (lf 7896161336625625464904)) (node (lf 2214731789) (lf 57729796874309) (lf 3244351) (lf 9395585036)) (node (lf 8043492070650799079562) (lf 66526426882133) (lf 6863008536317934354460) (lf 82469278318614)) (node (lf 90068884478223274941366282) (lf 1071984270166999206) (lf 918833288083767348) (lf 855780692129726512))) (node (node (lf 10000343173) (lf 66524816023593) (lf 14093884494345342271550) (lf 8855419057754612645974)) (node (lf 12013707411) (lf 8634004080183119200394) (lf 3539285) (lf 9932455956)) (node (lf 4228112411) (lf 120410617757850) (lf 100059853537320) (lf 107762474844186)) (node (lf 12819226791) (lf 57731139051561) (lf 963870384271835190) (lf 8781505964177399201848))) (node (node (lf 900799099506311300) (lf 105015844126878) (lf 3244301) (lf 1080987064327864416)) (node (lf 14295474325) (lf 14966972619) (lf 3391859) (lf 8781343815899115896854)) (node (lf 15100813457) (lf 53332689952801) (lf 8456241192) (lf 855771895499833376)) (node (lf 3959857203) (lf 1974445) (lf 109959619084352) (lf 999903577189777470))) (node (node (lf 7527046280383705464964) (lf 55531042086981) (lf 3211553) (lf 666607517547266056)) (node (lf 12416376981) (lf 14698569875) (lf 131948911853579) (lf 828744800177422358)) (node (lf 1026919682161262724) (lf 1603336999258325028) (lf 963864884029161516) (lf 11006574628)) (node (lf 101716973625493) (lf 1080995317645164718) (lf 1026943867054456896) (lf 15972810832)))) (node (node (node (lf 1597575) (lf 9076653869361651826838) (lf 8523817079) (lf 963880279473832008)) (node (lf 5436088337) (lf 48933703852041) (lf 3195211) (lf 9395961868)) (node (lf 1286173) (lf 53332287332425) (lf 837755301054070812) (lf 999881586957287446)) (node (lf 1351106279510409228) (lf 1908841) (lf 7822257256844736544822) (lf 11811815472))) (node (node (lf 11074117765) (lf 34638576050203) (lf 1040449) (lf 1080981566367072342)) (node (lf 12013756563) (lf 1679437) (lf 3514795) (lf 855765298430066708)) (node (lf 12819112095) (lf 69825498701911) (lf 100063611633704) (lf 122056126218266)) (node (lf 62126769446957) (lf 132506789404873) (lf 1008908577555349562) (lf 127555697705016))) (node (node (lf 352267) (lf 4362592313) (lf 3293455) (lf 1035953267077333092)) (node (lf 117110136348821) (lf 1728595) (lf 3408249) (lf 720658409657204758)) (node (lf 15235080355) (lf 15101313184) (lf 125352379449384) (lf 882793493264105504)) (node (lf 12148170915) (lf 1957999) (lf 112158642372672) (lf 8781650082664010203198))) (node (node (lf 81605370723245044590002182) (lf 117111747322053) (lf 3326241) (lf 6493929530858903093260)) (node (lf 10805747849) (lf 1531270608053633044) (lf 98965375615028) (lf 104463671476246)) (node (lf 127005875298467) (lf 15638241445) (lf 1080958476622889004) (lf 13153894442)) (node (lf 99517749035156) (lf 62129856716849) (lf 1080989262411497536) (lf 130857453863016)))) (node (node (node (lf 1335443) (lf 31339772813353) (lf 8523800663) (lf 8265105231896812109908)) (node (lf 10805715081) (lf 13490487432) (lf 3178833) (lf 1044912086343876620)) (node (lf 18143888187405) (lf 1794139) (lf 85770363666460) (lf 87971265249306)) (node (lf 1433647) (lf 57731273498665) (lf 954863182198341686) (lf 130853695766576))) (node (node (lf 13221798021) (lf 1564735) (lf 925793) (lf 1008926171352268890)) (node (lf 46732801187861) (lf 44535388872717) (lf 3506533) (lf 127553281785876)) (node (lf 14966579355) (lf 123710025162911) (lf 112155286831144) (lf 1044919782925271066)) (node (lf 91882494649641645491191824) (lf 131957033582792) (lf 954865384040333370) (lf 1044936275599687736))) (node (node (lf 1663115) (lf 13624713411) (lf 3162391) (lf 1053968764695822438)) (node (lf 10256777031044682629126) (lf 14430150867) (lf 3219847) (lf 82468741136406)) (node (lf 55528894341157) (lf 15504023779) (lf 126452293746728) (lf 127554087092256)) (node (lf 12282388627) (lf 69826438324327) (lf 116556688949312) (lf 130855037943876))) (node (node (lf 1695889) (lf 125907571875973) (lf 3522861) (lf 8781325796003048243212)) (node (lf 87970997764232) (lf 117112082825364) (lf 9060728896) (lf 8781505945485701529622)) (node (lf 1035927981061849222) (lf 61029942616103) (lf 819754096684089396) (lf 15972810794)) (node (lf 101717107957927) (lf 974899) (lf 126451891093568) (lf 101717107957927)))) (node (node (node (lf 1409392645) (lf 66524279136297) (lf 16577650871) (lf 8855446078252865290324)) (node (lf 1543675923) (lf 1663051) (lf 3293521) (lf 8781325800401094754324)) (node (lf 2214846487) (lf 122610245066955) (lf 918833285130780712) (lf 10335109146)) (node (lf 4228243499) (lf 66528037642341) (lf 1080963973643763766) (lf 999895880608448560))) (node (node (lf 1368199) (lf 69823216705591) (lf 3318163) (lf 8855473106447699329120)) (node (lf 12147925139) (lf 6376005711) (lf 3309935) (lf 6493947550754970746902)) (node (lf 10625612834976808796176) (lf 1004422578034032798) (lf 125351036977192) (lf 8191147090228696973344)) (node (lf 131953275027600) (lf 1925349) (lf 963880277192015936) (lf 12751405118))) (node (node (lf 81000834017446539126980612) (lf 1017928978064244931) (lf 3162395) (lf 1080992561886003306)) (node (lf 14429905047) (lf 14698602707) (lf 9328656391) (lf 792716003158392854)) (node (lf 125906229436549) (lf 57731139264581) (lf 8456699944) (lf 1044923081460154400)) (node (lf 1387137825643986964) (lf 132507192058063) (lf 117655797940288) (lf 130855440597066))) (node (node (lf 1433759) (lf 8412670170696942895236) (lf 3391797) (lf 6493992581253686394892)) (node (lf 85231410240267290920763402) (lf 135254360342678) (lf 9060728952) (lf 10067050518)) (node (lf 57728186064937) (lf 131407143526567) (lf 1053941275965259828) (lf 828759093828583472)) (node (lf 100617327796375) (lf 1666396739890462770) (lf 128651317035072) (lf 100617327796375))))))
set_option maxRecDepth 524288 in
private def p13269 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x180c21b85ec8c3f099430f465f8cbe10ac214865c8cbf197c33048858c8e10bc2f4488388521752307c4290be50c3e18783110606183a115c22b01f122062c180bb88521612011c0230175130e04384c290ff05141a6409b834a026a407c01f101d21be09b886e90db007c43640d58072035243ec1cd046121ee06288428977009425d4879829600fa05dc2e9017521de0a58176904b102c106433b80522092164c2c902760cea43ac03301a121ce133884e904310741ab83828117028c0898087011514ae049852a87cb1034107835b0039022e08f824d1042022a0dfc1b9078e06fa1f1c3e301020f92438c1a302e9130e00f84c290df0c8408344c1810e1302436c117010e0172261c117098521ae14787aa90d3055c433c1e109020da23d4c11f02850e2e203840105fd0e1e1c58401070d134e0ab8368851319b414487a884830484120400f801a003c00a801b05b60bda1f4c07700ea0fa20a6c14d007d12ee0498046895712ec255435f88fa121425e84d306be108a432c35506c5210e11487fa9063125425b427784da09dc00e4009801220c2018c03100d50d961aa8365108612e21ffc26105ed0bae1ff84a505d5218e1b28481896a12020eec1c503b9218620d82fe90bf054c42ec35506c9216e150831a8a0313d4217850089f310d421484f890b3068c0974857809e0664227412f829605d204dc09b025e020a42ac3f310a72144429842b085e1802429c66308721812428c431085210d430140cf85ae033a427c35506cd21361dc82a2909700dc00e484986b2070620e840c807b04cc055803c8377070403a81ba864b0b7c1924847814a0412422c2d905e5210e24281da90830ccc1a5483f85b20bd241ec1cd04650fe625184b306c60fe4175483b883e082a41cc27305f120de16b82f4906b072c0f64827883e037c10540cf819e0bd2260c13f0982016a0f3c1e70066059a22bc4570885203e08b805a8483066c12882408fef066c128844f0912090215ac089056a0084257452b804a0192286c13301560412045c1f30bf5017e0458021056e017a26ec2d3063513560e581e889970afc22544c986a60d9a262c22f024e03fa261c14100ba1306222846688ab083c13f40b980b602e422a8446897f0d240a0427d803609f212dc44b104d0916051811d088e110c22d845f0bf603fc0f8822d0489083e12d82590819081e1038405041d12be025850c82b303240ac448d8a561fda06ac11f01a9113601d844c81ff013407f405f8096017a0c3c04f030d0406026810080b7012c02d42a380a20a8a06bc03901ad036601c80d880bb012c02e40618096018222ac4cb08a9112e26a844a890b12342424477891a11da252c4af09491256257849488c712bc23144bb898612ea25ac4c3096912f626e84c48917122c26044a189161282256c4ad097d11ae25e846a87ff13241ff44c5898a0ffa155c22f024e067c1204173814600e4407406b80a601aa033c05300cd00fe01f8172854f015c153417980ae0aaa0bbc03f02ed05d601f817481c300fc0bc403d807a0382032c05300c901a60298068808f00ec02345bf80aa16fa083c055020d041602a810482170154085430180520c02419c18910652086410813e906707640b0448788b6121a244c4ad0911124e245849288bf135422f40d5813e0352418c019050120be0a58164905b02640d181be902b00ec0148046889b0ebc023406f889a01ba286c81500bd141e283823d0a19135e4108142891f135c24742a980ae0aa2156c057055920ae01f81a3010520a603b80810371209e24b82ca88a31144037480180e601fc0dc44d9847204fa17ec34705f9112e225806e898f136426383fe80fb01fc03e880088e712b42394815902a01ba17ec06f059a0bf4225481182962042329c4290ca520960a58160903f00fc40f4823834606e2410c45b08d1207e0d18800903b05141a8444f889e01ba251c4d90945197e218865e838f071c0ed481b886a198240cc2c90675018e0498062829f053c2b848178bfa10a42ff444589ae1112270c3ff09c212c240ac44b09aa110a031c053004a018a21ec039087911ee23d806e9027028c21e45fb8072035221ec43d00dd116e265845a8beb180c2fd83d70be910f621e844c88f7113c0db843f887e11ea22bc4d508ad20460d3803f03f205ca22ec2e90c2d10f621e845d01a9203e09280d488c3135c230480d809e0664129808d027e2016037880508c9042602a8108901704bc1234809827e02e4233845389ae114a403c22902c5138626e84c482d7044c270416382c6002c0b5480589aa112a401c03f034e20060a581728fff01cc03a8246829f10d42b6410d80aa04320a6c14d029e10323fec0df041911fe26c847e8ff7072c0f547f9818e0bd2254c1cd019a07aa220c44109520c6a315c4dd0951187e182861985a20baa2ecc1cd03d10c0601d8099008d0bf626a849682b302fc0ac801c82bf0c0420182fc82b7057c0ad801c8967136425945c18816100c099813504150c76150831c89b7137426d45bf8162041a2ccc40708060e241c181a902e50b7616e861f060e18aa16ec30b0622186216dc2db05ba0072295c52b06160c342e0452b8b7e0c542ec45298b320874113852b061614a22ccc7f9043e1664185859a8ff314ec185853c8fef177c2f583090b89) (ReplayFast.packedGroup 6 0x13c0cf4037806e0a02151c2b109160ee424c848f0545136601a80d089170ac42454135846604d4118445f847608f42c84449815e0412223c5a50b6e08e42eb44438b76169c11c85e081ff028c22384430892116c22f846b02e6136407f470b8e6e1f243db870b0ebe022c34b4651813219360158046850f1f4c14387e089f313e4280464b845220d2176c2d1060e0bb21ddc2a107760c6a0cfc19f087918c6202840907050656029800700260f2c0b381948c1306fc1f94555822605022a9c0551079153600c82e5026f0c9c09b83228a9710c42ee453584ce2192270c18f0c120d9a1d1c535074614fa220c4290bc10aee15d883106d110e62708362871b04ac3c0431f885e18ca0a6c38d029a07f4206414d834e0532156c25d063e0ab21f2c0a7003909f6005827c83a3074400e41d583aa0f92094c125023a04a436841e78296079a033c2d710750096012806687370b4c1aa826706c60a8422042d585aa216a100c14b0402069c01f43998bba10e4318439187320e6c2a7855b072215521ccc64b0aa615341cc854a8aa70e4c1cf85528c970e741d283a90c950e6e456865107361932456c39707421962453c46b08f1035e05180d68d8304843604137826e041233cc04f009a19e244ac2c10d19135e08f84d70bf521b601487cb82ce0f2c0b044bf811e12fa39fc7c7116503860d480e08aef02dc0ee448b857a0b2a0b4c03702d111d60e7801d017e07aa184c22903961f2c1844457819a0bda1edc7950d22062c3ba42f385b60bca1bbc0370f110c26114873e842f0ddc3d741878612061c10b82210b45061e2c2821b0aed00061f780910772068415e804d000211ec245842f07b5000623a84510002061a06ac86d08ae0352443c2fb0fd9070e0e184bc901f10741c4840904211fde42181668f0f021c407474982421fda0e8c1d503a1019e04980668b2b16543c382530e91220e20484010415212600f812109810e061c0840c8c6f0b4c1774389883a0e22314c1d702190cc619886290c6d20ee20f80df05fd146e20f851a8b0f10a429145498b0e08842a447fd910615e23e5c14b0b591e960e588488f13015c3c441b980f606e23cfc1cd03d51e2612b801c8f03027c06b47638772061a308c0730c211cfe06f85ad107618fe0d381748a63089c10e85308c3b1d8c3e582510f3d183630688a70c3918f620e81d508191626292863e8ab315642c44291852219b20e8c41f0c79073e0e781d1003907560ea873e8e870d44216473f83ae007239ec23d047e14ca323c1a902e918fe2d9823f0b4118a619786288a47148c456855f0442181206ec0dd01ed16b620f87fc8b1f0c442c745978f4a1e0412887428b2b092c126873c8b17162c12582530e95162e3c4824d0e7d15d62d6823f0b2d149611e823b0b29029e05380a90819148e45a858c8613149431f8546842b0c2410a85750b06086c291430f8b06162c0d8852286130c24187452f8b8e0c342f0429781de0a5a18ec52f063919060ab81550a3118b626784228c4f0ebc14a44ab838a12aa310c3a50a8515c62b5842f0ae1186e30985c5885e171230bc81d0859184603b833e8c1b0b4c16a861a8433105410c4361915e00721afc26111610bae250846e818f09840634219838a086425e82eb06be13340ed83610845128e25984a310ba1834176452f8a5e213a303c88710e5110622084b086af181c1ab86468c1b02d40a881ee865b0cb419786268c170634304c477097112ae0ab8364877712ac1dd457385de221c432452f8c5612c228ec88706d108de11b887c8a370b8420641f983f208c21abc3d10c810c56169831c83830d5c0e0430f861e087410f851c861f146c1138572842b14bc10a88948613088c11282190a4d0c16182830f062a0c22182c6090c160c12304c6170c420c34304460b860e0c4c30643058c220c1431643098c360c2430548b58b0a089c29247c7916a1f1c1a4874a916b0d141a1874691671d243e283470f9514be29782210b41204e01c881291630b3c17945fd85ae0bca0bcc25702f1031e06382f88ab315642fe427984f20bca457c41d06b61032198c331065a18b2146c34b08590a2e146828b0fa122b611182250a8d1206240884e9157218c0f043e5883a0f92454c1d30469229e168862890ff21fc44948a58caa10bc2f843f984ce0fe215cc1150571145e2f48516914710d42e74419838a106425e448189020782450c41d0419227e15c883106cd227602c82b8913712140ef4893912617a621a85e8912f12dc25c8485094a225c0ef489982aa151a44bc3fd05dd104e20985e0912b085c2a248938a2e10bc28948918b9a10bc30a488f844608942a04883844a14da28fc2270a3d186613386188c77106c1c145e5852a00ac14d45e38bca10bc21485e28bcb179421a863a9037206c21788829037175c21a8624902f205c217881a885b10b421dc433086a10a42f6442d885a10bc21d8648885b181421685ea911b223405dc435017522362c6842f0b05222e071815e9113037c0af4887894a12da442c2e3003904ce09980ab020d18fe11082150a61181e1e983d70c7d0c5618583150c0d18f6171840c8bd310a428a45e78122096a2acc221044615622dcc5b9085e10ec31e45b98be610b42f34439847616e221bc437087210ec4424437886e10b421585e8886f)) (q (ReplayFast.packedGroup 6 0x208c3cc40538f7a09443c7402b829600ec00084f90052014c0b38277015e02c41b680bd0116044c079815d005621c40ba864701020f041f9801101561ecc3fa87790fe20ee41eb40ab8fce02ac3d5415d842a1eaa089c0f9081a07ec115405380a602f40a5802902ba1fdc01f8877035218c40f580f30ea102f61b9865c815b156c28c81af0a8902ae21083d080a7022c0a5813d00a60cec0228015104602a601f81a910a9014e0148053011600040a5803b103e00fc40188770b320f2c03f8197035221841f9878f0fce1ef41288121011a06241f681b708f211ac09f8143021e042441f85dd0ba60c0c3f040a184a202641f687e6813317bc310860081270e841d2823a811713e40a58029007603b4055827702ce1fec0f5803f10ee01be0d4863080cb0644411406382220284043801f101220cc260404987de06ca008c25704e20efc153400180020a0c008803b0fca1fa435b870301d2080407687570f821ebc0478349024209340a1846708de11ac22284a100920264411819103121e1c34840498eae023c031820503fe04840a58795033601843f78647070202b41bb85970fba012426f82bd00dd018e0a5881f007e1e540d487ef00c30b041f782cc802300040a5801100c2207c01f880303521f943ab86b70fde1e543ba87c101e6027c160809102561ebc0f9819e80c30004014805382960dcc3fb402b84da015413b80b10c79005611480f880231f9400a81f1011e047c09e80d3000200a401d80f910221adc04f80110eea1f043ee82bd033d00560a5881f007e200c0cb81a90f2a1fa4047811f00720d243ba87c10fde013c12882c1100a1ea2008c14b0f12075c3fb80f906da09c40fd840d077e0b9c0bc4001829600a407785bb0baa034c00081d7014a004407880bf017a02a40b3863f04e214ac38540118002029404e80190022164c2ea811f0b7607c40a58029007617ec22d84690fd21cc41a484bf0a9a043c3488063012601940ac827102cd000601d814b06ee16ec01481c10002163c00a87e500f601e4029805501e217542c9808f037206243d786910fba1cc404582b302261f041228060802b00ec014814b0002163c1bb8593032a031406680150cba0f24015805307b61a443ee82b309d505ae05183490173094c26b402b80a6015405c869702d61cda00ac01502ba0f340154195832a0582000c5bb005203c401d814b06ee164c2ea811f01a600e40778405083a080c2c481750c8e01ec03f8277003a20bc0b3826903120f2c062852b108e1c2c3ca87ef0eea1f740008730838300a40a5803b00e201d42e1858e815302a405f81c102cd175607287028b87107409745bb8b26052c40f803f100603940d480f10e060fcc3f787e50f2a1f043d783ef04a207cc2cf45b184a2166e2a585de8b2703bc3ab458f8b1e09dc0f281668b13216407285ba8797052c014887d0796059a16ec35102620d2a14bc29706a106ce16e86450c5e0c0c311412784a206ca08ec11d024a047c0958714823b162408e81270d91162636086bc8a1f143c369811d0d8d143e092811f0e35123608a823886af177c246830305260be42ea423f86ae190a11cc23f0472143a1f2c59b008d009e01d802707c900ae015828088ab0b042c940b98ef61a5c0c5879c8113007c044818b0142045405c43d5881a07ac054858e85e3072c3fd840d05e211521e8c3d507a110262028409070915fe04b881489ff10bc21a84fe8aeb006400680d087570e941d585c28a2b107c17f850b8b62069c2bf45078b4610a42d0423f8472141a0d9c121011a06cc4538142847308e411f851481cf142c07380f10cd1142e34e80ed0ccd14262148588847f08fc284423b8b12198a11cc23b0472142a2aac5550e760fb43b0455587e20fac3a0451f8f461df41f787a6847b088c28f40cb847a15d2060c0c1019600720eac0db03a9153608e8554854b0a942a640fb883603ea32ec029105d196602586788caf02343a44555810e155206bc12501ad05de0bb817503e2065c21e457f88062092144c2890f55156606688368a43032c13a82f687b312b41ec43d78ab2223c29082270afd0f561ea865907ae19721eac3d307aa195a1e8c65b0cc60f443304781845211d406487fa8ec7175c05b85148ebf1fec26a80c9105d1b3609c833c8abb10a42ae40e186f603822d3c2c30b4d025601a845480d30254034457384ce15ca1b0c1cb0f4a0d8231cc0a5020d019601680648c6b05541d288aa8c53073c20643318662192230cc26706c507b60e58229019207b22f3c1cb0452209a019c0df0b5a05bc2de803305c20bfa2dec22909a900ce11480330b7903ee1ac8382806700cc01480fa8b7b007405f87f68b5b072c11485ac865b18d419686388b77107410541d383a618a22d8c4030816082a2d7c26f05f116ae18386188413102420082088997023c26545a784aa21322d2c1cd03dd166e03a803e8b2f052c2c7438186fe0e022cac1a10ec5164e1f785e685fb0afc17e459180760264041458f841e212a1f3c07500ee0f9a163c09107e20b32156c2c7055915d62d585f3047216f211ec23d0b3a08fc2d8423d847a08ec2c9445f8d9a0d0c36843118b120c4411d845f047a163a188c5750622166c11f85ae8b07175c2f683110c09042e09a810a8917175428980b70b050ac62ca8596833f) (q (ReplayFast.packedGroup 6 0xecc1df8341067a044c00c825f04620434154827902120124058811b01de065208dc3430dfd044e1a0803b022603a6024811b01d2042208dc6df06861b82089c0c105ed03a61a080e90496046c3734111829600a404c88770c7e01043e58103839608a410540e981d20ecc1df80ff07a2177c302832f0e2503fe185859a81d31c1c38886f30e1e1b841f784250c05010600a83410296026443b802901ca1fdc1d88436802b052c04c8175010201fc03d8877005200ec07f87f706d60ec400a80e9040a07fc06f813f067e0d3c21b4015813221dc014814b01fe1fdc1d88175032e07c431f8871071e05440b68041020604f407c8015042605840c486dd02221bbc0468121024e050c0c1846d08e2122423f82410486071c214830e8223094437741038132052c31f88710206044407986ca82231b74377824b0dc9040e0a5809910e21b7404c88770052052c07f87f70762191c1df86fd0e0a0fbc2fa40ff82960264323863f10e20a0c07780e501e202ca073c10f10dd02ce37e86e50e0a1b2c37786dd011e0934090806105d6050a058c32b01620d1422f40b181661c1a04cc14b0052011422683ad01321fdc0778351086d02ae02b80b10f01026607f8029075a20bc0c4814b02ce0dec1bc8045089a0df41ba80010076207c01f880310fa01ec03f8081032e04dc0ae80ab01de03c40f280e7027e026409440e785060cac1a781090dfa066c0bc80b3868e1b3a055c03b0052052c00083ad02ce00fc03d815d01fe04dc0cb808100fe20bc1bd83c1100621f440f8379008a11341be8375008202cc1958113012602ac1a78109020608e437e819b01ce1b3c2068111020a16fc362410386560d3c43e802900760f3408182a90dfa066c38886e107de021a089c87d0312011414181e301f205240a281090226066c38886e90dc2109412583ef0c05066e1a18311088e110c183864882271eac36f87070496044a0a4c14908920d040bc81950de105e60bc86dc832b1c3438386c30df61b5c34d842505d208bc2db417982f21c12059c03b0052052c00083ad02ce00fc03d80b302bb0b6c22b40b3807600a40a580ff007e01ec09b808100fe0eb441783c106f200040ae80b3032a03cc04c4195829600fc040807b02ce20bc05584750816097c1e682a8816705741a0814b007e065c03f807b100600a41d6816710fa207c07f81d9105e06241bd837906fa0dd4141803b01660414206862903c61124152852b032a19bc36d86bf091a1a620cac19502f219d436186d701121a6a0cac69f0cee1b1c04486d882f3024416083ef00c2127c21f84ad036a06dc1ee86e50dde089c292415d807600a40a580ff007e01ec09b808100fe207c1d6816706f60de4022844d06fa04a4059814901f2078c09fc40d020b0b9c082413790c20b8444241298672012638787090dc6012438940b3829600fc040807f00f6200c01483ad02ce21f440f80ff06f20df401d810301e6024c0a2840b10c20cf4059411b8dda012437441138a520d5c2f541098de21b6c37980490ded02ce38786f50dc602cc375410381f2046c0f18103081a0416172801c81ff03a43a140cb819616a429682270b39032e065854f043617c2065c21f043a14fa059c3110496160a058c25d0f4902be00c80b10c510286069811f025204b438c4009823e17ea000c2930002052c00488710c8e0fcc1b9839081330cfc1a7401f8eb6007c35d400986e60022032c5030442144a031c5490b9900ae3c887390e461a241a4854c801300ec014829309f20024008837f083a052c0b387f703ca08a41ea4011883a052c410838302ce0d643c04009829600ec004837700550026401802906e620bc1e5814b007e06a4008800880570a4c0a5803f035218c41b98093100600a441783cb02ce004401d859910c2207c000806500c6004414980bf005602ca031c81f1006052c0148167052620bc1e5803f03520fcc040807f000213e401d801d04d602bc07880c5020a02f409b833d013215543c780a100c502be40f880302960a4c01f81a907e6020403f8001005602f419e8329013215543c780a10f79026604c81b30c3a1fc439a831906590196014818905260fcc01d859910c2065c040807f06ea13e4004801d04d60192049c02901e603bc055406581160a0c032808703660d0405e8105021e024c39c808f059a127423584bf023e1b72049c08b01220b1c24f849d087e11ac0da80930e8a1bbc08f84be8127024c06540098052059c149863100fe00ec2cc80bf016602bc1e68008815f1fe441f810881170b0415e87de810f1d4c3f586ff0582023c01c811f0f221f6c3b9885707720f62032c3f107d61e5a008c293000213e40a58029007603a410080e501da022c032881f007e21dc2cc807f010206a41f98631046a02ac1b682730022021c31d82b1017a0cf40d983290aaa02bc210824d0b161f1c19840bd869e0c9c19f40af8aaa147c128877f07d61e0a055c14b03d6059a043c36d04e60efc31d808701561804215860481570ea42148602810f151429385430a72150429d8547060e1cf41e987cc80cb1fdc06d827680c71f143a387a30842094c0bf854480b7035c1c68724803f04f408e87c50e0e1cd404f8111003e1a54032879904a2023409f846708c213143bc401f8222052c043801f00c603fc02d82510312) (ReplayFast.packedGroup 6 0x20440fe802701f100661a78304800300a400c803f032e04bc1d6837b105e00040c88015802a1e5c0d0876a802b06640ce8776800300ec014814b003e03c400c803f032e04bc43c837d06f20dec1d68167018a079400a80d300820144027882f031207c400080570e6605cc22c87d70d26111402f405783421c7c0b98459088a1a1c02f876e80a301540a6404f8fce06843b8403f8032052c028863f075e20b400f814b00520064028863f075a059c06280cd06f60de41d780f1100607c40fe820301de00fc195834f002a034c0af812d00020a0c01d814d004e015402b852b055e026406c8459091e013c3ec80930fa2169c3b8405786f607c4141804f075a20bc0c480870125014600c801f01de00fc195834f00a20ebc21b4051802a00fc00f80f101de0004141814b005200ec438887702ea191c0f8807b00fe0284028804f811e0afc0968039009a1ccc39187170e3e0fbc02782fc80a304b43f3878f058a1eac3a887710f7a0234048403f803e03c407780150002052c01f82af00a2015c438887702ea18fc03f806d01021e3c0468750814302c4050408181021d440f887e30f561dc43c787bd049a024416187d9014a1cac155848702e502460278039009a203432b872b021e08b44234081823e04ac3a3406d81e2034c28a850b010201fc03d83cf01de00a4048806d023e04ac08e80a90e9602960528321015d024607780ab011f024404740ab81e2034c28a808100fe01ec1418029015602c606287ca81570b040f8804d007200a401d852b01421964391844b07de125c1668341067a1cba050c0a5015e211c00e884510fa15d202bc019075e214a026c04d1025009e02b840d04ba009a028c03f055e006400f80010052052c02883ad06f6059c062852b0fce016e3eb82b70d25014600f80f101de005406980010052052c438887702ea18fc323807b00fe0204285851501561f9a01fc0190296016c01f80510126191c3f3409386f61f9a01fc019003e03c400a80d30052052c01d80e1007e200c43b807b00fe02041be83ad075e0de409b816703ca04fc19f87cf01261ee2028c05b0142006400f80f101de005406980010052052c01d805102ea18fc323807b00fe0204285851501571e5c3f5809103e203c405480ab014a02bc19087ec815f074c118810c815702443d8873302d61d62054c0f101a6220c0f8803b04be022c00e809d014a047405e843d067a02ba028c1f101a6052c1be83ad06f20dec0b380c503ca103405580550116143c3cb80910fbe014421e80a30e65028600c804510b2068c1d781930379016e00c801f01e203bc00a80010052052c01d80a906fa0eb41d7837902ce035c41681e501a60a0c0a580f3007e200c03d807f010221f409b813f067e016c05780a1016103ce06281f1081a02ac02a80e90e521c9c12a80f280ab01542e0813f0c7103ce16087230e3e1ca439383ef01220a8a074c2c10072013409280a308aa023c21e40d7803e052c014801901520eb40b381e5018a02fc417837906fa03bc00a80010076035a043c0870fa1035e0a583c101ae015409f810b020d035e3f1872b024a00e402680a30ee21f443a8840d055a1f6416185a70922124c22d84510bf602340f8881f0f1d02a600c802901520ec41e3882e816300e422a8792815f013c02687208153007c0788877002a034c00c814b02ea1454285808100fe01ec0f8863f10e203bc000828300520ecc1df83d1015e02a41a7833f062e0c8408e80b10e56028c0b9845908c204043b8822f0f7902c631f80d3023a00e416080b10e4601340518177011f023c39c40b188aa0fbc027804d09e2139c113871c81530efc1e88039067a02a439f812b01621e4c22a83ef009e13c42c5876c81631e6c3f9875d0f6a094c07f40af81e2034c44180ef079e0a0c01d825f0182007405288a9023a02f419e80a901321cfc1cc87e307de1e4a054c3d1086208fa03cc0790aa6091a043c0390f1e1a343ec8751033a0b0c08f82b480df107c17f838b0816008a00fc001052a052c00f887700521fdc1d88852809302c43f0401f8092052c00f886d00de02a4024814b10da204400a80d3008101f60d581b10add01be114881e80b704fc043401f8052052c1d687f7003d008e28d81d0803f01240a58029075a059c0f181d906f60de41d7837d102203cc00a80d3000200ec40f803f00fa21f403d8081026e057409f833f069e021c00f802300b61e5c44387590b621f0a02dc1b307de016c037873f0d5211743c2405b85f61e4a011c02305f61f8a011c05b08b2114c057809f00461e343a785b10f7502be35686af0b621a9202dc05b01ae1a82043c0af0219007e1bd837d009220440a5803f010200ec014801501a601ec1d6816703c60de409f80f3032e01d440f882f07820dd400f87eb01a60f34154808701630fbc3c8404980520124022844d10a5026604c81b305f61e4c3f183ef0fd9026601c87e10e5a1fac3c8804d08a9024e0f9824f0b3e10c42d0406f8a12110a024c14b10da07ac0e5806f007d010620e8102802b005400cc001052900560a5809910ee05d403f8081002a0d040208111080a107c19e80190762024c05886d10e120d243874019829602640ba8081002a0d0403f88770222107c19e81fb08021014201804100f6191c31f88710002006442280e88033)))) (q (q (ReplayFast.packedGroup 6 0x183a011c031004a0a7200ec4290bf1003600d800d02c9006600c801d085215441ce864e803b10a41c983a50aad0066020805700a213e40338019051a04ec038813b00ba0e3c27c801d07e6107402a838500461644203835b06b20a74290803b007e03da00ec41d09f20e3c0b8805f0709006602b804100a2019c27c838f00b6014c1ef83e1003a04e4407804302de0dfc00c802880a70e3c029817107e6017403981be80bb0e3c27c817100ba0072021c04304ea0a6202dc34b00b500a627c838f052a1794135802880e30f7c03a405b8b7210d421983a50a79010602d8171051a014402b804109f201c41ef801d05ba10b2038c05100b605c41c7805d00a2015c020805b02e20a3427c838f003a01cc304405b851a014402b804109f20e3c02a805b027601c403ac3e1003901c6146805b02760e3c028805700aa010427c83f3034a007202dc38f00a2015c02a828d008213e402983e1003a04e4407401d867a00740a3835080a7015420e838508120824038821101d60d42020c41d09f20e3c06f8053111221841c582e305be016c1c482c9103205bc2f381310082010c06e829901861362038c41d0d9a0842037c429086a151a036c2a10b91018621484350a8e0e942f94057886a015a02fc35b080e0d6401f82f480bb01dc304405b880e0e0a02bc3ab074501561ef838680a301441d2839f0ab9014e06f84f9071e2184203888907120cdc19a8171003a011414d40518862194a010c1cb108608a401081e8809f186c026c429086a171a025c0cd107d0126066864a800b00140824041800a04da01fc005018100ee00281d4807300143c04033800a00ca015c00506c100a6002863c804f00140e74023800a026a010c00502b1007e002815a803b00140414019800a0b6a00ac13d023100461fc862c801f0f3c1dd400988160bd2002c4ff09ee10a42794003812e193417c4001829600a400083e5008e01d4097841d00e601c401d800306fe00140e5887b027e10342df8009046600a402387ff00810026014814b00020f94002822901ca1fea002c14b10d9000e01d8029029600041f2804700e2008c03a812f0022003c037807700e615fc0018751000a0d041a2833d0fc500160148001008e000c3f3857f0ea20c043c7803b00ea04bc038814b07ca0044011800f0dfa01bc1bc81f1010a01dc0398005058a0b0c3f187d9003e1ef419f82510642135c051872a800b00ec0148001008e01d4097807102960f940088023001e000c37e857f0ea2047c25d868d009600e400a8379083a07c40428301089610f40268465013e1cac0a087a90d66043c02980f103fa0142001c03b005200040238075025e01c40a583e50022008c00784bb060210741bc803f002a07c4042857f000a19cc33d86930d121a2c01c811f0692225414280610936125c22d844b00060022002c03b005200040238075025e01c40a583e50022008c0078301083a0de401f80150afe001437c8285056e1b2c382802100960d2401383ef08aa13f41e284fa801f00a4000814b07ca011c03a812f083a0de401f807700e601c42bf803b01ca07fc06d80df027e007419f800f0031009e36e878b01ca0adc26186aa80430014014800102960f940238075025e00ec038801100420dbc3fb4021804600a4000814b07ca0c040238075025e107401d807100220de401f807700e615fc07280f100de1be436582850692048c059870103fa04fc19f40058096008c014800102960f94180804700ea04bc20e803b00e200441bc803f002a07c4042857f0072034c00287590e721d3416083ef050a0adc01082cb04b603a424c812b0e2e11143a2805d102207f40a6810f00aa03e2002c0390096008c01480010976052c1f28301008e01d4097841d007601c40088379007e00540f88085023e0d24027800500b61e5c3eb86b90042029c07887b104a602e43d480a308ce119439984450896132c02e808b01ce1fb2002c001097600a4023808502960f940f88015060201d4097841d007601c40088379007e013c0118349023e034c01c804b058210f4026844b089e02740028465092e11cc25f810f004e1ac4355828500c1009e014800102960f940238075025e107401d807100220de401f802705e621d2013c00101e200a40238075025e00ec038814b07ca00441bc841d060215fc25d81cb0082014400f871f00561ca40c58594804700540148001008e0214180857f0976009c01c87e1004603c434787910ea61eb43f5804b023e094c02482c108f6062c3b94023800212ec34787e1004e00540148001008e01d4097803b00e2052c1f2801106f210740f880850afe012c02b86a30eb2027c160843d025604b43a280230ea9015e3f08027007200a400084bb02960f94180804700ea04bc20e803b00e200441bc803f002a07c4042811f009e1ae435886ab05820adc01084af03161a9a027c11f0096027c06a843d0582016a011c1fd027e008c308403f82960dc40b387f703ce0bc2013c00106021e440148001008e01d4097803b00e2052c1f2801106f2107425d802703120cec0ec81cb10f604fc01f80e502661ad4347877301121cb201fc67303161b52013c6ff00020c042bf84bb0402039407682b10d6a1a3c3df8753022e212200ac0010602005200fc14b005200041f2804700ea04bc20e857f0402) (ReplayFast.packedGroup 6 0x205c2f18893004a173c2da80fd063900ee18680110006005421d803b085201340528435102e214c446809b0b9e0f0c40e834b04c2009404e832b10ca054425884810c5602d416a8027907e178a00fc01f004d01a640b88910542178a017c8a30c2900b6016802f0b4901963b482170f61007e00f80d080c7000c0f0404783da011a021c7670eca0a3c335403380060852011c1570991008603d81a710f9004e0668838800f0c242de400380ba000c03040058c7e08c2001c003000e1402001c00306ba00cc00180070426004c01187fb004202d405f80c9019a135400d8151000a183442983bd078a00ae40d881700862242011c013085a000c0e5835d04261fec3af88a101c60d42009c04100560544001842d000e0d74006806301920334043835d00460f141ae8281052e004a031c0030396084c0f540138026206a015c00304261352011c391076600ac0dd8022808b01f42a2402387c60f443d04003800e000c27484ef044213d2001c88d085a2074020800700ca148c216835d02c6190404f8853000601a41c783c50046018c02c8045085e1512022c17f02f6060433f867d0cca20044148045105501a604f864100ca148c217854500d2206c24583c500c6099c041406986ba058c1a8803f014a01a4130806306d2016404984b9052611dc332817d031d000e0038523000610bc03b83a70a89000e4298007013e19040328523085e01dc001881b09160994041c89706d1000e2918077085a0d740b183c500c6020c131805905761a0414783510006199204fc519044215aa021c607013d004e03c80910086004c03b4091863e177a021c6130c66196c009c3950085002630a82670c49001e0048007002602a41ae81650b7a0242004c35d0012161c019c5e70b5a069c2de8033025d002600480ad878a214a055c40f0825002600c80090b0e21ec04e8151085210d440d85cf0bc2099c28e85aa8013084c004843b01520d7440e8163013902a61e38850814f217440b40a584de00fa051c3c10021028613e8168813b01740128429013a084c04484d50a45027e13382ee813b027421a8072813b02742de8088813b022400c8429013a02ec21a88530bd20f1c2b6809f10d2134c05a84b7092a20fc44e85e3077a0a8440b409f84c2098c04d804c813b022400c8429017610d440d876304ce151c0aa8866813700fc216409382ae016434140638126018a001c0ef000502661338368812f0fcc1de83e8812708f43fe40918122089c11184e2812313b411284e4802b10a421a8014811f1d8c2c2408d87862142045c3c3076d02260088087877a214a03ec42f0abd00ae03e80ac800b0014015408380d20d4203ec07d0c0201f4041408580b20a8444f405f80be00dc0f74083835a15aa040c267063901fe2fe881a80f708c409a824880f317dc217865a80ef10a42e2406d80ee0a2c03687d480ef0a1c3f4406d850a1f92030c02511490026066800903d5015e07182fe80ab0dc41da405380a61eb2014c0290f5d014e435866c8087099428e861e807f0a5c17c4011807e205c42883c510a210d4008843b00aa2074029855900760f0c02140538666014c199834d02be222c075879e80ab214421a804100760f0c214818700f1010e214881b0be617a42e785e30a6a099c16982a1096212dc2b9862b092a0ae418a4041878e214a008c43510a20f0c008401580aa206a008c0110852010a008c0250082005420a803b0862018400a804100da10a420a803b1036015c1aa84b310ba18641e285c9060e0042036c431082a00ec1e380618ba6177403d830700c1015e267842300ab0c1c2f04041802a10ec20a803b019a0bd417c82cf04c2015402081c90116032a020c2130952010202ac025019a105417c842904c200ec43284b1096a18ac26884230a5e033402585af05ea0b3c1a5832b0bc60154036831a80ab178c16a85ce802b085400a805100aa15f428885d100ee02dc24184a500ad015600a803b111a0d540e2836502aa14e402a853a80ef15f428885770ba1005610a841500760054026808500ee0c3421184cf08fe020c05a807f01020092042c431082a022404280b505ea0be41678261011902160448415010e021404783c70bdd023e1aa836306be12f2042c415097212d424284d10109021e20a847d099a02160ee8423061a15ea00ac0510876105401d8085002a0bd417c82cf04c2023403fc1c51119005605a80150a2215a403f8351052e120c09e826f08c6046402c85ca802b02d40438297096e12e41378463090a077428285610af20d4402c8014810b10c420a808505ea0be4167826101120236012808b86aa10e2044c1c5078e1602042c0b5010a0094043c86504c20a5a042c4b9090a020e0ee888c81030d5425984c710ca0b3c1ff407f83ba15f203dc423060e152a03cc429111a0094255856c80ef15ec2b384ab0bb501d60ed83f70845009e01381e8802301d40a985650022158a03ac539002214da039c4290b9d00ce20d803280e3089431a4061899e13341aa82d10386128a02fc035050101761e1885280b701ec03c40578bb60bb42e8403b8076214202ac30705a20862029c3250a1a057a028c81d0875010e2988547043e168a020c21f043a14ca01fc4350852168a01dc3c300c100c6107828080530a443d5401990a20f0c00c4025886a)) (q (ReplayFast.packedGroup 5 0xd9c25383fb1135003e216885306ba21042f1802310360b4c1e28039009200741de83af052a205c1a585e505020d54195800f01f501264298023103621042f183c500720124022839707360132011c55910a621042f18053111a019c1e2805b008217f402b803f04c2007401184b9090a07840ef852307fa10bc031405b90360b4c02d4067816a20dc40d80b700cb20744494057906e0d4416b841b00ad018e1a98023096212e420c848500c6141a02dc3bd005501560a9804480a70d7442983c7007e054c000842f002d01461e28038809b0ef440b400385a60202000c0010005012e000806880130004004403f800215c2015c001005500ee00080908073000444840378002122a01ac0010b6500c60008600805300042e64025800215aa00fc0010c09006e000858c80330004289401780021512008c2d90bc50006046802500220f0400f80190002133c2598017003602740a880a68037006c00883c70782197a00dc01f0002133c25980190036031c432401f8146004200dc0891036006400084cf0966006c0a88099086a005c039401b802e014404e4017879a0042009c3230bc500460448001099e12cc00c8011086a10a42b685ff10be151a008c3bd10a1002e0ab81e0800f11042ef400584c2098c01f804e8007157c0a98654800310a421a84330bda214400c8003000210d40558423077a0042000c851078610d421485f30002019c2eb831301be013440e800b0bf20d4c00380128003019c21a8019000610a421184110bf221441e185f3000a107c1e1800103960ebc31383c50bca00c2009c42d10a6207421a83c30be6223404780710a8d002e1e18861078a189c12c803701390016446889900250006000861b009a00061148003000a0a2426a8005039600043fd80e5114201b404583b4800b001411481cb001603940f5400b800608a402940058396000c1148017083a001400587ff007607a402a8028801708a41038017083a072c00181e900aa00040144005802e107411481cb0016006c00282068037005c20e82290bb2015400e80030406019400d803b0ca2025c1f3401b8452000c014400b8036002a00bc2290396040c106805b002e1764107814b0071005e0818229039608340d387ff101600ec07a80cd006a025410783c904f5002e00b800b0aa608a443d84a90f3e007c13f404580de0112024c32b0695011e305887280772054023402d805a01aa010c1f703f1007603c8435003a01e200ac1cd0041004e00c8003084601d41fa88628023004421a84408023004400a830d0076012c066887b0452012417a82f90f3e054416782610852013400985af086a) (q (ReplayFast.packedGroup 4 0xd2007c01f08560ef4018400d815a00a42168025110200cc000806110a600140ab80ad077a205c011800f0901002e27081ab0089002642784b10972136c23b802680070044009400190a600340048001111a206c21780030786148c2538061090a010430b803f0036002a001c42d000600ec0108064801b206c0208049000e0b440128001110200241e180610c2e055c01b8897003a0bba004c81b07860184133805080030f1c1e280450c2e00041e180611036002401480250032099c02c8153000600ec20b82d1008600b40e683bd102e00ac1aa8873016a12c42d2879f097a00341198015100e017c01e85070d0a07d4338404382a6016401a804d030a011a004c42f0003185c022814f0a2e00bc02c801f03560f0c03080010012138401cc3550099008605b8042802b008400a4003800600e2024c05d0091012e000814e8093000c030404385a20bba01cc3c300c1006e00d80b70a2d009e21383b90319008e1aa803f00aa00e40428892801f02d4013400390a6014c216800f009e0d7401183bd102e213c25b84950092178c1e280390096000c40d85fd008220dc1a8803f01de22740218893019e0282001c02300a6213c25b8355113e1294258862b085a137431b80030656045443f4049908210b2011c00f009e0984132807e803b) (ReplayFast.packedGroup 2 0x42983c3000610bc30b851700c202b40178003000210b400280070082053c02580590015001e429803900c1000e42983c7085a20740128061015a00a40008049000e007c20b801900b210b4006801702a60014007881706aa213c011889f09720a7c23b8003031a0cac0c28009046e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13269 : (runProg 6 (evenMask 217) (s13269,get4 s13269 0) p13269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h35 h64 h76 h84 h85 h96 h99 h104 h108 h118 h124 h127
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have good : Claims4 f s13269 := ⟨⟨⟨⟨⟨(R u1 Z10 1),Z1384,(R u121 Z2955 121),(R (R Z5650 u96 96) u124 124)⟩,⟨(R u71 Z332 71),Z1763,Z3568,(R Z6955 u108 108)⟩,⟨Z625,(R (R Z2240 u99 99) u108 108),(R (R Z4732 u124 124) u127 127),(R (R Z7275 u35 35) u99 99)⟩,⟨Z990,Z2657,(R Z5349 u96 96),(R Z7693 u108 108)⟩⟩,⟨⟨(R u1 Z42 1),Z1405,Z3091,(R Z5772 u124 124)⟩,⟨(R u1 Z392 1),Z1879,Z3696,(R Z7063 u104 104)⟩,⟨(R u7 Z713 7),Z2336,(R Z5084 u84 84),(R Z7340 u85 85)⟩,⟨(R u7 Z1145 7),Z2679,(R (R Z5441 u96 96) u124 124),Z7732⟩⟩,⟨⟨Z141,Z1574,Z3341,(R Z5846 u127 127)⟩,⟨(R u76 Z470 76),(R u7 Z1987 7),Z3825,Z7179⟩,⟨(R Z780 u12 12),Z2454,(R (R Z5123 u84 84) u96 96),Z7443⟩,⟨(R (R Z1234 u84 84) u96 96),(R u126 (R u118 Z2807 118) 126),(R Z5591 u96 96),(R (R Z7780 u35 35) u99 99)⟩⟩,⟨⟨Z271,Z1712,Z3443,(R (R Z5871 u124 124) u127 127)⟩,⟨Z545,(R u121 Z2123 121),Z4056,(R Z7244 u108 108)⟩,⟨(R Z911 u84 84),Z2576,(R Z5195 u96 96),(R Z7482 u104 104)⟩,⟨(R (R Z1314 u30 30) u58 58),Z2858,(R (R Z5624 u96 96) u127 127),(R (R (R (R Z7823 u35 35) u99 99) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1389,(R u121 Z2962 121),Z5665⟩,⟨(R u7 Z337 7),Z1831,Z3611,(R (R Z6985 u35 35) u99 99)⟩,⟨Z649,Z2247,(R Z4953 u96 96),(R Z7284 u104 104)⟩,⟨Z1076,(R Z2663 u99 99),(R Z5413 u124 124),Z7702⟩⟩,⟨⟨(R u65 Z64 65),(R u76 Z1423 76),(R u64 (R u62 Z3265 62) 64),(R Z5794 u124 124)⟩,⟨(R u65 Z422 65),Z1921,Z3733,Z7119⟩,⟨(R u7 Z720 7),(R Z2347 u125 125),(R Z5093 u84 84),(R (R Z7377 u35 35) u99 99)⟩,⟨(R u71 Z1174 71),Z2684,(R Z5497 u124 124),(R (R Z7741 u35 35) u99 99)⟩⟩,⟨⟨Z194,(R (R Z1604 u96 96) u127 127),Z3376,(R (R Z5852 u124 124) u127 127)⟩,⟨(R u76 Z480 76),(R u71 Z2023 71),Z3840,Z7193⟩,⟨(R Z808 u96 96),Z2472,(R (R Z5146 u84 84) u124 124),(R Z7457 u108 108)⟩,⟨(R u57 Z1248 57),(R u126 (R u118 Z2815 118) 126),(R Z5599 u96 96),(R Z7789 u104 104)⟩⟩,⟨⟨Z297,Z1739,Z3471,(R Z6760 u108 108)⟩,⟨(R u76 Z577 76),Z2151,(R (R Z4184 u84 84) u124 124),(R Z7253 u108 108)⟩,⟨Z915,(R (R Z2586 u54 54) u58 58),(R Z5241 u96 96),(R (R Z7590 u35 35) u99 99)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z2877 u127 127),(R Z5635 u96 96),(R (R (R Z7828 u35 35) u99 99) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1393,(R u57 Z3020 57),(R Z5691 u124 124)⟩,⟨(R u7 Z344 7),Z1837,Z3665,(R (R Z7020 u35 35) u99 99)⟩,⟨Z653,Z2254,(R Z4985 u96 96),(R Z7289 u108 108)⟩,⟨Z1114,Z2667,Z5424,(R (R (R Z7714 u35 35) u99 99) u108 108)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1495 u85 85) u94 94) u125 125),(R u64 (R u62 Z3275 62) 64),(R Z5815 u127 127)⟩,⟨(R u65 Z431 65),Z1925,Z3775,(R (R Z7145 u35 35) u99 99)⟩,⟨(R u71 Z740 71),Z2413,(R (R Z5101 u84 84) u127 127),(R (R Z7381 u35 35) u99 99)⟩,⟨Z1200,Z2704,(R Z5515 u96 96),(R (R Z7753 u35 35) u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1614,Z3390,(R Z5860 u124 124)⟩,⟨Z491,(R u57 Z2086 57),Z3862,Z7199⟩,⟨Z864,(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R (R Z5182 u84 84) u127 127),(R (R (R Z7469 u35 35) u99 99) u104 104)⟩,⟨(R u121 Z1271 121),Z2826,(R Z5611 u96 96),(R (R (R Z7798 u35 35) u99 99) u104 104)⟩⟩,⟨⟨(R u71 Z318 71),Z1750,Z3509,Z6909⟩,⟨(R u76 Z586 76),Z2171,(R Z4459 u96 96),(R Z7260 u104 104)⟩,⟨Z961,Z2602,(R (R Z5312 u124 124) u127 127),(R (R (R (R Z7668 u35 35) u85 85) u99 99) u104 104)⟩,⟨Z1341,Z2897,(R (R Z5641 u96 96) u124 124),(R (R Z7833 u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1398,(R u57 Z3033 57),Z5758⟩,⟨(R u71 Z366 71),(R (R Z1868 u99 99) u108 108),Z3690,Z7042⟩,⟨(R (R Z678 u30 30) u46 46),Z2310,(R (R Z5071 u84 84) u124 124),Z7304⟩,⟨(R u7 Z1132 7),Z2671,(R Z5434 u96 96),(R (R Z7723 u104 104) u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1554,(R u64 (R u62 Z3279 62) 64),(R Z5836 u127 127)⟩,⟨(R Z461 u12 12),(R (R Z1949 u46 46) u54 54),Z3783,(R (R Z7157 u35 35) u99 99)⟩,⟨(R u71 Z749 71),Z2449,(R (R Z5117 u84 84) u96 96),(R (R Z7437 u35 35) u99 99)⟩,⟨(R (R Z1229 u84 84) u96 96),Z2735,Z5556,Z7767⟩⟩,⟨⟨Z267,(R u65 Z1694 65),Z3424,(R Z5866 u124 124)⟩,⟨(R Z518 u12 12),(R u121 Z2115 121),Z3875,(R Z7237 u85 85)⟩,⟨Z895,(R u121 Z2547 121),(R (R Z5188 u84 84) u124 124),(R (R Z7473 u35 35) u99 99)⟩,⟨Z1288,Z2848,(R Z5618 u96 96),(R (R (R Z7818 u35 35) u99 99) u104 104)⟩⟩,⟨⟨(R u71 Z324 71),Z1755,Z3548,(R Z6920 u85 85)⟩,⟨(R (R u76 Z595 76) u108 108),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z4468 u96 96) u127 127),(R (R Z7265 u35 35) u99 99)⟩,⟨(R Z968 u84 84),Z2643,(R Z5341 u96 96),(R (R (R Z7678 u85 85) u104 104) u108 108)⟩,⟨Z1372,(R u57 Z2945 57),(R (R Z5646 u96 96) u127 127),Z1372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1385,(R u121 Z2956 121),(R (R Z5651 u96 96) u127 127)⟩,⟨(R u71 Z333 71),Z1818,Z3569,Z6957⟩,⟨Z632,Z2243,(R (R Z4919 u84 84) u124 124),(R (R Z7276 u35 35) u99 99)⟩,⟨Z994,(R Z2660 u99 99),(R (R Z5350 u96 96) u124 124),Z7696⟩⟩,⟨⟨(R u1 Z44 1),Z1407,(R Z3095 u58 58),(R Z5786 u124 124)⟩,⟨(R u1 Z398 1),Z1894,Z3708,(R (R Z7075 u35 35) u99 99)⟩,⟨(R u7 Z714 7),(R (R Z2342 u110 110) u125 125),(R (R Z5086 u84 84) u124 124),(R (R Z7346 u35 35) u99 99)⟩,⟨(R u71 Z1161 71),Z2680,(R (R Z5442 u96 96) u127 127),(R Z7736 u104 104)⟩⟩,⟨⟨(R u76 Z182 76),Z1578,Z3372,Z5847⟩,⟨(R u76 Z477 76),(R u7 Z1993 7),Z3830,(R Z7183 u104 104)⟩,⟨(R Z783 u12 12),Z2459,(R (R Z5124 u84 84) u96 96),(R Z7449 u108 108)⟩,⟨Z1235,(R u126 (R u118 Z2809 118) 126),(R Z5592 u96 96),(R (R Z7781 u35 35) u99 99)⟩⟩,⟨⟨Z294,Z1724,Z3456,(R (R Z5872 u124 124) u127 127)⟩,⟨(R u76 Z573 76),(R u121 Z2125 121),(R Z4128 u84 84),Z7245⟩,⟨(R Z912 u84 84),(R (R Z2581 u54 54) u58 58),(R Z5236 u96 96),(R Z7483 u108 108)⟩,⟨Z1316,(R Z2872 u127 127),(R (R Z5630 u96 96) u124 124),(R (R (R Z7824 u35 35) u99 99) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1390,(R u121 Z2963 121),(R Z5670 u124 124)⟩,⟨(R u7 Z338 7),Z1832,Z3613,(R (R Z7009 u35 35) u99 99)⟩,⟨Z650,Z2248,(R Z4965 u127 127),(R Z7285 u104 104)⟩,⟨Z1079,(R Z2664 u99 99),(R Z5415 u124 124),(R (R Z7705 u35 35) u99 99)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1442 u84 84) u96 96) u124 124),(R u64 (R u62 Z3266 62) 64),Z5799⟩,⟨(R u65 Z424 65),Z1922,Z3738,(R (R Z7121 u35 35) u99 99)⟩,⟨(R u7 Z722 7),Z2401,(R Z5095 u84 84),(R (R (R Z7378 u35 35) u99 99) u104 104)⟩,⟨Z1193,Z2686,(R Z5498 u127 127),(R (R (R Z7749 u35 35) u99 99) u104 104)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1611,Z3382,Z5854⟩,⟨(R u76 Z481 76),Z2053,Z3854,(R (R Z7195 u35 35) u99 99)⟩,⟨(R u65 Z840 65),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R Z5178 u84 84),Z7458⟩,⟨(R u121 Z1265 121),(R u126 (R u118 Z2816 118) 126),(R Z5602 u96 96),(R Z7791 u108 108)⟩⟩,⟨⟨Z298,Z1740,Z3472,(R (R Z6799 u35 35) u99 99)⟩,⟨(R u76 Z578 76),(R (R Z2157 u46 46) u58 58),Z4212,Z7254⟩,⟨(R Z916 u84 84),Z2590,(R (R Z5245 u96 96) u124 124),(R (R (R Z7636 u35 35) u85 85) u99 99)⟩,⟨(R (R Z1337 u94 94) u122 122),Z2884,(R (R Z5636 u96 96) u124 124),(R (R (R Z7829 u35 35) u99 99) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1394,(R u57 Z3021 57),(R (R Z5707 u124 124) u127 127)⟩,⟨(R u71 Z361 71),Z1860,Z3670,(R (R Z7021 u35 35) u99 99)⟩,⟨Z654,Z2256,(R (R Z4989 u96 96) u124 124),Z7291⟩,⟨(R u118 Z1115 118),Z2668,Z5425,(R (R Z7715 u35 35) u99 99)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1498 u85 85) u94 94) u125 125),(R u64 (R u62 Z3276 62) 64),(R (R Z5816 u124 124) u127 127)⟩,⟨Z436,Z1928,Z3776,(R (R (R Z7153 u35 35) u99 99) u104 104)⟩,⟨(R u71 Z742 71),Z2428,(R (R Z5102 u84 84) u96 96),(R (R Z7382 u35 35) u99 99)⟩,⟨Z1203,(R (R Z2714 u84 84) u124 124),(R (R Z5519 u96 96) u124 124),(R (R Z7759 u104 104) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1623,Z3413,(R Z5861 u127 127)⟩,⟨Z493,(R u57 Z2089 57),Z3864,Z7201⟩,⟨Z877,(R u57 Z2509 57),(R Z5184 u84 84),(R (R (R Z7470 u35 35) u99 99) u108 108)⟩,⟨(R u121 Z1274 121),Z2827,(R Z5614 u96 96),(R (R (R Z7799 u35 35) u99 99) u108 108)⟩⟩,⟨⟨(R u71 Z320 71),Z1752,Z3524,(R (R Z6910 u35 35) u99 99)⟩,⟨(R u76 Z589 76),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z4462 u96 96) u124 124),(R Z7261 u108 108)⟩,⟨(R Z964 u84 84),(R u118 Z2605 118),(R Z5314 u96 96),(R (R (R (R Z7669 u35 35) u85 85) u99 99) u108 108)⟩,⟨Z1347,(R (R Z2929 u104 104) u128 128),(R (R Z5642 u96 96) u127 127),(R (R Z7843 u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1399,(R u121 Z3058 121),(R Z5759 u124 124)⟩,⟨(R u71 Z368 71),(R (R (R Z1869 u99 99) u104 104) u108 108),Z3691,(R Z7048 u104 104)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z2316 u46 46) u61 61),(R Z5073 u84 84),Z7306⟩,⟨(R u7 Z1137 7),Z2673,(R Z5436 u96 96),(R Z7724 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1557,(R u64 (R u62 Z3280 62) 64),(R (R Z5837 u124 124) u127 127)⟩,⟨(R Z464 u12 12),(R (R Z1950 u46 46) u54 54),Z3806,(R (R Z7163 u104 104) u108 108)⟩,⟨(R u71 Z751 71),(R Z2451 u127 127),(R (R Z5118 u84 84) u96 96),(R Z7439 u104 104)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z2740 u54 54) u61 61),(R Z5558 u127 127),(R Z7771 u104 104)⟩⟩,⟨⟨Z268,(R u65 Z1695 65),Z3425,(R (R Z5868 u124 124) u127 127)⟩,⟨(R u76 Z522 76),(R u121 Z2117 121),Z3880,Z7239⟩,⟨Z899,(R u121 Z2548 121),(R (R Z5190 u84 84) u124 124),(R (R Z7479 u104 104) u108 108)⟩,⟨(R (R Z1310 u30 30) u58 58),Z2849,(R Z5619 u96 96),(R (R (R Z7819 u35 35) u99 99) u108 108)⟩⟩,⟨⟨(R u71 Z325 71),Z1760,Z3550,(R (R Z6939 u35 35) u99 99)⟩,⟨(R (R u76 Z596 76) u108 108),Z2196,Z4469,(R Z7267 u104 104)⟩,⟨Z979,Z2646,(R Z5343 u96 96),(R (R Z7680 u85 85) u104 104)⟩,⟨Z1376,(R u57 Z2946 57),(R Z5647 u96 96),Z1376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1387,(R u121 Z2957 121),(R (R (R Z5652 u96 96) u124 124) u127 127)⟩,⟨Z334,Z1829,Z3570,Z6963⟩,⟨Z646,Z2244,(R Z4939 u96 96),(R (R Z7277 u35 35) u99 99)⟩,⟨Z1032,Z2661,(R (R Z5351 u96 96) u127 127),Z7697⟩⟩,⟨⟨(R u65 Z62 65),Z1409,Z3231,(R (R Z5788 u124 124) u127 127)⟩,⟨(R u65 Z418 65),Z1902,Z3713,(R Z7077 u104 104)⟩,⟨(R u7 Z716 7),(R (R Z2344 u110 110) u125 125),(R (R Z5087 u84 84) u127 127),(R Z7365 u104 104)⟩,⟨(R u71 Z1163 71),Z2681,(R Z5472 u127 127),(R Z7737 u108 108)⟩⟩,⟨⟨(R u76 Z185 76),(R Z1600 u96 96),Z3373,(R Z5850 u124 124)⟩,⟨(R u76 Z478 76),(R u7 Z1997 7),Z3833,(R Z7184 u108 108)⟩,⟨(R u76 Z797 76),Z2461,(R (R (R Z5125 u84 84) u96 96) u124 124),(R (R Z7454 u35 35) u99 99)⟩,⟨(R u57 Z1239 57),(R u126 (R u118 Z2812 118) 126),(R (R Z5596 u96 96) u124 124),(R (R Z7787 u104 104) u108 108)⟩⟩,⟨⟨Z295,Z1726,Z3469,Z6717⟩,⟨(R u76 Z574 76),(R u121 Z2126 121),(R (R Z4140 u84 84) u96 96),(R (R Z7250 u35 35) u99 99)⟩,⟨(R Z913 u84 84),(R (R Z2582 u54 54) u58 58),(R Z5237 u96 96),(R (R (R Z7547 u35 35) u99 99) u104 104)⟩,⟨Z1322,(R Z2873 u127 127),(R (R Z5631 u96 96) u127 127),(R (R (R Z7825 u35 35) u99 99) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1391,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5673⟩,⟨(R u7 Z342 7),Z1835,Z3620,(R (R (R Z7017 u35 35) u99 99) u104 104)⟩,⟨Z651,Z2250,(R Z4966 u96 96),(R Z7286 u104 104)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z2665 u99 99),(R (R Z5417 u124 124) u127 127),(R Z7707 u104 104)⟩⟩,⟨⟨(R u65 Z66 65),Z1447,(R u64 (R u62 Z3267 62) 64),(R Z5800 u124 124)⟩,⟨(R u65 Z428 65),Z1923,Z3756,(R Z7123 u104 104)⟩,⟨(R u7 Z723 7),Z2404,(R Z5096 u84 84),(R (R (R Z7379 u35 35) u99 99) u108 108)⟩,⟨Z1195,Z2695,(R Z5511 u96 96),(R (R (R Z7750 u35 35) u99 99) u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1612,Z3386,(R Z5855 u124 124)⟩,⟨(R u76 Z482 76),Z2055,Z3858,(R Z7197 u104 104)⟩,⟨(R u65 Z851 65),(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z5180 u84 84),(R (R Z7461 u35 35) u99 99)⟩,⟨(R u121 Z1268 121),(R u126 (R u118 Z2818 118) 126),(R (R Z5606 u96 96) u124 124),(R Z7793 u108 108)⟩⟩,⟨⟨(R u7 Z304 7),Z1741,Z3473,(R (R Z6841 u35 35) u99 99)⟩,⟨(R u76 Z580 76),(R (R Z2159 u46 46) u58 58),(R Z4264 u96 96),Z7256⟩,⟨Z917,Z2596,(R (R Z5246 u96 96) u127 127),(R Z7649 u85 85)⟩,⟨(R Z1338 u122 122),Z2885,(R (R Z5637 u96 96) u127 127),(R (R Z7831 u35 35) u99 99)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1395,(R u57 Z3022 57),(R (R Z5752 u124 124) u127 127)⟩,⟨(R u71 Z362 71),(R (R (R Z1865 u99 99) u104 104) u108 108),Z3677,(R (R Z7027 u104 104) u108 108)⟩,⟨Z657,Z2259,(R (R Z4990 u96 96) u127 127),Z7298⟩,⟨(R (R Z1123 u85 85) u94 94),Z2669,(R Z5429 u124 124),(R (R Z7716 u35 35) u99 99)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1499 u85 85) u125 125),(R u64 (R u62 Z3277 62) 64),Z5820⟩,⟨Z440,Z1931,Z3780,(R (R (R Z7154 u35 35) u99 99) u108 108)⟩,⟨(R u71 Z745 71),Z2432,(R (R Z5115 u84 84) u96 96),(R (R Z7388 u104 104) u108 108)⟩,⟨Z1205,(R (R Z2716 u84 84) u124 124),(R (R Z5520 u96 96) u127 127),(R Z7760 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u1 Z1666 1),Z3415,(R (R Z5862 u124 124) u127 127)⟩,⟨(R Z514 u12 12),(R u57 Z2095 57),Z3866,(R (R (R Z7231 u35 35) u85 85) u99 99)⟩,⟨Z879,(R u57 Z2512 57),(R (R Z5185 u84 84) u124 124),(R (R Z7471 u35 35) u99 99)⟩,⟨(R u121 Z1276 121),Z2830,(R (R Z5615 u96 96) u124 124),(R (R Z7801 u35 35) u99 99)⟩⟩,⟨⟨(R u71 Z321 71),Z1753,Z3525,(R Z6912 u104 104)⟩,⟨(R u76 Z593 76),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z4464 u96 96) u124 124),Z7262⟩,⟨(R Z966 u84 84),Z2613,(R Z5325 u124 124),(R (R (R Z7671 u35 35) u85 85) u99 99)⟩,⟨Z1355,(R u57 Z2939 57),(R Z5644 u96 96),(R (R Z7845 u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1401,(R u121 Z3059 121),(R Z5766 u124 124)⟩,⟨Z387,(R (R Z1870 u104 104) u108 108),Z3692,(R Z7049 u108 108)⟩,⟨(R u7 Z707 7),(R (R Z2320 u46 46) u61 61),(R (R Z5075 u84 84) u96 96),(R Z7333 u85 85)⟩,⟨(R u7 Z1139 7),Z2675,(R Z5437 u96 96),(R Z7725 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1560,Z3324,(R Z5842 u127 127)⟩,⟨(R u76 Z467 76),(R u7 Z1981 7),Z3823,Z7173⟩,⟨Z758,(R Z2452 u127 127),(R (R Z5120 u84 84) u96 96),(R Z7440 u108 108)⟩,⟨(R Z1231 u84 84),(R u126 (R u118 Z2800 118) 126),(R Z5576 u127 127),(R (R (R Z7777 u35 35) u99 99) u104 104)⟩⟩,⟨⟨Z269,(R u65 Z1703 65),Z3427,(R Z5869 u124 124)⟩,⟨(R u76 Z525 76),(R u121 Z2119 121),Z3881,(R (R Z7241 u35 35) u99 99)⟩,⟨Z908,Z2560,(R (R Z5191 u84 84) u127 127),(R Z7480 u104 104)⟩,⟨(R (R Z1311 u30 30) u58 58),Z2850,(R Z5622 u96 96),(R (R Z7821 u35 35) u99 99)⟩⟩,⟨⟨(R u71 Z327 71),Z1761,Z3563,Z6946⟩,⟨Z609,(R (R Z2237 u99 99) u108 108),Z4501,(R (R (R Z7273 u35 35) u99 99) u104 104)⟩,⟨Z987,Z2648,(R Z5346 u96 96),Z7688⟩,⟨Z1378,(R u57 Z2947 57),(R (R Z5648 u96 96) u124 124),Z1378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1388,(R u121 Z2961 121),Z5663⟩,⟨(R u7 Z336 7),Z1830,Z3609,(R (R (R Z6975 u35 35) u85 85) u99 99)⟩,⟨Z647,Z2245,Z4952,(R (R Z7283 u104 104) u108 108)⟩,⟨Z1046,(R Z2662 u99 99),(R Z5371 u124 124),(R Z7701 u108 108)⟩⟩,⟨⟨(R u65 Z63 65),Z1412,(R Z3237 u61 61),Z5793⟩,⟨(R u65 Z421 65),Z1920,Z3715,(R (R (R Z7111 u35 35) u85 85) u99 99)⟩,⟨(R u7 Z719 7),(R (R Z2346 u110 110) u125 125),(R (R Z5089 u84 84) u96 96),(R (R Z7370 u35 35) u99 99)⟩,⟨(R u71 Z1172 71),Z2682,(R Z5480 u127 127),Z7740⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z1603 u96 96) u127 127),Z3375,(R Z5851 u127 127)⟩,⟨(R u76 Z479 76),(R u71 Z2018 71),Z3835,Z7187⟩,⟨(R u76 Z802 76),Z2463,(R (R (R Z5126 u84 84) u96 96) u127 127),(R Z7456 u104 104)⟩,⟨(R u57 Z1242 57),(R u126 (R u118 Z2813 118) 126),(R (R Z5597 u96 96) u127 127),(R Z7788 u104 104)⟩⟩,⟨⟨Z296,Z1729,Z3470,(R Z6744 u108 108)⟩,⟨(R u76 Z575 76),(R u121 Z2128 121),(R Z4179 u84 84),(R Z7252 u104 104)⟩,⟨(R Z914 u84 84),(R (R Z2585 u54 54) u58 58),(R Z5238 u96 96),(R (R (R Z7548 u35 35) u99 99) u108 108)⟩,⟨Z1328,(R Z2876 u127 127),(R Z5632 u96 96),(R (R (R Z7826 u35 35) u99 99) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1392,(R u57 Z3019 57),(R Z5678 u124 124)⟩,⟨(R u7 Z343 7),Z1836,Z3663,(R (R (R Z7018 u35 35) u99 99) u108 108)⟩,⟨Z652,Z2253,(R Z4978 u127 127),(R Z7287 u108 108)⟩,⟨(R (R Z1102 u30 30) u54 54),Z2666,Z5421,(R (R (R Z7713 u35 35) u99 99) u104 104)⟩⟩,⟨⟨(R u65 Z67 65),Z1461,(R u64 (R u62 Z3268 62) 64),(R Z5814 u124 124)⟩,⟨(R u65 Z430 65),Z1924,Z3763,(R Z7140 u104 104)⟩,⟨(R u71 Z739 71),Z2407,(R (R Z5100 u84 84) u124 124),(R (R Z7380 u35 35) u99 99)⟩,⟨Z1197,Z2698,(R Z5514 u96 96),(R (R Z7752 u35 35) u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u64 Z1613 64),Z3388,(R Z5856 u127 127)⟩,⟨Z485,Z2083,Z3859,(R Z7198 u108 108)⟩,⟨(R u65 Z853 65),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R Z5181 u84 84) u124 124),(R Z7463 u104 104)⟩,⟨(R u121 Z1270 121),Z2825,(R (R Z5607 u96 96) u127 127),Z7795⟩⟩,⟨⟨(R u7 Z317 7),Z1749,Z3475,Z6906⟩,⟨(R u76 Z583 76),(R (R Z2161 u46 46) u58 58),(R Z4308 u124 124),(R (R Z7258 u35 35) u99 99)⟩,⟨Z958,(R u118 Z2599 118),(R Z5310 u124 124),(R (R (R Z7660 u35 35) u85 85) u99 99)⟩,⟨(R (R Z1339 u94 94) u122 122),Z2888,(R Z5640 u96 96),(R (R Z7832 u35 35) u99 99)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1396,(R u57 Z3030 57),Z5754⟩,⟨(R u71 Z365 71),(R (R (R Z1866 u99 99) u104 104) u108 108),Z3689,(R Z7029 u104 104)⟩,⟨Z663,Z2295,(R (R Z5056 u124 124) u127 127),(R (R Z7300 u35 35) u99 99)⟩,⟨Z1129,Z2670,(R Z5433 u96 96),(R (R Z7717 u35 35) u99 99)⟩⟩,⟨⟨(R u65 Z71 65),Z1553,(R u64 (R u62 Z3278 62) 64),(R Z5821 u124 124)⟩,⟨Z459,Z1937,Z3782,(R (R Z7156 u35 35) u99 99)⟩,⟨(R u71 Z746 71),Z2434,(R (R Z5116 u84 84) u96 96),(R Z7390 u104 104)⟩,⟨Z1206,(R (R Z2717 u84 84) u124 124),(R Z5550 u127 127),(R Z7761 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u65 Z1692 65),Z3422,(R Z5864 u124 124)⟩,⟨(R Z515 u12 12),(R u121 Z2112 121),Z3868,(R (R Z7233 u85 85) u104 104)⟩,⟨Z882,(R u121 Z2535 121),(R (R Z5186 u84 84) u127 127),(R (R Z7472 u35 35) u99 99)⟩,⟨(R u121 Z1277 121),Z2836,(R (R Z5616 u96 96) u127 127),(R (R Z7802 u35 35) u99 99)⟩⟩,⟨⟨(R u71 Z322 71),Z1754,Z3534,Z6916⟩,⟨(R (R u76 Z594 76) u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z4466 u96 96) u127 127),Z7264⟩,⟨(R Z967 u84 84),Z2620,(R Z5326 u127 127),(R (R (R Z7672 u35 35) u85 85) u99 99)⟩,⟨Z1369,(R u57 Z2941 57),(R (R Z5645 u96 96) u124 124),Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1403,(R u121 Z3060 121),Z5771⟩,⟨(R u1 Z389 1),Z1871,Z3694,Z7052⟩,⟨(R u7 Z710 7),Z2332,(R Z5077 u84 84),(R (R (R Z7336 u35 35) u85 85) u99 99)⟩,⟨(R u7 Z1143 7),Z2677,(R Z5440 u96 96),(R Z7727 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1566,Z3326,Z5844⟩,⟨(R u76 Z469 76),(R u7 Z1986 7),Z3824,Z7177⟩,⟨(R Z779 u12 12),(R Z2453 u127 127),(R (R Z5121 u84 84) u96 96),Z7441⟩,⟨(R (R Z1233 u84 84) u96 96),(R u126 (R u118 Z2803 118) 126),(R Z5589 u96 96),(R (R (R Z7778 u35 35) u99 99) u108 108)⟩⟩,⟨⟨Z270,(R Z1706 u99 99),Z3441,(R Z5870 u127 127)⟩,⟨(R u76 Z529 76),(R u121 Z2121 121),(R Z3922 u96 96),(R Z7243 u104 104)⟩,⟨Z910,Z2563,(R (R (R Z5192 u84 84) u124 124) u127 127),(R Z7481 u104 104)⟩,⟨(R (R Z1313 u30 30) u58 58),Z2857,(R (R Z5623 u96 96) u124 124),(R (R Z7822 u35 35) u99 99)⟩⟩,⟨⟨(R u71 Z330 71),Z1762,Z3564,Z6948⟩,⟨Z620,(R (R Z2239 u99 99) u108 108),(R (R Z4730 u124 124) u127 127),(R (R (R Z7274 u35 35) u99 99) u108 108)⟩,⟨Z988,Z2652,(R Z5348 u96 96),(R Z7692 u104 104)⟩,⟨Z1381,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5649 u96 96) u127 127),Z1381⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13269 ok13269)
