import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s37416 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260711) (lf 1103512764146368586) (lf 155653)) (node (lf 10773132750418740527108) (lf 116557293158484) (lf 93469226123296) (lf 10773132750418740527108)) (node (lf 35738356162593) (lf 8633913996089433210934) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321437) (lf 1053967664647323748) (lf 15101321437) (lf 15101321437))) (node (node (lf 42334217805837) (lf 3359067) (lf 96766150443016) (lf 42334217805837)) (node (lf 129205167038635) (lf 136347495825419) (lf 101166881374256) (lf 129205167038635)) (node (lf 50032947060803) (lf 864793391492759610) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500738633) (lf 16442818572) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12147990677) (lf 1035913685531148316) (lf 6789194529629104635916) (lf 12147990677)) (node (lf 3959840803) (lf 1116978477548830748) (lf 3959840803) (lf 3959840803)) (node (lf 16040714443) (lf 1116998268758130752) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 1130534358689366042) (lf 974947) (lf 974947))) (node (node (lf 103914386186389) (lf 1035930178205564986) (lf 8560036930209727168534) (lf 103914386186389)) (node (lf 16711622839) (lf 7527091336166825705524) (lf 16711622839) (lf 16711622839)) (node (lf 16711950549) (lf 9150593983432754987092) (lf 16711950549) (lf 16711950549)) (node (lf 1126034063100707004) (lf 1103496269324222506) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 1335431) (lf 3424565) (lf 6124949611188743929864) (lf 1335431)) (node (lf 125905692565637) (lf 1117010364661170262) (lf 8191291205416773091360) (lf 125905692565637)) (node (lf 1597507) (lf 7896107283534492270646) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1130480481410842632) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187975) (lf 3408231) (lf 130851011411976) (lf 1187975)) (node (lf 1351104630041640972) (lf 8486313007608072929308) (lf 122058139484216) (lf 1351104630041640972)) (node (lf 129206509461699) (lf 981886980865081402) (lf 129206509461699) (lf 129206509461699)) (node (lf 61030076604459) (lf 1130500273425743892) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805764245) (lf 1008900883859898412) (lf 111060070252556) (lf 10805764245)) (node (lf 1387139475112869908) (lf 8412535047308448284716) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 123709085556881) (lf 8412724213885960978504) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056419) (lf 1130534359092019232) (lf 2056419) (lf 2056419))) (node (node (lf 10671579287) (lf 1053947875249963072) (lf 7674728322658879438870) (lf 10671579287)) (node (lf 1414164371814563866) (lf 7896071253637961613364) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558295504352788506) (lf 981902374027870294) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162371) (lf 1103496269726875696) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 8191029983444245594120) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 123154362925152) (lf 107763145932836) (lf 8486322024707295297670)) (node (lf 55530236715013) (lf 963870384271835190) (lf 55530236715013) (lf 55530236715013)) (node (lf 1603336999258325028) (lf 1103486371437723656) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 11879456909) (lf 3424627) (lf 6272568601973985820684) (lf 11879456909)) (node (lf 8707709974640019669132) (lf 8633941003393546321948) (lf 7674755369545411149892) (lf 8707709974640019669132)) (node (lf 1495239061920055308) (lf 1116994970223247418) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906676941) (lf 1130494776001740822) (lf 15906676941) (lf 15906676941))) (node (node (lf 1319049) (lf 1035926879670681652) (lf 7010483405318030360596) (lf 1319049)) (node (lf 65424633159703) (lf 9150485875051465343020) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916739) (lf 1053952272424058952) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 1103503965503078436) (lf 8523800679) (lf 8523800679))) (node (node (lf 12953329823) (lf 1035937874518523976) (lf 8560027925209495666714) (lf 12953329823)) (node (lf 12685107357) (lf 8265105214304626065460) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 1117010363386036310) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 1130525564609478712) (lf 3178765) (lf 3178765)))) (node (node (node (lf 17716813828) (lf 3457357) (lf 7674566185375712411656) (lf 17716813828)) (node (lf 15637717129) (lf 1117018061242564708) (lf 114360350015526) (lf 15637717129)) (node (lf 44535120437257) (lf 8634112154473037873206) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407277777063) (lf 1130488178260787212) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161191059) (lf 3441023) (lf 87970325725196) (lf 14161191059)) (node (lf 1369155863667154988) (lf 981870489130188828) (lf 8781695136252470034526) (lf 1369155863667154988)) (node (lf 8117504253868195217548) (lf 981890279399964736) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877774) (lf 1130534358420930582) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 6862900449933387776138) (lf 100064887177270) (lf 111060607123476) (lf 6862900449933387776138)) (node (lf 9076653868811560468630) (lf 9150593961442522431532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 1035940071998275660) (lf 1761367) (lf 1761367)) (node (lf 16712130793) (lf 1103496269055787046) (lf 16712130793) (lf 16712130793))) (node (node (lf 2886000675) (lf 1026932874555457612) (lf 8560117997202043240474) (lf 2886000675)) (node (lf 1432213954964701238) (lf 1026919679543509044) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 123710025195735) (lf 8634103170363527299168) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277079) (lf 1103509465208782916) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286731) (lf 3244331) (lf 1130531063778312272) (lf 286731)) (node (lf 11611185315) (lf 1117009265149542484) (lf 101165807632416) (lf 11611185315)) (node (lf 4362543153) (lf 7379562420672666271798) (lf 4362543153) (lf 4362543153)) (node (lf 15101305041) (lf 125352782200932) (lf 15101305041) (lf 15101305041))) (node (node (lf 9887797121271134789642) (lf 3490139) (lf 8191183105831576469512) (lf 9887797121271134789642)) (node (lf 8633859947400709554314) (lf 9329164400) (lf 130853695766576) (lf 8633859947400709554314)) (node (lf 58829979607107) (lf 8043699252721969889338) (lf 58829979607107) (lf 58829979607107)) (node (lf 136904835916005) (lf 1130525561656688652) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1237015) (lf 85770362912779) (lf 101164465455116) (lf 1237015)) (node (lf 12148170915) (lf 8043591158634331406380) (lf 12148170915) (lf 12148170915)) (node (lf 53331750395977) (lf 9150503904843137646664) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 1130494776672829472) (lf 811059) (lf 811059))) (node (node (lf 103914386137229) (lf 102263910432826) (lf 96767089967126) (lf 103914386137229)) (node (lf 1515701) (lf 8264961099116549947444) (lf 1515701) (lf 1515701)) (node (lf 2040021) (lf 9150611997831264501844) (lf 2040021) (lf 2040021)) (node (lf 69826438225983) (lf 1103509463463952426) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597579) (lf 3359031) (lf 7674476113383164837896) (lf 1597579)) (node (lf 161631833481250) (lf 1053962168901124186) (lf 6789167521225479897124) (lf 161631833481250)) (node (lf 14161584323) (lf 8486421108292781178934) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 1130485978969063432) (lf 15772475619) (lf 15772475619))) (node (node (lf 1302667) (lf 3359083) (lf 8191291192222633558024) (lf 1302667)) (node (lf 103915460059301) (lf 7379517370382741323804) (lf 8191264197013148352568) (lf 103915460059301)) (node (lf 8634004080183119200394) (lf 8486511182484352008250) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630361895557480490) (lf 16442884116) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10805764233) (lf 1053936880133685292) (lf 8560226075896518934540) (lf 10805764233)) (node (lf 103915996881045) (lf 819749698637578284) (lf 103915996881045) (lf 103915996881045)) (node (lf 941365585509941392) (lf 1008916276150272072) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859763) (lf 1130496975964553252) (lf 1859763) (lf 1859763))) (node (node (lf 14966579351) (lf 1116998270033264704) (lf 122055857782806) (lf 14966579351)) (node (lf 103916399583387) (lf 8633941016587685855284) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066955) (lf 8634085150467459645526) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 1103509463866605616) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3277119) (lf 6493947543058389352456) (lf 11074084997)) (node (lf 15637733541) (lf 1117015860944044043) (lf 8781559996377811468324) (lf 15637733541)) (node (lf 125907840344261) (lf 981884782781349942) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474179749) (lf 16845438984) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14026940553) (lf 3252619) (lf 6125012663782550487052) (lf 14026940553)) (node (lf 12819243183) (lf 7896107269240841109532) (lf 114362765934666) (lf 12819243183)) (node (lf 114912724082829) (lf 9150485886046581620800) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 1130504671606538262) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 98965107228724) (lf 90169885884436) (lf 1269787)) (node (lf 105015777091751) (lf 9150539918246993887276) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569923) (lf 954875278705459276) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 1103512761596231716) (lf 7986798647) (lf 7986798647))) (node (node (lf 12953329821) (lf 109958679560203) (lf 6494019610548032061466) (lf 12953329821)) (node (lf 12685058221) (lf 963869284760207412) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 1008926170815397978) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 16443228222) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122437) (lf 3244369) (lf 7674584199774221926408) (lf 1122437)) (node (lf 15637880969) (lf 126451354222603) (lf 7010555475006696325162) (lf 15637880969)) (node (lf 1477224663142137864) (lf 1053942375879884854) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1108013067185963174) (lf 1130493675819008012) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 14161240211) (lf 9060614155) (lf 6272631652368769122316) (lf 14161240211)) (node (lf 1369155863667154988) (lf 9150593952646429409308) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 8707854109071898083468) (lf 1008911877164236864) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407076245678) (lf 1103475377529241626) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 8043618172539877081226) (lf 100064014286859) (lf 130851816718356) (lf 8043618172539877081226)) (node (lf 66524816023607) (lf 9150611975841031946284) (lf 66524816023607) (lf 66524816023607)) (node (lf 1540295949585891350) (lf 112158642667596) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2056427) (lf 1130531060959739942) (lf 2056427) (lf 2056427))) (node (node (lf 11476967587) (lf 112159515082828) (lf 7674728324857902694426) (lf 11476967587)) (node (lf 106115691372719) (lf 1035926878798266420) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245099727) (lf 1035951067114553440) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244315) (lf 16443375696) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 9518817198302440800260) (lf 3506477) (lf 1103512765488545886) (lf 9518817198302440800260)) (node (lf 125906229436579) (lf 1008923970718318603) (lf 8781478929385495396384) (lf 125906229436579)) (node (lf 106115691389089) (lf 8043645207327418089526) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 1053968765098475622) (lf 1859683) (lf 1859683))) (node (node (lf 112711552966797) (lf 3514795) (lf 107761266884616) (lf 112711552966797)) (node (lf 1417261) (lf 6862963500321660567580) (lf 8781505964177399201848) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 954865383100809274) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257865) (lf 1103464382010146836) (lf 15638257865) (lf 15638257865))) (node (node (lf 1252047979033059346) (lf 900814488306286603) (lf 8560117989505461846028) (lf 1252047979033059346)) (node (lf 12282388627) (lf 810742498443296812) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632502292552) (lf 954873080621727816) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2056437) (lf 1130507970812559392) (lf 2056437) (lf 2056437))) (node (node (lf 8117414157133615939732) (lf 900825487919087680) (lf 7674674279463350894614) (lf 8117414157133615939732)) (node (lf 16711688377) (lf 9150404814656219037748) (lf 16711688377) (lf 16711688377)) (node (lf 2040009) (lf 1035944470984310868) (lf 2040009) (lf 2040009)) (node (lf 1040481) (lf 1103483075587145776) (lf 1040481) (lf 1040481)))) (node (node (node (lf 7158066364012550996100) (lf 3227961) (lf 6493920521460625080328) (lf 7158066364012550996100)) (node (lf 11745419427) (lf 119855223881739) (lf 6789194542823244169252) (lf 11745419427)) (node (lf 1017928978064244931) (lf 918834387998048310) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15772442787) (lf 1130493675550572552) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433735) (lf 3506539) (lf 6051198665889813790732) (lf 1433735)) (node (lf 130304007577765) (lf 819740901605031964) (lf 8781650079365475319864) (lf 130304007577765)) (node (lf 1679437) (lf 1008908579568877626) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234498250) (lf 1103509461987557396) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1237129) (lf 1116987274916986924) (lf 6789095454835348815892) (lf 1237129)) (node (lf 9002857885867424645268) (lf 837764097147093036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 9150611991234194735176) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 1130504672546062372) (lf 2007269) (lf 2007269))) (node (node (lf 53330676293661) (lf 918844280247222283) (lf 6789122479731647971354) (lf 53330676293661)) (node (lf 9224227824150620029098) (lf 8412616116499787612212) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675210) (lf 1026938370301657174) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3482023) (lf 1130507972423172152) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 3457347) (lf 84671522357256) (lf 13221601413)) (node (lf 12416508041) (lf 123154631475296) (lf 8191147093527231856678) (lf 12416508041)) (node (lf 8412670172896167502018) (lf 1008906379606097974) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074083391570215076) (lf 1130517864806744072) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7674638256168252833928) (lf 3473785) (lf 7231817308207136849932) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 900805695837372444) (lf 127557308317776) (lf 16040452267)) (node (lf 121510062301381) (lf 954868681635692608) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574823) (lf 16845553686) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10404224881745549475850) (lf 864791188308672523) (lf 96766955749396) (lf 10404224881745549475850)) (node (lf 105015642841239) (lf 9150548925446248644652) (lf 105015642841239) (lf 105015642841239)) (node (lf 186922681647172) (lf 963882478899740748) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712130743) (lf 1130500274633703462) (lf 16712130743) (lf 16712130743))) (node (node (lf 123708011454621) (lf 109960223506504) (lf 7453250302382673575962) (lf 123708011454621)) (node (lf 1564735) (lf 8634085131775761973300) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1035947769519194202) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 1130525565012131902) (lf 3260687) (lf 3260687)))) (node (node (node (lf 221195) (lf 3424597) (lf 7674593206973476683784) (lf 221195)) (node (lf 1044936279761125512) (lf 126453166358630) (lf 8191183124523274141738) (lf 1044936279761125512)) (node (lf 14027399365) (lf 100064014762038) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243941) (lf 1130496974353940492) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46732801122309) (lf 900805696441352220) (lf 91268860657676) (lf 46732801122309)) (node (lf 12953460909) (lf 9150611967044938924060) (lf 12953460909) (lf 12953460909)) (node (lf 7449747535) (lf 1026926275673751616) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913457) (lf 1130507970409906202) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15944730714125) (lf 900822189384204346) (lf 84672461881366) (lf 15944730714125)) (node (lf 1405189058732695604) (lf 1035922480751755308) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1108007568553951382) (lf 9150548947436481200212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056413) (lf 1130500274902138922) (lf 2056413) (lf 2056413))) (node (node (lf 12013854883) (lf 112159515197516) (lf 127553684439066) (lf 12013854883)) (node (lf 864796144299327646) (lf 1116991671688364084) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1008928926708973726) (lf 1053965466563592288) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178785) (lf 16443572328) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 5534653800828964536328) (lf 1335429)) (node (lf 12148056197) (lf 1035945571099918422) (lf 111061412429856) (lf 12148056197)) (node (lf 869299194305118368) (lf 864791191529979958) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7181492323) (lf 1117021358502314090) (lf 7181492323) (lf 7181492323))) (node (node (lf 7527046286980976582794) (lf 3457381) (lf 111059801817096) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 8264916049926136627228) (lf 8191237175415384080440) (lf 26941055082509)) (node (lf 120410282221763) (lf 963872582355566650) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712016073) (lf 1130493676355878932) (lf 16712016073) (lf 16712016073))) (node (node (lf 12282224791) (lf 963864887586111532) (lf 7453340366678639755276) (lf 12282224791)) (node (lf 1482805) (lf 7084369473998944649260) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078755400) (lf 9150548940839411433544) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2056439) (lf 1130514567882424352) (lf 2056439) (lf 2056439))) (node (node (lf 10805829787) (lf 1008911878707740736) (lf 8191210135125922136086) (lf 10805829787)) (node (lf 34638576050203) (lf 8633913994989921583156) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 1117009263874408532) (lf 50033349713947) (lf 50033349713947)) (node (lf 991297) (lf 1103489672657010736) (lf 991297) (lf 991297)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 6272568599774962565128) (lf 2483101701)) (node (lf 15503581351) (lf 1026943869671735392) (lf 8191183121224739258404) (lf 15503581351)) (node (lf 55530236715075) (lf 9150539923744552026166) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731139018789) (lf 1103478674856214536) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695919) (lf 3457393) (lf 81373255860236) (lf 1695919)) (node (lf 6936768500368374268044) (lf 8043618171436002656284) (lf 111063828348996) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 1035930177333149754) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444022773874507946) (lf 1130491477466808342) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1319061) (lf 900818886352863243) (lf 8781343814799604269076) (lf 1319061)) (node (lf 31339772698647) (lf 9150449846254446313516) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107619411) (lf 9150620998433449492552) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 16443015204) (lf 8523817079) (lf 8523817079))) (node (node (lf 158336117375009) (lf 1008916274136809483) (lf 7674566195271317061658) (lf 158336117375009)) (node (lf 9224227823600260169882) (lf 9150503893848021368884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 9150621006130030886998) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227913) (lf 1130514569493037112) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122439) (lf 3195211) (lf 8781343808202534502408) (lf 1122439)) (node (lf 11879620745) (lf 125351842578443) (lf 8191210143922015158310) (lf 11879620745)) (node (lf 8412670172895966150788) (lf 8634103147273783115830) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808365607) (lf 1103512759717183496) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1812127763) (lf 3219847) (lf 6125039685380314759180) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 8265105201110486532124) (lf 130857453863016) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 963875880890449984) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438324303) (lf 1130525562327777302) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 120407194837147) (lf 1008906378532012043) (lf 8560117993903508357140) (lf 120407194837147)) (node (lf 9076653869361651925158) (lf 8412724198492798189612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 186922681532436) (lf 1008918475173527628) (lf 186922681532436) (lf 186922681532436)) (node (lf 1117028512710705334) (lf 1103489671985922086) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 8265006124671624773776) (lf 1008918475777507404) (lf 7231952423892539605018) (lf 8265006124671624773776)) (node (lf 69823216705591) (lf 8486529193584326639668) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 1117012562409291866) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227925) (lf 1130534361105285182) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1269899) (lf 3359063) (lf 7453250292487068925960) (lf 1269899)) (node (lf 58827831877675) (lf 1117021359777448042) (lf 114360618450986) (lf 58827831877675)) (node (lf 15638077641) (lf 8265006138411358617658) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243913) (lf 1130504670935449612) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10537312403) (lf 1008892087498440732) (lf 7231889365801174908940) (lf 10537312403)) (node (lf 1466419) (lf 1035913684658733084) (lf 1466419) (lf 1466419)) (node (lf 14027448523) (lf 9150620994035402981440) (lf 14027448523) (lf 14027448523)) (node (lf 7584161841) (lf 1130514567479771162) (lf 7584161841) (lf 7584161841))) (node (node (lf 88521223397525) (lf 981886982677020730) (lf 90170020102166) (lf 88521223397525)) (node (lf 12953526455) (lf 1116987273641852972) (lf 12953526455) (lf 12953526455)) (node (lf 1843415) (lf 8412724220483030745172) (lf 1843415) (lf 1843415)) (node (lf 2007229) (lf 1103489672254357546) (lf 2007229) (lf 2007229))) (node (node (lf 1351717) (lf 1008922874092453972) (lf 90170691190816) (lf 1351717)) (node (lf 1581121) (lf 7527109351664846848054) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 8634112179761805312100) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 1130517869235929162) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 1130534361910591562) (lf 286725)) (node (lf 10773348923200854310916) (lf 116555749425163) (lf 96767761055776) (lf 10773348923200854310916)) (node (lf 4362592305) (lf 837769593765707830) (lf 4362592305) (lf 4362592305)) (node (lf 15101321425) (lf 9150639028225121796196) (lf 15101321425) (lf 15101321425))) (node (node (lf 9887652997285959254020) (lf 3391835) (lf 7674638242969750470664) (lf 9887652997285959254020)) (node (lf 102816082649251) (lf 136348770959472) (lf 8191183127821809025072) (lf 102816082649251)) (node (lf 58829979623499) (lf 8043681238323460374586) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642313) (lf 16845471756) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14295474325) (lf 85769423388683) (lf 96766418878476) (lf 14295474325)) (node (lf 3959840787) (lf 85770363600924) (lf 3959840787) (lf 3959840787)) (node (lf 16040845519) (lf 105561572900928) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 1103472079396962336) (lf 974931) (lf 974931))) (node (node (lf 121506572230805) (lf 1053944574500093963) (lf 93468555034646) (lf 121506572230805)) (node (lf 12953526453) (lf 7822239241346715402292) (lf 12953526453) (lf 12953526453)) (node (lf 1843413) (lf 1008922873220038740) (lf 1843413) (lf 1843413)) (node (lf 8523735135) (lf 1130517867088445482) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1597575) (lf 3473717) (lf 6789032397843495747592) (lf 1597575)) (node (lf 125906229436549) (lf 1008926172358901850) (lf 8781695102167609573408) (lf 125906229436549)) (node (lf 5033730115) (lf 8043681236124437119030) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 1103463281693196296) (lf 15772459235) (lf 15772459235))) (node (node (lf 1302673) (lf 3424615) (lf 7674755336560062316552) (lf 1302673)) (node (lf 1351106279510409228) (lf 8633886960198017777692) (lf 127555697705016) (lf 1351106279510409228)) (node (lf 129207314800843) (lf 9150566947541339553850) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098570) (lf 1130504671472320532) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10134659209) (lf 1026915282369413164) (lf 114358605185036) (lf 10134659209)) (node (lf 1387137825643986964) (lf 8633895976193365557292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709085524113) (lf 8486511190180933402696) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056403) (lf 1103473179177041956) (lf 2056403) (lf 2056403))) (node (node (lf 12819095707) (lf 105562176880704) (lf 8191237156723686408214) (lf 12819095707)) (node (lf 1414162721943142426) (lf 8043645206227906461748) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12765570287405265141786) (lf 9150566962934502342742) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3187075) (lf 1130517867491098672) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 8781325793804024987656) (lf 2483200005)) (node (lf 11879637157) (lf 123152819290123) (lf 7674728330355460833316) (lf 11879637157)) (node (lf 55531042086981) (lf 8486484158687564480566) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727093284) (lf 1130507969201946632) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 14026940557) (lf 3473779) (lf 82472767504396) (lf 14026940557)) (node (lf 8707709976289488437388) (lf 864776897878818844) (lf 8560199085085080240196) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 102263038017594) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 1130496975025029142) (lf 15906676909) (lf 15906676909))) (node (node (lf 1515681) (lf 98963563118603) (lf 7231844334202947633172) (lf 1515681)) (node (lf 93696104730989123407855654) (lf 8265060173910305767468) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916691) (lf 1117002666804641864) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 1130525563267301412) (lf 8523800663) (lf 8523800663))) (node (node (lf 15100813471) (lf 1035937874786959432) (lf 6272640667264605274138) (lf 15100813471)) (node (lf 12953559221) (lf 8412679166894570913844) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 117656200806486) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 1103509464403476536) (lf 3195149) (lf 3195149)))) (node (node (node (lf 145140366778372) (lf 3490125) (lf 8560009900915381501960) (lf 145140366778372)) (node (lf 12416589961) (lf 125352782102539) (lf 122056931524646) (lf 12416589961)) (node (lf 57729259970569) (lf 1035927977370370102) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365787996386) (lf 1103469879031496716) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 10403111059) (lf 100064618266635) (lf 7674566187574735667212) (lf 10403111059)) (node (lf 167133284016172) (lf 8412724189696705167388) (lf 167133284016172) (lf 167133284016172)) (node (lf 8707800064226900869260) (lf 9150566950839874437184) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 1130491477735243802) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 8043492070650799079562) (lf 1116992772206690358) (lf 114359142055956) (lf 8043492070650799079562)) (node (lf 1515577) (lf 1008900882987483180) (lf 1515577) (lf 1515577)) (node (lf 52232641470487) (lf 9150621000632472748108) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130745) (lf 1130517866820010022) (lf 16712130745) (lf 16712130745))) (node (node (lf 3422871587) (lf 1053954470104891403) (lf 8781478926086960513050) (lf 3422871587)) (node (lf 106115691405495) (lf 8634112153373526245428) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025195727) (lf 1026943867859796064) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293463) (lf 1103512763743715396) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3375405) (lf 1130534362313244752) (lf 286739)) (node (lf 12148056227) (lf 116556688949259) (lf 7674674284960909033504) (lf 12148056227)) (node (lf 106115691421881) (lf 7527136373262611120182) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101304993) (lf 1117018060370149476) (lf 15101304993) (lf 15101304993))) (node (node (lf 112710479126669) (lf 3539291) (lf 8781478916191355863048) (lf 112710479126669)) (node (lf 8633913991695816810634) (lf 136348502573176) (lf 104465953177656) (lf 8633913991695816810634)) (node (lf 99739700883462732043010058) (lf 8265060181606887161914) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257893) (lf 1103509461450686476) (lf 15638257893) (lf 15638257893))) (node (node (lf 47832446984211) (lf 85771236130844) (lf 7453313345080875483148) (lf 47832446984211)) (node (lf 12148170899) (lf 8412526040109193527340) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 918844283602698312) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 1130496975696117792) (lf 679987) (lf 679987))) (node (node (lf 121506572181645) (lf 1116994971498381370) (lf 8191147084731138834454) (lf 121506572181645)) (node (lf 16711622837) (lf 8486322028001467220020) (lf 16711622837) (lf 16711622837)) (node (lf 16711950537) (lf 8634112170965712289876) (lf 16711950537) (lf 16711950537)) (node (lf 14093884494345342271550) (lf 1130531061228175402) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1335443) (lf 3424567) (lf 8190984947447971807240) (lf 1335443)) (node (lf 161635054706722) (lf 119854284357643) (lf 7010528450110397169700) (lf 161635054706722)) (node (lf 15235326147) (lf 8633995060882726027318) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 1130488177992351752) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433739) (lf 3391851) (lf 8781587002582412951560) (lf 1433739)) (node (lf 95119232770189) (lf 7527091322972686172188) (lf 8560199078488010473528) (lf 95119232770189)) (node (lf 8634058124478226456714) (lf 8634085135074296856634) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407546245291) (lf 16845537300) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 12416458903) (lf 94565516541963) (lf 82473304375316) (lf 12416458903)) (node (lf 9002857885867424759972) (lf 7084387488397454164012) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229322190992) (lf 8486529204579442917448) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1728691) (lf 1103478676735262756) (lf 1728691) (lf 1728691))) (node (node (lf 14966841503) (lf 105562176995392) (lf 127553416003606) (lf 14966841503)) (node (lf 105015911276715) (lf 864790092018352180) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 1008923971792142422) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 1130531061630828592) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 3309887) (lf 6789095448238279049224) (lf 13221568645)) (node (lf 12416589991) (lf 1117015862219309152) (lf 93469628776486) (lf 12416589991)) (node (lf 125908377215173) (lf 8412724203990356328502) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041039229124) (lf 1103492968507588616) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11879587985) (lf 3375481) (lf 6272586616372495335436) (lf 11879587985)) (node (lf 16040468655) (lf 8486403079600620503068) (lf 127556905664586) (lf 16040468655)) (node (lf 121509793849541) (lf 8265060184905422045248) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856929895) (lf 1103486372377247766) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 50029725442067) (lf 98964502642699) (lf 91269397528596) (lf 50029725442067)) (node (lf 105015777091735) (lf 954857687458938924) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569875) (lf 9150539935839179931724) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 1130534359360454692) (lf 7986667575) (lf 7986667575))) (node (node (lf 15100813469) (lf 109960491827272) (lf 6789167515727921758234) (lf 15100813469)) (node (lf 12685058205) (lf 981883682330198068) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 1008926171754922074) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 16845881406) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187977) (lf 3342673) (lf 6272640657369000624136) (lf 1187977)) (node (lf 828759099600830600) (lf 126453166243942) (lf 7231952432688632627242) (lf 828759099600830600)) (node (lf 1477237857281671176) (lf 9150639002936354357302) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1108016365787996326) (lf 1103473177566429196) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 7748434236364146507923) (lf 136348502523915) (lf 6789140486433576091660) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 1008892086894460956) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 9150593972437638709312) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 1130496975293464602) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1286173) (lf 100064887291958) (lf 8781587009179482718228) (lf 1286173)) (node (lf 66524816023605) (lf 8634112148975479734316) (lf 66524816023605) (lf 66524816023605)) (node (lf 14967038163) (lf 1117004866230616140) (lf 14967038163) (lf 14967038163)) (node (lf 2056411) (lf 1103512761730449446) (lf 2056411) (lf 2056411))) (node (node (lf 12013838499) (lf 1117004865827602443) (lf 8560172040397571784730) (lf 12013838499)) (node (lf 106115691372703) (lf 1053941276368257076) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245099679) (lf 1035951068054077536) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440925) (lf 16846028880) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3522861) (lf 1130534363252768862) (lf 1106053)) (node (lf 12148121765) (lf 1008923973604081750) (lf 104464342564896) (lf 12148121765)) (node (lf 106115691323553) (lf 8265006136212335362102) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 1117019159479058534) (lf 6913040483) (lf 6913040483))) (node (node (lf 6346382602072256233604) (lf 3375461) (lf 7453367386077380771848) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 7084324429206577840156) (lf 107764488110136) (lf 26941055131685)) (node (lf 113813212455107) (lf 954865384040333370) (lf 113813212455107) (lf 113813212455107)) (node (lf 136904835899593) (lf 1130485979774369812) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 152837888065559) (lf 918828887084204043) (lf 8781478918390379118604) (lf 152837888065559)) (node (lf 12550824099) (lf 9150395803058917769260) (lf 12550824099) (lf 12550824099)) (node (lf 12396716465226540220488) (lf 8043744296414825070664) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2007267) (lf 1103489671583268896) (lf 2007267) (lf 2007267))) (node (node (lf 8117414157133615939724) (lf 918839882200645643) (lf 8560117995003019984918) (lf 8117414157133615939724)) (node (lf 16711688377) (lf 819754096684089396) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253227720) (lf 1053958868554301524) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1040449) (lf 1130504673351368752) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1089541) (lf 3277113) (lf 81372987424776) (lf 1089541)) (node (lf 12282290339) (lf 119856096591962) (lf 7010591500505180471332) (lf 12282290339)) (node (lf 1613893) (lf 7896161326730020814902) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 1130494775062216712) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1695879) (lf 3539307) (lf 6124985642184786214924) (lf 1695879)) (node (lf 103915728511117) (lf 819740902544556060) (lf 8781695115361749106744) (lf 103915728511117)) (node (lf 44535388921925) (lf 8634103149472806371386) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234498218) (lf 1130531059751780372) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1515671) (lf 94566456066059) (lf 7010456383720266088468) (lf 1515671)) (node (lf 1499191) (lf 8043645201829859950636) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 1026930674659786824) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 1103486373316771876) (lf 2007253) (lf 2007253))) (node (node (lf 158333969637404) (lf 954873081225707592) (lf 7010483408616565243930) (lf 158333969637404)) (node (lf 9224227824150620029082) (lf 8486403092794760036404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 9150611998930776129622) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 1103489673193881656) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3408201) (lf 7674539163777948139528) (lf 11074183301)) (node (lf 15637880999) (lf 1035953267681312868) (lf 101166210285606) (lf 15637880999)) (node (lf 7822338331541218279556) (lf 9150593966940080570422) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 1130525561388253192) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1204243) (lf 3506553) (lf 84671790792716) (lf 1204243)) (node (lf 12819226791) (lf 918820094346887196) (lf 130855843250256) (lf 12819226791)) (node (lf 130306155323589) (lf 9150539929242110165056) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574799) (lf 1130514567211335702) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10404368996933625331722) (lf 864791193341919286) (lf 7010591491709087449108) (lf 10404368996933625331722)) (node (lf 105015642742935) (lf 963864886713696300) (lf 105015642742935) (lf 105015642742935)) (node (lf 186922681647124) (lf 9150566957436944203852) (lf 186922681647124) (lf 186922681647124)) (node (lf 16577781975) (lf 1130504672680280102) (lf 16577781975) (lf 16577781975))) (node (node (lf 12953329809) (lf 109960491941960) (lf 8560054946807259938842) (lf 12953329809)) (node (lf 35738356244535) (lf 1008905280094470196) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701911) (lf 1053962167089184858) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293455) (lf 1103509464806129726) (lf 3293455) (lf 3293455)))) (node (node (node (lf 352267) (lf 3473749) (lf 8781397851398063046664) (lf 352267)) (node (lf 1044936280432230536) (lf 128650377510923) (lf 8560118005998136262698) (lf 1044936280432230536)) (node (lf 114912455598217) (lf 1116992771602710582) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500755045) (lf 1103478675124649996) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10182836931262867980292) (lf 954848891969896476) (lf 8191102043237306908684) (lf 10182836931262867980292)) (node (lf 106114751766673) (lf 8634112140179386712092) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989323) (lf 9150611986836148224064) (lf 6375989323) (lf 6375989323)) (node (lf 7584211025) (lf 1130511268944838682) (lf 7584211025) (lf 7584211025))) (node (node (lf 18143888187405) (lf 918836587893719098) (lf 8191048005539336503318) (lf 18143888187405)) (node (lf 106115288719541) (lf 1053936878321745964) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101255893) (lf 963886876946251860) (lf 15101255893) (lf 15101255893)) (node (lf 2056381) (lf 1103483075184492586) (lf 2056381) (lf 2056381))) (node (node (lf 12013887651) (lf 963886874261880843) (lf 130852219371546) (lf 12013887651)) (node (lf 864796144299262110) (lf 98964503134260) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1008928926708908190) (lf 1117015860944175200) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211553) (lf 16846225512) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 5682227753418909384712) (lf 1597573)) (node (lf 15369412773) (lf 117657073221718) (lf 114359947362336) (lf 15369412773)) (node (lf 869299194305052832) (lf 9150449851752004452406) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 6913024067) (lf 128651317084266) (lf 6913024067) (lf 6913024067))) (node (node (lf 7527046286980775231620) (lf 3506533) (lf 114358336749576) (lf 7527046286980775231620)) (node (lf 11068262641749675245580) (lf 8486276978811053899804) (lf 8560172056890246201400) (lf 11068262641749675245580)) (node (lf 129206375243971) (lf 9150548933142830039098) (lf 129206375243971) (lf 129206375243971)) (node (lf 1117020816129425608) (lf 1103473178103300116) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14429905047) (lf 981879286095626284) (lf 107761535320076) (lf 14429905047)) (node (lf 31339638579237) (lf 7822239236948668891180) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573325) (lf 963880279876485192) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023651) (lf 1130517866417356832) (lf 2023651) (lf 2023651))) (node (node (lf 10805829783) (lf 1008911876090232843) (lf 8560145016600784257046) (lf 10805829783)) (node (lf 32439015923739) (lf 837768494254080052) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275530) (lf 116556689178708) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 925793) (lf 16443113520) (lf 925793) (lf 925793)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 82472499068936) (lf 4630585349)) (node (lf 15503646887) (lf 1035951068658057312) (lf 8560118002699601379364) (lf 15503646887)) (node (lf 46734412161093) (lf 8265105215404137693238) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603338648727339076) (lf 1130500272620437512) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 7600842271574581133446) (lf 3482023) (lf 8781316788803793485836) (lf 7600842271574581133446)) (node (lf 8707709976289488486564) (lf 837755300114546716) (lf 114362363281476) (lf 8707709976289488486564)) (node (lf 1495239061920104516) (lf 1053944574903140410) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726117) (lf 1103472078725873686) (lf 15906726117) (lf 15906726117))) (node (node (lf 1220745) (lf 954862082686615563) (lf 6051252713483388846100) (lf 1220745)) (node (lf 65424767508503) (lf 864785694911365164) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839151171) (lf 1035937873914544200) (lf 5839151171) (lf 5839151171)) (node (lf 8121147495) (lf 16845668388) (lf 8121147495) (lf 8121147495))) (node (node (lf 1297089473536073756) (lf 1008916277022687304) (lf 6272631660065350516762) (lf 1297089473536073756)) (node (lf 12953559227) (lf 954862084565925940) (lf 12953559227) (lf 12953559227)) (node (lf 15101305051) (lf 1035945570495938646) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 1103496270263746616) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3293515) (lf 6125039683181291503624) (lf 1237127)) (node (lf 15637815461) (lf 125353654616164) (lf 8560145025396877279270) (lf 15637815461)) (node (lf 8412670172896167501956) (lf 1026920778115612726) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 65428391780391) (lf 1130534357481406472) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 10134659219) (lf 3416479) (lf 6789122472035066576908) (lf 10134659219)) (node (lf 1450033) (lf 8412679153700431380508) (lf 8560226109981379395658) (lf 1450033)) (node (lf 121509793800333) (lf 9150548936441364922432) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584177088541540430) (lf 1103509462121775126) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 102814874558611) (lf 1008906381418037302) (lf 104463537258516) (lf 102814874558611)) (node (lf 9076653869361651925142) (lf 8486511174787770613804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804037) (lf 8486529206778466173004) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 16443031590) (lf 2039929) (lf 2039929))) (node (node (lf 1335331) (lf 1008918473160097803) (lf 101165404979226) (lf 1335331)) (node (lf 1432179870104240182) (lf 8634103146174271488052) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 69825364418639) (lf 119855224062042) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162391) (lf 16443277380) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1400971) (lf 3408215) (lf 7674611221371986198536) (lf 1400971)) (node (lf 10994520700901422022666) (lf 128651317035019) (lf 127554758180906) (lf 10994520700901422022666)) (node (lf 14027399305) (lf 8633941019886220738618) (lf 14027399305) (lf 14027399305)) (node (lf 66527500755017) (lf 1103486371706159116) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12147925139) (lf 1008892084880637963) (lf 93467883945996) (lf 12147925139)) (node (lf 3691421747) (lf 1053928082228723740) (lf 3691421747) (lf 3691421747)) (node (lf 14966989007) (lf 1053947873438023744) (lf 14966989007) (lf 14966989007)) (node (lf 62129454063665) (lf 1130517866014703642) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88521223397517) (lf 1008908580441292858) (lf 7453223278585886048278) (lf 88521223397517)) (node (lf 12953526455) (lf 94566456623148) (lf 12953526455) (lf 12953526455)) (node (lf 1761481) (lf 8486511196778003169364) (lf 1761481) (lf 1761481)) (node (lf 1941725) (lf 16443064362) (lf 1941725) (lf 1941725))) (node (node (lf 29140078338053) (lf 1026937272333533268) (lf 7674584212968361459744) (lf 29140078338053)) (node (lf 35738356228145) (lf 8043618185729653817398) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510338129) (lf 1035953266137808996) (lf 6510338129) (lf 6510338129)) (node (lf 3162407) (lf 1103503968053215306) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 1130525566220091472) (lf 548869)) (node (lf 10773348927598900822020) (lf 116557561593940) (lf 7010591498306157215776) (lf 10773348927598900822020)) (node (lf 4362592289) (lf 9150422830154240180278) (lf 4362592289) (lf 4362592289)) (node (lf 15101321377) (lf 1053967665586847844) (lf 15101321377) (lf 15101321377))) (node (node (lf 9887797112474035109892) (lf 3440987) (lf 101164197019656) (lf 9887797112474035109892)) (node (lf 129205167022243) (lf 9060728944) (lf 8781478938181588418608) (lf 129205167022243)) (node (lf 58829174300739) (lf 8265042167208377647162) (lf 58829174300739) (lf 58829174300739)) (node (lf 13282160193960349040712) (lf 1130514566540247052) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12147925125) (lf 1116978478555529244) (lf 7010591487311040937996) (lf 12147925125)) (node (lf 12282405043) (lf 1116978477951549468) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 1116998269160849472) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 1130493677161185312) (lf 974899) (lf 974899))) (node (node (lf 103914386186381) (lf 1053944576715079738) (lf 8191120063133374562326) (lf 103914386186381)) (node (lf 12953526453) (lf 7896026217641687826484) (lf 12953526453) (lf 12953526453)) (node (lf 16711852233) (lf 8486529211176512684116) (lf 16711852233) (lf 16711852233)) (node (lf 8523735103) (lf 1103503965905731626) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1204363) (lf 3506485) (lf 7231754255613330292744) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1008926169741606923) (lf 91270471270436) (lf 8412526040113556504708)) (node (lf 11880144581317376901187) (lf 8265042165009354391606) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 15369789635) (lf 1130484879457419272) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433745) (lf 3457383) (lf 8191264170624869285896) (lf 1433745)) (node (lf 97318390292645) (lf 6863008536317934354460) (lf 130854232637496) (lf 97318390292645)) (node (lf 129207314768067) (lf 981886981804605498) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098538) (lf 1103486372243030036) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12416376981) (lf 1035922481624170540) (lf 127552744914956) (lf 12416376981)) (node (lf 1387139475112755220) (lf 819749697698054188) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1008921229322191048) (lf 8634085142770878251080) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056371) (lf 1130494776941264932) (lf 2056371) (lf 2056371))) (node (node (lf 14966579355) (lf 105562445316160) (lf 111060741341206) (lf 14966579355)) (node (lf 105016045559979) (lf 8265006135112823734324) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350171) (lf 8412724221582542372950) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 1103503966308384816) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3211583) (lf 5903651732698609958920) (lf 4630683653)) (node (lf 12416508069) (lf 123154631360608) (lf 114360215797796) (lf 12416508069)) (node (lf 117111747289283) (lf 8634058111277509328950) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425541) (lf 1103489669972656136) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 10805715081) (lf 3506547) (lf 8191029985643268849676) (lf 10805715081)) (node (lf 11879702699) (lf 9150449837458353291292) (lf 8191291225207982391364) (lf 11879702699)) (node (lf 121510062301387) (lf 1116994970625966138) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906480301) (lf 1103478675795738646) (lf 15906480301) (lf 15906480301))) (node (node (lf 1515657) (lf 98965375549492) (lf 87970862596116) (lf 1515657)) (node (lf 93696104730988573316399126) (lf 8265096202707324796972) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698602707) (lf 109959619412040) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 1103509463061299236) (lf 8523800631) (lf 8523800631))) (node (node (lf 123708011454623) (lf 1053952271081603083) (lf 91269800181786) (lf 123708011454623)) (node (lf 12953559213) (lf 963869283820683316) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1117010363788755030) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 1103512762938409016) (lf 3244301) (lf 3244301)))) (node (node (node (lf 145140366778372) (lf 3539277) (lf 7231862342004387381256) (lf 145140366778372)) (node (lf 15637881009) (lf 125353654730852) (lf 127554489745446) (lf 15637881009)) (node (lf 57729796874249) (lf 9150620988537844842550) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266394278) (lf 1130491476795719692) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013723795) (lf 112159246352395) (lf 8560009903114404757516) (lf 12013723795)) (node (lf 1369155863667154988) (lf 8486511165991677591580) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 8707854109071898132620) (lf 981890280339488832) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1076488969238724782) (lf 1130493676758532122) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 8043618172539944263818) (lf 1116992772475125814) (lf 122055723565076) (lf 8043618172539944263818)) (node (lf 35737953558581) (lf 8634103141776224976940) (lf 35737953558581) (lf 35737953558581)) (node (lf 1540295950055694418) (lf 9150639015030982262860) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 16712016057) (lf 1103503965637296166) (lf 16712016057) (lf 16712016057))) (node (node (lf 6644097059) (lf 112159246647372) (lf 104463939911706) (lf 6644097059)) (node (lf 106115691405487) (lf 1035926877858742324) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195679) (lf 1026943868799320160) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162395) (lf 16443326538) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548883) (lf 3440941) (lf 1103509466953613406) (lf 548883)) (node (lf 15369281699) (lf 116557561708628) (lf 8191183119025716002848) (lf 15369281699)) (node (lf 106115691421873) (lf 7822284278442500816950) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101206689) (lf 1053968764158951526) (lf 15101206689) (lf 15101206689))) (node (node (lf 112710479093893) (lf 3277151) (lf 104462731952136) (lf 112710479093893)) (node (lf 8633913990596238000266) (lf 136347898544139) (lf 8191210153817619808312) (lf 8633913990596238000266)) (node (lf 99740291179273090748661770) (lf 8265096210403906191418) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835915977) (lf 1103512759985618956) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 152835740327954) (lf 837764098019508268) (lf 7674674273965792755724) (lf 152835740327954)) (node (lf 12550856883) (lf 8486313016404165951532) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192781) (lf 954873079682203720) (lf 62128917192781) (lf 62128917192781)) (node (lf 1666396739890462770) (lf 1130500274231050272) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6936696433977169445004) (lf 102263910547514) (lf 7231952421693516349462) (lf 6936696433977169445004)) (node (lf 16711622837) (lf 8633895980591412068404) (lf 16711622837) (lf 16711622837)) (node (lf 1843401) (lf 1035944470044786772) (lf 1843401) (lf 1843401)) (node (lf 1040505) (lf 1103512761998884906) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1597587) (lf 3178809) (lf 8559919828922833928200) (lf 1597587)) (node (lf 161635054829607) (lf 119856096477274) (lf 7453250307880231714852) (lf 161635054829607)) (node (lf 14161633475) (lf 918834387058524214) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 1130491476527284232) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695883) (lf 3441003) (lf 8560289124092278980616) (lf 1695883)) (node (lf 103915460059277) (lf 7896026204447548293148) (lf 8191291218610912624696) (lf 103915460059277)) (node (lf 8634058123378647646346) (lf 1008908578629353530) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 130307900137643) (lf 1130514567077117972) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1319063) (lf 1116987274648551468) (lf 6051225691885624573972) (lf 1319063)) (node (lf 9002857885867424759956) (lf 8043618180232095678508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008921229322158224) (lf 8634103157169387765832) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9224480056518695862450) (lf 1130500274499485732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8191210140627843104918) (lf 105561572507659) (lf 6051252716781923729434) (lf 8191210140627843104918)) (node (lf 105015911276699) (lf 9150449850652492824628) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 9150593984532266614870) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 1103512762401538096) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 7010456377123196321800) (lf 10000375941)) (node (lf 11879637129) (lf 123154363039840) (lf 8191120071929467584550) (lf 11879637129)) (node (lf 125908377247941) (lf 8486511180285328752694) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041039229092) (lf 1130514566271811592) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14027071633) (lf 3408249) (lf 6789095450437302304780) (lf 14027071633)) (node (lf 11745452199) (lf 900805694897848348) (lf 130855440597066) (lf 11745452199)) (node (lf 112713566560397) (lf 918839884616663104) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 1130507970141470742) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 50031738724379) (lf 98965375664180) (lf 6789167512429386874900) (lf 50031738724379)) (node (lf 101717107859607) (lf 8634040091381441675308) (lf 101717107859607) (lf 101717107859607)) (node (lf 8043744303020015894674) (lf 963882477960216652) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 1130496976098770982) (lf 16712130791) (lf 16712130791))) (node (node (lf 106113677893777) (lf 1117002666804314123) (lf 7010528444612839030810) (lf 106113677893777)) (node (lf 12684992669) (lf 9150566944242804670516) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 8634112174264247173210) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 1130514569895690302) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646729) (lf 3375445) (lf 91268592222216) (lf 1646729)) (node (lf 1044936280432230564) (lf 1117019160754192486) (lf 101166478721066) (lf 1044936280432230564)) (node (lf 1477237857751474184) (lf 1053942376819408950) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 1108016365720846502) (lf 1130494775330652172) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1220629) (lf 774704907143184412) (lf 7231862344203410636812) (lf 1220629)) (node (lf 106114751783085) (lf 8486529180390187106332) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465227) (lf 1008911878103760960) (lf 5436465227) (lf 5436465227)) (node (lf 7584211049) (lf 1130500273828397082) (lf 7584211049) (lf 7584211049))) (node (node (lf 18143888236565) (lf 864793392365174842) (lf 6272586621870053474326) (lf 18143888236565)) (node (lf 1405158271937331252) (lf 1035922479812231212) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 16577716439) (lf 8265105231896812109908) (lf 16577716439) (lf 16577716439)) (node (lf 2056379) (lf 1130534359494672422) (lf 2056379) (lf 2056379))) (node (node (lf 15235063971) (lf 1117004867103031372) (lf 111061009776666) (lf 15235063971)) (node (lf 7084410014100092207262) (lf 9150639001836842729524) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1008928926708973774) (lf 1053965465624068192) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3490077) (lf 16443490398) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 1103512766159634536) (lf 1138821)) (node (lf 11611185285) (lf 1026938371845161046) (lf 107762877497376) (lf 11611185285)) (node (lf 106115288670369) (lf 8486367065097252634678) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181475939) (lf 126452293828710) (lf 7181475939) (lf 7181475939))) (node (node (lf 7526974222789667537028) (lf 3391845) (lf 7674728314962298044424) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 7822194192156302082076) (lf 7453367412465659838520) (lf 26941055131661)) (node (lf 120410416455883) (lf 8043744288718243676218) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016101) (lf 1130488178797658132) (lf 16712016101) (lf 16712016101))) (node (node (lf 1252047979033059346) (lf 954857684640038923) (lf 7231979437793722482700) (lf 1252047979033059346)) (node (lf 12550824083) (lf 810742499382820908) (lf 12550824083) (lf 12550824083)) (node (lf 12396716473473078771788) (lf 8265105225299742343240) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2007251) (lf 16442982432) (lf 2007251) (lf 2007251))) (node (node (lf 8117414155484147122316) (lf 963875882702389312) (lf 8781478923887937257494) (lf 8117414155484147122316)) (node (lf 2039993) (lf 8043618184630142189620) (lf 2039993) (lf 2039993)) (node (lf 1794139) (lf 9150639019429028773972) (lf 1794139) (lf 1794139)) (node (lf 991345) (lf 1103486374122078256) (lf 991345) (lf 991345)))) (node (node (node (lf 872488965) (lf 3309881) (lf 7674512142180183867400) (lf 872488965)) (node (lf 15503515811) (lf 1026943869403299936) (lf 101166076067876) (lf 15503515811)) (node (lf 42336097181763) (lf 8634031089679745056822) (lf 42336097181763) (lf 42336097181763)) (node (lf 1876069) (lf 1103475376321282056) (lf 1876069) (lf 1876069))) (node (node (lf 1433759) (lf 3162479) (lf 6789068428839538032652) (lf 1433759)) (node (lf 130304007577741) (lf 7084387479601361141788) (lf 114361960628286) (lf 130304007577741)) (node (lf 44535388921869) (lf 8634112156672061128762) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234301610) (lf 1130534358286712852) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10805747849) (lf 94567329153068) (lf 7231817312605183361044) (lf 10805747849)) (node (lf 34638441930791) (lf 8633941012189639344172) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107603027) (lf 8634112164368642523208) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 1130507971080994852) (lf 2007221) (lf 2007221))) (node (node (lf 158336117121052) (lf 954873077803057163) (lf 7231844337501482516506) (lf 158336117121052)) (node (lf 9224227824150619963546) (lf 9150485879449511854132) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 1026938371241181270) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 16443179064) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 8191047997842755108872) (lf 13221666949)) (node (lf 15637733513) (lf 1035953267949748324) (lf 8560118003799113007142) (lf 15637733513)) (node (lf 8412634141899923931268) (lf 1008906380545622070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1103509461182251016) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3539321) (lf 7453178237092054122508) (lf 1543675923)) (node (lf 16040452263) (lf 954848890426392604) (lf 127558247841886) (lf 16040452263)) (node (lf 114912724033677) (lf 954868682575216704) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324327) (lf 1103496267982045206) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10404369013426366930954) (lf 981884783653765174) (lf 101165002326036) (lf 10404369013426366930954)) (node (lf 135802505322647) (lf 8634058105779951190060) (lf 135802505322647) (lf 135802505322647)) (node (lf 1531270608053633044) (lf 8486511192379956658252) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 1103486373450989606) (lf 16577781943) (lf 16577781943))) (node (node (lf 15101075617) (lf 954875276826345483) (lf 8781415875692177211418) (lf 15101075617)) (node (lf 69823350956091) (lf 9150593965840568942644) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909938767) (lf 9150639022727563657306) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178773) (lf 1130531062570352702) (lf 3178773) (lf 3178773)))) (node (node (node (lf 614411) (lf 3490133) (lf 6789167505832317108232) (lf 614411)) (node (lf 1044936280432214152) (lf 128652189499498) (lf 8781478934883053535274) (lf 1044936280432214152)) (node (lf 15638012101) (lf 7896071256936496496698) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498697) (lf 1130500272888872972) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10182981046450943836164) (lf 963856091224653852) (lf 6789167508031340363788) (lf 10182981046450943836164)) (node (lf 12953460881) (lf 1035913683719208988) (lf 12953460881) (lf 12953460881)) (node (lf 7449731147) (lf 8634112159970596012096) (lf 7449731147) (lf 7449731147)) (node (lf 7584210993) (lf 16442933274) (lf 7584210993) (lf 7584210993))) (node (node (lf 1279039888305635340) (lf 954865381221548043) (lf 87970996813846) (lf 1279039888305635340)) (node (lf 12416639157) (lf 9150638997438796218412) (lf 12416639157) (lf 12416639157)) (node (lf 1761493) (lf 981901274516242516) (lf 1761493) (lf 1761493)) (node (lf 2007277) (lf 1130504672948715562) (lf 2007277) (lf 2007277))) (node (node (lf 15235113123) (lf 1008922873824018516) (lf 8560226083593100328986) (lf 15235113123)) (node (lf 864796144030826654) (lf 1116991672091082804) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926440472734) (lf 123153758945376) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244321) (lf 16443621486) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 5903588682303826657288) (lf 1138823)) (node (lf 15369281669) (lf 1117010364392734806) (lf 127554087092256) (lf 15369281669)) (node (lf 869299194036617376) (lf 864791192469504054) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7181459523) (lf 1117021358905032810) (lf 7181459523) (lf 7181459523))) (node (node (lf 18120032266) (lf 3539301) (lf 122054918258696) (lf 18120032266)) (node (lf 1351106279510458404) (lf 774704905331245084) (lf 111063023042616) (lf 1351106279510458404)) (node (lf 129207314784459) (lf 8265123232001670463546) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 1130494775867523092) (lf 1925227) (lf 1925227))) (node (node (lf 118209782145171) (lf 1008900883591462956) (lf 7674728317161321299980) (lf 118209782145171)) (node (lf 31339638464533) (lf 8043600165833586163756) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085573321) (lf 8265123239698251857992) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023635) (lf 1130525562998865952) (lf 2023635) (lf 2023635))) (node (node (lf 12819112095) (lf 1035933476740448320) (lf 107762206408726) (lf 12819112095)) (node (lf 1414164371814629418) (lf 7527136372163099492404) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275482) (lf 1117009264277127252) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 925761) (lf 16845766704) (lf 925761) (lf 925761)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 7453160220494521352200) (lf 1409392645)) (node (lf 127005875298467) (lf 1053965465221333003) (lf 8781478931584518651940) (lf 127005875298467)) (node (lf 55530505183301) (lf 963870383332311094) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603338648727339044) (lf 1103483072902791176) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 9731940489) (lf 3359091) (lf 5682272791614206427148) (lf 9731940489)) (node (lf 8707655931444491223180) (lf 837755301054070812) (lf 122058944790596) (lf 8707655931444491223180)) (node (lf 1495239061920104460) (lf 9150639005135377612858) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726093) (lf 1130493676490096662) (lf 15906726093) (lf 15906726093))) (node (node (lf 1515669) (lf 963869282075574283) (lf 6125039689778361270292) (lf 1515669)) (node (lf 30239992635415) (lf 8265042159511796252716) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151123) (lf 1053952271484534856) (lf 5839151123) (lf 5839151123)) (node (lf 8121147479) (lf 1130514568150859812) (lf 8121147479) (lf 8121147479))) (node (node (lf 106113677910173) (lf 1026930672914726923) (lf 90170288537626) (lf 106113677910173)) (node (lf 12685107381) (lf 9150539922645040398388) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 1053959968065929302) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 1130517868027969592) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3375437) (lf 7231844327605877866504) (lf 1368199)) (node (lf 12416491657) (lf 1117018060974129252) (lf 107763280150566) (lf 12416491657)) (node (lf 1646665) (lf 9150611981338590085174) (lf 1646665) (lf 1646665)) (node (lf 13208400242012188368994) (lf 1130484879725854732) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 10403094675) (lf 3359103) (lf 7010483400919983849484) (lf 10403094675)) (node (lf 62126769446957) (lf 963856089681149980) (lf 8781650089261079969866) (lf 62126769446957)) (node (lf 130305886822541) (lf 8265123235300205346880) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407411994831) (lf 1130531059885998102) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 120407060603027) (lf 1035927979182309430) (lf 107762072190996) (lf 120407060603027)) (node (lf 9076626847213796245654) (lf 8634085127377715462188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295802005) (lf 1026932872743518284) (lf 14295802005) (lf 14295802005)) (node (lf 8121032761) (lf 16845684774) (lf 8121032761) (lf 8121032761))) (node (node (lf 2617548835) (lf 1008918476045942860) (lf 7674674281662374150170) (lf 2617548835)) (node (lf 1432213955031851066) (lf 1026919678603984948) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 12913153249393756520526) (lf 1117012562812010586) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3211543) (lf 16845930564) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1663115) (lf 3424599) (lf 8560054936911655288840) (lf 1663115)) (node (lf 10994736873683535806474) (lf 128652189614186) (lf 130853293113386) (lf 10994736873683535806474)) (node (lf 1044949476249731208) (lf 864793390553235514) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66528037642341) (lf 1130507969470382092) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117108525670547) (lf 1008892087766876188) (lf 7453250294686092181516) (lf 117108525670547)) (node (lf 3959857203) (lf 9150638988642703196188) (lf 3959857203) (lf 3959857203)) (node (lf 16040730831) (lf 9150639008433912496192) (lf 16040730831) (lf 16040730831)) (node (lf 7583965233) (lf 1130525562596212762) (lf 7583965233) (lf 7583965233))) (node (node (lf 103914654638235) (lf 1026922976333217803) (lf 8191093041535610290198) (lf 103914654638235)) (node (lf 136902151184567) (lf 1116987274044571692) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040023) (lf 8634085149367948017748) (lf 2040023) (lf 2040023)) (node (lf 1941693) (lf 16845717546) (lf 1941693) (lf 1941693))) (node (node (lf 55528894341157) (lf 1035944471856726100) (lf 6272640670563140157472) (lf 55528894341157)) (node (lf 35738356228129) (lf 8264979114614571089974) (lf 35738356228129) (lf 35738356228129)) (node (lf 53332689952801) (lf 9150621013826612281444) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 1130525565817438282) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155659) (lf 3195179) (lf 1103509466014089296) (lf 155659)) (node (lf 10773348927599370608644) (lf 1117009263874179083) (lf 7231952427191074488352) (lf 10773348927599370608644)) (node (lf 35737953509409) (lf 837769594705231926) (lf 35737953509409) (lf 35737953509409)) (node (lf 123710025113761) (lf 1117018059967430756) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9887797121270128132100) (lf 3473755) (lf 7453313342881852227592) (lf 9887797121270128132100)) (node (lf 6862972516324592599178) (lf 8456634379) (lf 104465416306736) (lf 6862972516324592599178)) (node (lf 58829979639883) (lf 900822188511789114) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860044872) (lf 1103503963892465676) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 7822230220957683957892) (lf 1116978478823964700) (lf 7231952416195958210572) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 6715425585324827770924) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434569) (lf 918844282663174216) (lf 62127843434569) (lf 62127843434569)) (node (lf 811091) (lf 1103473178908606496) (lf 811091) (lf 811091))) (node (node (lf 88521223348365) (lf 102262098051083) (lf 6789194535126662774806) (lf 88521223348365)) (node (lf 136902151184565) (lf 8043600170231632674868) (lf 136902151184565) (lf 136902151184565)) (node (lf 1745097) (lf 1026937270790029396) (lf 1745097) (lf 1745097)) (node (lf 8523604031) (lf 1130525563669954602) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1335435) (lf 3522869) (lf 76974940848136) (lf 1335435)) (node (lf 1368103) (lf 1008926172627337306) (lf 8191102056431446442020) (lf 1368103)) (node (lf 13624713411) (lf 9150485880549023481910) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 1103464381204840456) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695889) (lf 3342697) (lf 8560199052099731406856) (lf 1695889)) (node (lf 97318390292621) (lf 7084369465202851627036) (lf 7674755362948341383224) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 8412724206189379584058) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545428901930) (lf 1130507970007253012) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1237141) (lf 1053936877918584843) (lf 8781559983183671934988) (lf 1237141)) (node (lf 99517816152213) (lf 9150404810258172526636) (lf 99517816152213) (lf 99517816152213)) (node (lf 8265082710607389065360) (lf 1008916275210747976) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859795) (lf 1103475378200330276) (lf 1859795) (lf 1859795))) (node (node (lf 12819095703) (lf 1116998269764829248) (lf 114359276273686) (lf 12819095703)) (node (lf 105016045559963) (lf 8486367063997741006900) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733373595) (lf 8486511197877514797142) (lf 121510733373595) (lf 121510733373595)) (node (lf 3219847) (lf 1130525564072607792) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3244351) (lf 6272586614173472079880) (lf 9463472261)) (node (lf 11208532105) (lf 1117015861950873696) (lf 127554355527716) (lf 11208532105)) (node (lf 125907840311491) (lf 9150566945342316298294) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132933) (lf 16442785800) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11879456905) (lf 3539315) (lf 6051225687487578062860) (lf 11879456905)) (node (lf 11879702695) (lf 864776898818342940) (lf 8560289157077627813956) (lf 11879702695)) (node (lf 130306155323595) (lf 900825486107148352) (lf 130306155323595) (lf 130306155323595)) (node (lf 1067481769849749676) (lf 1130500273559961622) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 828750302433935496) (lf 1116991672963498036) (lf 8781370836397368541204) (lf 828750302433935496)) (node (lf 105015777091763) (lf 954857686519414828) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430134419) (lf 1117002667207360584) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 1130531060825522212) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805813393) (lf 109960223391816) (lf 8191102050933888303130) (lf 10805813393)) (node (lf 12953559197) (lf 9150548929844295155764) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 8412724223781565628506) (lf 14832804045) (lf 14832804045)) (node (lf 3260685) (lf 1130534360702631992) (lf 3260685) (lf 3260685)))) (node (node (node (lf 17717329929) (lf 3178833) (lf 90169080578056) (lf 17717329929)) (node (lf 15637815433) (lf 1053968765970890854) (lf 6789194546121779052586) (lf 15637815433)) (node (lf 1477237857751474244) (lf 1035927978309894198) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 1071984270166999206) (lf 1103472078054785036) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 12013756563) (lf 123154362793995) (lf 6125057699778824273932) (lf 12013756563)) (node (lf 167133284139057) (lf 1008892085954936860) (lf 167133284139057) (lf 167133284139057)) (node (lf 8707854107422429315212) (lf 8634085138372831739968) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344681134) (lf 1130494776270176282) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 8043618171440365453450) (lf 100064618856502) (lf 127553281785876) (lf 8043618171440365453450)) (node (lf 66524279136309) (lf 1026915280557473836) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104422856248672278) (lf 1117004865827897420) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1121531563521933496) (lf 1130525563401519142) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11208532131) (lf 112157702848523) (lf 107762474844186) (lf 11208532131)) (node (lf 106115691405471) (lf 9150620987438333214772) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025162959) (lf 8634112177562782056544) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195163) (lf 16845979722) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548899) (lf 3457325) (lf 1130531064717836382) (lf 548899)) (node (lf 125905692565667) (lf 1008923973335646294) (lf 8560118000500578123808) (lf 125905692565667)) (node (lf 106115691389105) (lf 7896071254737473241142) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714698912) (lf 9150639029324633423974) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 112711552835717) (lf 3318163) (lf 8781505937789120135176) (lf 112711552835717)) (node (lf 8633913991695749628042) (lf 136348771008632) (lf 8560145035292481929272) (lf 8633913991695749628042)) (node (lf 99740291233317385855918090) (lf 8634031091878768312378) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712016103) (lf 1130534357749841932) (lf 16712016103) (lf 16712016103))) (node (node (lf 152837887811602) (lf 864785695783780396) (lf 8191183108030599725068) (lf 152837887811602)) (node (lf 12282388643) (lf 8633886968994110799916) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192777) (lf 9150539933640156676168) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 1130504672277626912) (lf 2023669) (lf 2023669))) (node (node (lf 8117288054694580748428) (lf 900825487650652224) (lf 101165136543766) (lf 8117288054694580748428)) (node (lf 1581241) (lf 819754095744565300) (lf 1581241) (lf 1581241)) (node (lf 2040033) (lf 9150621005030519259220) (lf 2040033) (lf 2040033)) (node (lf 1040497) (lf 1130534359763107882) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1597603) (lf 3211577) (lf 6272559592575707807752) (lf 1597603)) (node (lf 1324114369164140578) (lf 1117012563684425818) (lf 8191120070829955956772) (lf 1324114369164140578)) (node (lf 15235375299) (lf 9150503894947532996662) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 1103472077786349576) (lf 15772442819) (lf 15772442819))) (node (node (lf 1302663) (lf 3457387) (lf 8781695088973470040072) (lf 1302663)) (node (lf 97318390243469) (lf 8486322014807327686684) (lf 8781587028970692018232) (lf 97318390243469)) (node (lf 8634058124478159274122) (lf 9150593969139103825978) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411765419) (lf 1130517865612050452) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12416376969) (lf 1116987273641295883) (lf 6125012668180596998164) (lf 12416376969)) (node (lf 9002857884217955877012) (lf 8633913990591875072044) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008921229187940496) (lf 1026930673720262728) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2040053) (lf 1103483074781839396) (lf 2040053) (lf 2040053))) (node (node (lf 1318945) (lf 105562445430848) (lf 6125039693076896153626) (lf 1318945)) (node (lf 105015911211163) (lf 864790092957876276) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 1008923972731666518) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 1130534360165761072) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 7231817306008113594376) (lf 11074117765)) (node (lf 15637815463) (lf 123153758814219) (lf 6789194543922755797030) (lf 15637815463)) (node (lf 125907840311429) (lf 8634085132875273601078) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003056068993060733092) (lf 1103496267042521096) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14027202705) (lf 3449251) (lf 7010456379322219577356) (lf 14027202705)) (node (lf 12819226795) (lf 9150485866255372320796) (lf 122059750096976) (lf 12819226795)) (node (lf 130305886871693) (lf 9150503900445091135552) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856929871) (lf 16442900502) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 50031738707987) (lf 837769595577647158) (lf 93468420816916) (lf 50031738707987)) (node (lf 105015642841255) (lf 963864885774172204) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 9150548943038434689100) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 1103478676869480486) (lf 16712130775) (lf 16712130775))) (node (node (lf 123705863938193) (lf 1117002668079775816) (lf 93468823470106) (lf 123705863938193)) (node (lf 7084401006900703232156) (lf 8486511179185817124916) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690034775) (lf 1035947768579670106) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 1130517868430622782) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106507) (lf 3391829) (lf 7453232278088559411208) (lf 106507)) (node (lf 1044931881714614408) (lf 126452293746699) (lf 7674674290458467172394) (lf 1044931881714614408)) (node (lf 12101532530700077006856) (lf 1116992771199991862) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1908841) (lf 1103475376589717516) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 864776899690758172) (lf 90169349013516) (lf 46732801187861)) (node (lf 12953460911) (lf 1026906484464451612) (lf 12953460911) (lf 12953460911)) (node (lf 6376005711) (lf 8634103152771341254720) (lf 6376005711) (lf 6376005711)) (node (lf 62129856913489) (lf 1130504671874973722) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143888236557) (lf 900822184887795723) (lf 6789095455934860443670) (lf 18143888236557)) (node (lf 1405189058732695606) (lf 9150620983040286703660) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 14967038103) (lf 963886876006727764) (lf 14967038103) (lf 14967038103)) (node (lf 2056429) (lf 1103478677137915946) (lf 2056429) (lf 2056429))) (node (node (lf 11476983971) (lf 112158642372619) (lf 114359544709146) (lf 11476983971)) (node (lf 864796144299327662) (lf 1053941277307781172) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 8265145767599913156766) (lf 9150639026026098540640) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3522845) (lf 16846143582) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1130534363923857512) (lf 1204357)) (node (lf 15369347237) (lf 1026938369496236043) (lf 7674728328156437577760) (lf 15369347237)) (node (lf 869299194305118384) (lf 8633941017687197483062) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6778806339) (lf 1117019159881777254) (lf 6778806339) (lf 6778806339))) (node (node (lf 7527046280383705464964) (lf 3424613) (lf 8191237149027105013768) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 7895981168451274506268) (lf 7674728341350577111096) (lf 24741897609229)) (node (lf 129206509478091) (lf 8265105217603160948794) (lf 129206509478091) (lf 129206509478091)) (node (lf 15638241481) (lf 1130491477332590612) (lf 15638241481) (lf 15638241481))) (node (node (lf 12282159251) (lf 954857688331354156) (lf 104463000387596) (lf 12282159251)) (node (lf 6863008549520194945170) (lf 6863008545114027376684) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12396716473473078771784) (lf 963880278936961096) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2007219) (lf 16845635616) (lf 2007219) (lf 2007219))) (node (node (lf 8117414157133615890572) (lf 981890281211904064) (lf 104463671476246) (lf 8117414157133615890572)) (node (lf 1531963) (lf 8264979113515059462196) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 1053958869493825620) (lf 52232909840411) (lf 52232909840411)) (node (lf 991329) (lf 1130507971886301232) (lf 991329) (lf 991329)))) (node (node (node (lf 1409359877) (lf 3326265) (lf 5903633718300100444168) (lf 1409359877)) (node (lf 12282355879) (lf 1026943867054456843) (lf 7453313358275015016484) (lf 12282355879)) (node (lf 46734143692867) (lf 954863184077553718) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731139264581) (lf 1130496974085505032) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1695903) (lf 3285391) (lf 7010429357724455305228) (lf 1695903)) (node (lf 103915460010125) (lf 7527109337371195686940) (lf 122058542137406) (lf 103915460010125)) (node (lf 42336231399437) (lf 1035930176393625658) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224435015574619766954) (lf 1130488178931875862) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 12416458901) (lf 837768496066019380) (lf 84672327663636) (lf 12416458901)) (node (lf 34638441930775) (lf 864785693971841068) (lf 34638441930775) (lf 34638441930775)) (node (lf 5704933443) (lf 1035937872975020104) (lf 5704933443) (lf 5704933443)) (node (lf 2023543) (lf 1103489671851704356) (lf 2023543) (lf 2023543))) (node (node (lf 1297089473536073756) (lf 1008916276754251848) (lf 87971265249306) (lf 1297089473536073756)) (node (lf 9224218816401005428890) (lf 918833287546896436) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224362949183415074970) (lf 1035945569556414550) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211529) (lf 16845832248) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 8559982879317617229832) (lf 13221798021)) (node (lf 12416589989) (lf 125353386180708) (lf 8781478932684030279718) (lf 12416589989)) (node (lf 8412670170696942895236) (lf 8486529194683838267446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616103) (lf 1130531058946473992) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1812111379) (lf 3187075) (lf 6051252709085342334988) (lf 1812111379)) (node (lf 16040583343) (lf 954848891365916700) (lf 130856782774366) (lf 16040583343)) (node (lf 121510062301325) (lf 8265105220901695832128) (lf 121510062301325) (lf 121510062301325)) (node (lf 61030076833871) (lf 1130517865746268182) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10404369013426299748362) (lf 1008906381149601846) (lf 7674674278363839266836) (lf 10404369013426299748362)) (node (lf 7010591510958326464662) (lf 9150566939844758159404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531270608053633044) (lf 1008918474234003532) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577650871) (lf 1130507971215212582) (lf 16577650871) (lf 16577650871))) (node (node (lf 123708011454609) (lf 963882476215304203) (lf 7010591495007622332442) (lf 123708011454609)) (node (lf 69823350956087) (lf 1008905281033994292) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 1053962168028708954) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 1103512763341062206) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1155211) (lf 3539285) (lf 93467615510536) (lf 1155211)) (node (lf 1400875) (lf 1117021358502264843) (lf 8781505956480817807402) (lf 1400875)) (node (lf 13490495625) (lf 8043645209526441345082) (lf 13490495625) (lf 13490495625)) (node (lf 66528037642343) (lf 1103483073171226636) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10182981059645083369476) (lf 963856087935844363) (lf 7010528436916257636364) (lf 10182981059645083369476)) (node (lf 864788446912544912) (lf 9150620974244193681436) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449862223) (lf 1035933474928508992) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 16845586458) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1279038238836817932) (lf 963872580610506763) (lf 6272631657866327261206) (lf 1279038238836817932)) (node (lf 136901614297269) (lf 1053936879261270060) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711950551) (lf 9150566961834990714964) (lf 16711950551) (lf 16711950551)) (node (lf 2007261) (lf 1130507971483648042) (lf 2007261) (lf 2007261))) (node (node (lf 8338730055520019054755) (lf 1008922871206674443) (lf 6125057710773940551712) (lf 8338730055520019054755)) (node (lf 860289795624386718) (lf 7084387493895012302902) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1004422578034032798) (lf 1117015861346893920) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277089) (lf 16846274670) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 6051162634893771505672) (lf 1204359)) (node (lf 125906229502117) (lf 1117010363385823243) (lf 7674755349754201849888) (lf 125906229502117)) (node (lf 869298094524989600) (lf 7822320307239519846454) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7181459491) (lf 136347898544240) (lf 7181459491) (lf 7181459491))) (node (node (lf 1187979) (lf 3359079) (lf 127552476479496) (lf 1187979)) (node (lf 1351106279510458380) (lf 774704906270769180) (lf 114361557975096) (lf 1351106279510458380)) (node (lf 120410416439491) (lf 8634058113476532584506) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076801099) (lf 1130496974890811412) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7896026205551422750854) (lf 1008900880973791243) (lf 8560172032700990390284) (lf 7896026205551422750854)) (node (lf 1387139475112869924) (lf 8264961094718503436332) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 123709085556937) (lf 981894678385999944) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023603) (lf 1103509462792863776) (lf 2023603) (lf 2023603))) (node (node (lf 14966595743) (lf 1053947873035026443) (lf 7453367393773962166294) (lf 14966595743)) (node (lf 1414164371814629402) (lf 7822284277342989189172) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224209946) (lf 8265123247394833252438) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 794689) (lf 1130514568956166192) (lf 794689) (lf 794689)))) (node (node (node (lf 2483134469) (lf 3473723) (lf 7674521149379438624776) (lf 2483134469)) (node (lf 127005875364007) (lf 1053965467436007520) (lf 7453340379872779288612) (lf 127005875364007)) (node (lf 55531042054213) (lf 9150548930943806783542) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134550210374361710628) (lf 1130504670667014152) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 10805715085) (lf 3391859) (lf 6051207673089068548108) (lf 10805715085)) (node (lf 8707709976289488486540) (lf 8043645193033766928412) (lf 127556503011396) (lf 8707709976289488486540)) (node (lf 1495237412451287052) (lf 1053944575842664506) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726061) (lf 1103473178237517846) (lf 15906726061) (lf 15906726061))) (node (node (lf 12416458889) (lf 1026919677798285323) (lf 6789122476433113088020) (lf 12416458889)) (node (lf 34638307581975) (lf 900814490990870572) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698586323) (lf 9150639012831959007304) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 1103496268921569316) (lf 8121147447) (lf 8121147447))) (node (node (lf 123705863954589) (lf 1026930675532202056) (lf 7453223280784909303834) (lf 123705863954589)) (node (lf 12685107373) (lf 954862085505450036) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 9150639020528540401750) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 1103503966845255736) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3440973) (lf 87970057289736) (lf 1122313)) (node (lf 15637880997) (lf 1117018059967332363) (lf 111061815083046) (lf 15637880997)) (node (lf 57729796874309) (lf 1026920779055136822) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118798886) (lf 1130485979237498892) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013707411) (lf 3383707) (lf 7231844329804901122060) (lf 12013707411)) (node (lf 167130062790700) (lf 9150548916650155622428) (lf 8560289163674697580624) (lf 167130062790700)) (node (lf 8707854109071898132676) (lf 8634058116775067467840) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407411994799) (lf 1103512760656707606) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120409073885339) (lf 100064618741814) (lf 7674728321559367811092) (lf 120409073885339)) (node (lf 9076653869361651826838) (lf 1008900882047959084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 9150611993433217990732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693419988264484920) (lf 1130514568285077542) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 2885984291) (lf 1026932871938015243) (lf 8191183115727181119514) (lf 2885984291)) (node (lf 1432213955031851062) (lf 9150611980239078457396) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 12913288357932669026382) (lf 8486529217773582450784) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3227927) (lf 1103496271069052996) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1155085) (lf 3490135) (lf 6789194527430081380360) (lf 1155085)) (node (lf 10994736881380117200906) (lf 136348502524016) (lf 7010591507102250238000) (lf 10994736881380117200906)) (node (lf 1663051) (lf 9150449853951027707962) (lf 1663051) (lf 1663051)) (node (lf 62129454227529) (lf 1103489670241091596) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10537312389) (lf 1026906483658555403) (lf 8191120057635816423436) (lf 10537312389)) (node (lf 3959873587) (lf 1053928083168247836) (lf 3959873587) (lf 3959873587)) (node (lf 14966972619) (lf 1053947874377547840) (lf 14966972619) (lf 14966972619)) (node (lf 13577312605488242360368) (lf 1130531060154433562) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 86322065875085) (lf 1026922978950807610) (lf 8781388851895389683734) (lf 86322065875085)) (node (lf 1515703) (lf 7379517383576880857140) (lf 1515703) (lf 1515703)) (node (lf 15101239497) (lf 1008922872280514644) (lf 15101239497) (lf 15101239497)) (node (lf 1810621) (lf 1130514568553513002) (lf 1810621) (lf 1810621))) (node (node (lf 55528894275589) (lf 1053958868151468043) (lf 91270202834976) (lf 55528894275589)) (node (lf 4362592313) (lf 8486340043499488362550) (lf 4362592313) (lf 4362592313)) (node (lf 6510223393) (lf 1035953267077333092) (lf 6510223393) (lf 6510223393)) (node (lf 3227943) (lf 1130531063375659082) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p37416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x924223864a89270b4c03b93df00ba3fdc3b9876f0eda1c9438882bb26d63a641f983f707f20ccc1a4835306564f9420f80bb27a6061c9f68493161a2c5418e8f9327ea3bba58acea127ea3a52586c769162a2c3c11d86d516194fd603893f389d64dd29f6c7730ede0aec20f818707f24fc49f684939dca01c424953f19dda3cb47638f931d4203649f7418780ee061c9b253ef863a0db408693bf10594fb603b82931dd63b0c06c81c9012600cc02393991c6d124e27587730ede0aec03b87250e463af47728f2901b24fb404b80930962061c07593150842124c0868f3d0fba1a843d3885909194fb60198047273238c29dfc8d70fb53a663b9876f05a601dc9ef82bb1fee028c0d581a7034606749f18073277e3af47728f051e8613dc9d2807702d605b4049804d1d314efe7fb82d300ee4f7c9f18073033a068c0d381ab01461dcc3b782bb277e3c347768ec71f4e13dc9f58e3b008e024c0b593a4a7d700e49f4c061013a4dbe9b787b4a77f3fdc169807727be4dac9f181df033a06ac05b87730ede0aec02e87210e320a4c9df83490482094c33153bf8ee6107c78b8073277e20543d187cb100a09f49f3840716761b6404e53e79f8213dc04e53bf80ee1dac3b482df05c6101c37b8fbd277e4e147dc53e3833a068c0d381ab0ee61db47b88eeb1d863e1c03880d909ee02743e587cf0f461eac40a87df27c6107c1f7833302194f8e3b6834907de0fe412982e70de23e2a9dfc07309ea1a8413e9369a6d2201a9b5c02b274600bc00c87730ede0b4c03b93df05763fdc3b6876b0ed208cc11a83ef26c20fdc1fc8093016e06ac0d3819d02d612bc20f825326d64efc7638ebd1d6e3b4c76c82930d42165c5aa53bf8ed24f8c35093bf16ee2dcc3688b6aa77f1a8427a876b0ed24efc1498ee51e863d1c2cb86f11ba54efe7868eed277e3e9a9b5d36b1d854f963b9876d014602fc9ad53e380e63e7c79e8ffd05264f8627b9374a6d73bac7c38f7f00e2036427b936aa7bf1db43b481ef051d4f7601c8060a7b70d241f7531fa63e0b7a9ecc2c90eda0bc41f953d78eda02749ba87cf07f21eac1f787ff066608a29eac3f906660fba9c9d3930ff54f4e0bd93b0a7a300dc03053cf80c200dc75a53cd91ae1fea9e5c8d90fcd4f263b9876f0eda1da415f82c300f60b3c9e253c785864f160f4828ea78723643e653c1833a1db4164841307e54efe03993a4a77b1fc40da53bb80e6101c9db535d8ee61db49ae53b98eda0fcc05d83f909d64ede0d9809d276b4dbc3f853b3824606429d8c76d0ed64ebe03c8164a6cf4d9c0b780771d1d4eb61fb82c9083d4d8e392871900b601741ae9362a7571e8c9d4c7b500c110463b6819d08220fca9d3c0d9273f07849cf53a581b202743e587cd0f9e1e8c3d387ab0fe21f9c3ef81b502a6173c08753a383464d5a9d0c00100c14e7e086939d84524e6e3f088b710014e66086939780c24e563ed939391ae1ed29c8c8d90fad4e3e46f88bca71b1db43b4937f80f64dfa9c5c1e127134e0411453878f9e02729c2c4c90955080618e804304014e0e3f181e104521ebc40148ab91b622aa9c0c803013a1ebc3e953798eda1dac9bc537f859e0a2a9bec1e104514dee2b785f6a6f3038c0b453778392024a9bac2df26e702749b8c81526df235c3e5536d84b6107a9b5c59702a61f9c9b4c7a70f9a02729b3c16b02da05bc75a8e8f26cb013404953638eda02bc05883f6a6c31db49afc0a3117302941fb47b18f6222e29acc3f126b14d7605280c726b7107c1f943f18f1a0fc29accb7d0f1e2de29abc76d0ed64d5603c816887e31e545bd43ef87e202d41f753538eda1da416b86eb016e0fca9a3d34710714ca61e385cb26514d4608d835c903f236c40f534d8e6a4d329a7c7470ac94d36182832ca6970f0408093489053237c41453498e5e0c1c1c6832ca68f237c40e53458a6a154a460c8c10e194d0e3f58871919e21c29a0c39f267f22244488840a67b21b4440c8df11014cee2b2933990da21e646f8878a66f1db41d983b506260a2299ac3210f6720943d988750aa54cbe997872c9043233c410533387261062998c5390b3915de2bb85f6a65f00ac0168632a65b172c04581cf03254cae0fa82d105114ca60e6808b03254bde390871325ed4c9e1e38780a64b0b3c143452f859a0a22292c525014e14ba991c5330aa14c8600b802d08a507ae0f581e92639358e1d9931d1ac301ec0f482cf05110aa60f482a9050d357639a838307860caa6adcd5b1aba19c433e8d629abb359c3398d609ab7357c6ae86771ab54c7e3fd88d710290ede3b683bf076d4c763b683b6a6370f143c05319916e1f8298bc3bd060e0caa98ac0ad016600c20f6c1eb03da1cb2989c50301754c462e184e4a61f170c274530d814202bc0ec530b8eda3312984cb3b077e3202983c6c50f01181e303930589f614b2981c7690eda32fa980c2cb0dd117c672685971ca517b62f880b70bd94bfe0cf860709f617ca111c223042200c297ec6c50e461c5497dc5cb079a1e0297cc7230e2a4bde1e392f58b961e02979c1ef050d225646d8894a5e3170c3c052ef8e561c741bf823b06b9148e24185a08a3b147429180ba91bb237c46e52ed81d2058a975c5410a8600c2974c6cf01394b9e17f83d307394b960f782cd04814b8e2e785390b35) (ReplayFast.packedGroup 6 0x503c79493ef1d3d50d60e48aa0a6b71c8438c8665161e1a847c58f698de2195c6314b0f8ed231b463486d118c124967fb84f500ea16647ce84930eda1da439287190e2224947a686a126b60d749f38f5307de4d841fc8b0f286a38cc1308f690ece1bc43ae8e18a86b02749ba93e30f960a4473687a3030e1ed49e88e9c961f3d4c7a687730ede1da4392871105763c94135832b05262c3c18e81351d394d6e7fb84931f3a13d403a876d013a1f2c3d1881526b63da437882e707f250ce1bf83eea6b709a412f8e3327d63c92492c4f500ea1db43b4807b059e0a2c147829104123c9420893e727d638cca0d82690de23da2208c76d0e4a1c640ce841106ba0fda2ccc4930eda1da40d3935b092616647ae4817902e021a36bc8d90f8519663da80668b33069c54989250b323df458a81e11f3a1db47f394330cb23fdc36b93d71f3950ce7fb8f9d052a3a0c9c28feb09e2505e37b876d282e1e8c04e88150f9e0b9c3d583f90ffe0fbca18c33326f9196e0f0876d0cb309f440288070f461e9c40a87fd26fa0ccc1f783f905bd16667fb8f7d0d4213d40d38a93162a3e743b494170f46205437a82e70f26386a1cdc78d19790b8632b86590cb6078435087730ede1db43b5876904fa201440387a30f4e20543fe937d06660fbc1fc82e10da22ddc6eb93030576085c2cc839b03f2381431e938f8e1a4e3c44954298f06375aa0fc04f01254ece9d98aa0a6b701ec167828b051e507c1fb8209069609b40d387730ede1db41308269057604a4167935aa84b01cc0f0940d04fa50763fe93f591b2201a9f8c1291c994dce9fa87fe96e3074420f49259fee124c39087190cda50c44928b7100e61da4a1582791c221b4ca124b718eda1da49f88e0c924b2dc4a18807309261c64390866d034e2a4c7fb8f9d124a3b9c0f0940d0ff61ff43d187a7102a201c13e86a11df24e1477d86f728392496a18892516e201cc24987190e4219b47fb8f9d286e50cca1a93730dee3faa9b9c0770ed61da4a148e0d1c2a024436c84ab01724dcaa1ac073284e50d2a1bd43116e201cc24987190e4219b47fb8f9d270a509ca1994359ebe07849eb54338ed21a8437a8e0c924b124c38c87210cda24947fb4b71a862124c38c87210cda3fdc7ce93c91d060a54492c76916d62dc43668924a863124c098941f1ef950be3e588d70f81507e3b6876900f60b3c145941f27912a8603b804701252a6e54d8aa103fa2bb2a16c6cd15f150ae3b6876919721b3465a54298eda1dac6e78cb7029a2bd29d9c7730ee204a49d9538589f24e12a13c4f51fcd50967ae9423a7025032a10d3810459507e03b81a70eda1da4167828b07ee0aac1a5826aa6e7069c3b683f307f24dcc173541d8eda1da47068cb704f20b8aa0dd37305c550663d194178f960272a0ac22b2827076c147540d83c208aa9c2c0770ed61da49c24e999d322002a05c80101b23a629f8c279196d4f9e3b9876d0e4a1c641ae841f07dd4f86015828ea6f300d40304edd828238ea549c07926f124963b48b6d27ce2dca249cff71dba124c9e482d300ba1db4549819d08220fcc1fb83f906660d4c11d93e11d060fe43b58295282213ac27884f7124a02ec06681d70be64012492c769126a24a436a8924a7c301cc3b58e7527c24bfc7d184f1013a4f8c3e68e3b0f4e091c12a88071e5a3eac14b81df0dde09f45b693e78daa2dea9f0cec71f2601cc7d384f727c638ec12393e11e5a4d5c9d8817901a64fbc75053e3806a4fa29f0c247026a4fc2549d3c905a61dcc3b693e3083e0fbc1f9833306a606ac0d18a9327ce39d2549c7730ee2064c039940b052a2a4c9f084f7013a1f3c3d587df28194f8e03982d30eda09141a4825107de0fdc1fc81ab27c6504ca088e6927d63882a09cf2d27d638eaa08c073052a4dd29f1c4f71fdd3b7624993c9271a0b4c7fb876d1ee239c4a088edd06924f8c1fb541180de0b4c3b6819d28220fcc1fb83f906660d4c761937528120a6471b82471e5150463b584f109ee3e0c97f8f86a81f034c06c93a31dd53b7603782d30ee61db420f8f0b07de0fcc1a981ab03463b0c7c38edd1dd52a4e78e8efd27f205bc549540d821a036477b540b9cbe3a2473084f72801502604e87cb0f9e1e8c3d587b50fbe501e030800102194dae9b5809ca80b1a847dc48178f86236440b53fd80fa13e405d53e780e60b4c3b9876d083e3c341f783f306a606ac0d18ec71f4e3bb476ec4f702de4e92586c76d0ed2300c592827918d1124e24982450926013c169807727be3fdc3b9876d27ca2c340d581a70346067420f83ef0666092411d93e71d723b1c7648edd080e1bc467b53e7a7fa13dc3b9841f162a4f9ca008eeca8074fdc04e53e7962a01dc9f39403080e4fec67b82910de2024c7c5816b2775500e771940181b24fb69f6809ca7ff23243ef4cf78ed233da9fec773083e1da47d3900f27f21bc467bcd0319f61b5467b53fb880e4dd29f0ceb91d923b6420393e0a7f33c742038fc0a7cf3b2477780d9021a4f9c9fbc7df27eb23243e753ed8fa23a6698c810c961b0b4c9f2849300ee4f7c02e87730eda0fcc1fb80bb07f2107c1a993d3161a0a4474c536b8fa60b9617287af8f5e206a74ccf9d27e62c5603880731dd52c360f3804f00ee1dcc3b787250e461c843888097030e0cb40758225262a)) (q (ReplayFast.packedGroup 6 0xe843b487d51547305c1c8878d18d51f563b4837907021e3467e43a18e4a1c643b48c6d06b60de41c08cff0f323872181c7730e221c9438c8769073e0e8418182ff05fa03146368bef06ea0cb419587d528a62a4c1ad47d58e4a1c643b68ef128ea1f54715947907e6069c1ae93530486124a3ead47505221dcc39287190eda091c12c835d1dda069c14a83f31cc2061c20f40c5a8961f54a398e2b29120314a3a829115464f0477682951cc252145504aa3818a1dcc3b887110e4a1da4a438191065a2a8472e8aa2a913098c12e8eed05263b92a43cee31dde521c0d38eb7021a1f6c3f088d7116e20b4400836d26fa101c773824d1dd9521ea3a87730e4a1c643b683f707e6107c126812306b952163b6819d03920fca3eac2911de2390ca418e7d15263b34a3e8ea7021a1f6c3f088d7116e1f54400948126fa010c7ab82471e69520e14b82951e6a09647cb544ba896520c7784a9383422a4aa41d47f052201843da87b711ae23643fd87d726fa3d5ca408e7d052e0a5479a82431f2d520603c876b0eda51f475380f302d605940b380a3002e024aa3ec0790ed61db4a3e547f80f21dac3b68035006e39f4753947d81ba05fc0b3544b80e61db4a3a947328f20fcc05b81a703563adc77e810d0fb61f8446b88b70f6a1f4404e84f309de512c77c5479a8ea1da41fc947b1dde51e41b688351066223c45b87bd100201849be80391dce090c772547985223bb414a82931cc23b940279478a8f70de41c18b8ca8f301dc9bbc773083e4f949bb5473a8ea1db40d1945928e60fcaa3bc1c9032d51d616b82c905c151ce0d18a9328a61dcc38887250e321da43b68f9d05de103c1fb832d06ba08ec5f586e317c651c63688ff6a8b3068c54987250e321da43b682db05c20b5c49283f728b20d72a37c2ff07b20e7a0c3c0bf030d51b63b482d728d713f437354698fae23643db535d9dd61a8477c40c5814603149ae45f18be238aaa33c76928cb140c373544d81b216629f9d44d05b61dcc3b682e105ae4fcc1f783f7033a107a9f9d38d289a516c16d82e105ae1c9438c876d06ba069c1f983f927e5518e3b486e6a8c313f405d53f395262c549f9545f8caa1b8a9f9c76927e61b9aa2ec5030be5516e16d82e105ae1dcc3b4876d26a6107c0ce83f728b308ec37153538eda0fbc11d9352a8af1db40d3834b07ed515605e8aa0a8a703749d15365814602a49b24e5da8a6515472e816d1cc151560b9816f1d29514e74b8ee302e23992a26d44d28a30b5c3b48925289f02dc37349258eda2492a26c2db05c150d617e9434a87f043406c80d51d29201646b8804a86f50fca1b8e70a8974de4a0b535b80f60b3c3b6876926b551263b587690956505c25880350109511e9be8f7ca88b23243ff5443821a3b0aa1fc299052a3ca2a1ec7f50f4723243dc4599813a4fdc08a42e189263d7417085991fee3e74249876d0e4a1c6473c835d27ce0fbc20882cf1da21e8c7db543ba70208aa3d1c3f906723df40f082290ff61e8c40a876d05be0b9c13c86cd180d3da639087190cca3da47ff5435863e4d1c1cf543391be20e2804c6f70de240227f9c6571fe524961f9837907ed1e9e149942485c3124c7ae84930e321c847fb8f9d05c21db4a1983ef0e4a16641ae94350cda24943b487a6a86b3fdc3b68769286a3dfc7af807b059e0a2c14783f30522076c0d581a31ffa3be427b807127ad50d6a1f87690ed601f43b6943b07e550cea1982e10b323e742498ff7287a50d2a20c0b707ed50f639287191cf20d74a1e943f859e3df2a1ec7690ed601f43b683f7287702dca1cc4af005e0a3c7be54358eda1da47bf8f5f00f60b3c145828f08220a4401581db27ce4e8c1bc8ef907ee01c40d593d709ee3ff2a19c4930b3250cc7fb8f5d0e321c843368ed10e321c941ae8b0f06723edaa19cf9d09263fdc3b487210e3224943328f5d0f4f1e9c7f954178ed61da403e84ab1d0613247f5492589263d747ce825f00e6196c1498f3a8f5733f43c68cfe85c33fdc170892509ea01d43d58f9ca81f1da467a8cf70da233fa73cc76d071e50ca3d5c76d013a1f2c3e787a30f5620543ff937d06660fbc1fc86f505cd0b8617089251fee13d403a8e79271a02743e787ab0ffe503c71b826904ba3e2c794865728230774115540f813a1f3c3d587ff0f961e8c3da93eb1e52018412f80031f16195c1154e7985c23fdc27a80751f3a1dcc3b782911cf20aec12f8f8b0de2506a73cd3c900ee0a444928ff709ea01d47ce876d0ed20b3c73c828ea6b70a2c14782911cf3076c9eb47a78de2195c70642e1924a3fdc27a85991f3a124c3b687250e320d749f383ef26c2067420883f901560b3c3d38ec32822397c9e98eb705c20a441498ebd009e4dda170c6a100ea0b84a1247a7892616649f38411059e02ac3b687190e4a0d741f783f9033a4d844928ff709ea01d47ce876b26b63dd4a088e7927a63bbc06c940f25fe3f042cb81e127ae027414882930f9a3cc43d3804f0fce024c0b58152a81f3fdc249859927ce10441678f75124a13d403a8f9d282e3ef29adc4930b324f9c20882cf0e321c941ae89251fee13d403a8f9d067250249ad940f271638daa07d3e708220b3c3b687190e4a0d741f783f926c213d43b9876f0ed2098415d9435026a503c3509411164650de1498e68a81f) (q (ReplayFast.packedGroup 6 0x3c0404987891dfa17cc65d82dd18f6074420d4ba9818a0cec77683a10ed21db44c28291048a2ea477380b90eda1da44c18eeb05b2078413f880911921ffca068b0d8caa1b821d0c76d0ed203144c1898505220a2c77582931dca091412f8ee71dfe078413f880911921ffca0686550cae1b8c780433b85224e3419d8eeb1dda0a4c14a8ee51cc2013c73c82e128ea1c9438c876d07420fbc1f993531057069c1ae43a18ed21db44c29376867751d43b4876d130a1dcc3b583018346059449283f30537072420f40c58ee61c4439287190ed20c0441c88df10160314a3a833b26c63bdc549948b28a60d74196823b074201e43b5876d034605940b5948b047651d41f9945928a61dcc3b887110e421dbc3b493c10486093c17a81970c9a1b8c03f8ff7105651cc14d81fd1bf21b44700429b85363c1403993b890571da45f78e0503fa0a8a3ebc7951c351eae38887210ede07e4149864d049e3bb21d0c6e305c10d0e45b87d101390cee73c80c486070bf418f40c586760c0c7788a93074203147cb834304ae3cd43c9949286870c0c19d8ef105222a8c5868f76818b0cec1818ef115263b341488aa31eee0e84180883911be207414982951cfa51f475380d5018a0bf418f836316190cee1818301107a233c415883911be2074148833305fe1eac549948b1d9a2a8c7bb87d71eae52047d8833b290e0d0aa40c24504963cd41498f968faf0ccca45829115463ddc0398a931d9a0ce47d887d705260a5c7cb8e7d04c6390ca4080b7034a3f449f584f309de5256a0b8fcca903030403c876b0ed21db40b4801f005a4fac27580bb095e0b2ca34cfcd09ea3f62551c0790ed21db455147d79f6201e414887690eda3cd418f825d04ae390c7cb87d71cfa0a547bb8ba983d20a323ebd47f15263b34a3e8ea701aa4f44a34948086872a4c199948b1d9a01e414887110e321da43b68f5706860d8c5d48f35048e079c12482431c860a343b38f9728fe3ddc14a80611cfa1edca3e88d91d4e1f5c06a948106ca0d9c67e4ba986c62a4c199948b00f20a443b4876d17524d5c05a819905163ddc14982971f2e39f4126947d028d2ea639287730e220d8c0fc832b0666522c03c82910e321da43b6802b01ba0a347538f77063a0a4c5d48f9706d2093ca48c76717d9523e0cc93d31cf9522e3b6947528f7068c1fb47ab85fe0ccc1818301107a233c415883911be2074148876d1de24e34a3a83ef07ee3bac58a81a7033a3adc3d5874528f60ce473c8eeea8f73bc419994750eda0fdc0ce81ab1dfa02dc1f787730ed23b9c1a18363083e090c12686e71dca38ac7fb87d589ee4faa3d5c773291607e43d583630672107c1218ee68f571da4777831f07062fba181c2910ee61da43b683d10faa0c0c1ec83d314fa33fc3d58eeb05160b14a3cc38f082d1eae3b48a7d07a20a44392876d152651e46ae8bef0f562a8e146828b005602d49ab47ab8e221c843b787691d863ca419f833703fa3d347ba8e0504a61932181c7d507a21dcc3b587250e321da43b68aa307aa0c0c3d5807915260d6ca428c168f570a443b4876d1dd6523c03d87aa95471f541e882910ed21db453e83a115263baca4787ab83b60a32181c76906060de41c087aa86071da45518c6c86031c9438c876906060f443ea83a306020bfc17e948f15260e841ea9491292a0914a3d8361182d525654980790ee61c443b587250e321da43b6835b182e2e3420c832d033203740b454918e4a1c643b4949128f635741ad8b8ca9231dcc38887250ed22ea460b83750655523e148876b0ed21db4775807b051a0a2c01781ef01720b442578ee71e023be4114807509ea4e02a44c7d301391f561e882910faa523ca4883d517b65254a44824504be095c7158ee71dfe3bb49be829510061fec730888f11ae01dc02787bd102a0b9c37d8efb0186025c26a8ef308c6525e01d8064a92b2f6c3b987250e321da4a4a824306b23b9c60b937d0832200c44787e3025a04e4a1f8eb6a92b2f6c3b987110e4a1c643b48417182e0d6411d824919ea1d9c77f8cfd0cee33ea5edc2910ee61c4439287210e321dbc3b48ee505260a5c7768e6129260caca4a83590476093c3b38eff0c9a3a545ed8be30ce62fb274aceef05221dcc3b481fd063a33bc74a81870831525677787730ed2305c5c68419063a061c74a54938e221c843b7876904ca1934a498c1718b207f4a3d549386f20dd45d481fd19dd52461e887110e421dbc3b48c6d29223b941498eed292a09941ba9492a92b1dcc38887250e421c643b7876906b20cac127949397de19340fe8e04a9230f443b987250e321da4a4883591dde090c776841707f633faa48c76904ae0de47768cff05ba386aa47c7d50ed20f641e98cff29160e3ca46c3d10ee6105c7778243066a3b9aa45c7110e4a1c843b787691dca35741498bef1dda07f4702864d04ca1a5477783671c391f561e887690faa0f641e98cff071e521a7a3c1fd0cfa3d1a20ac277082a4f4ca1b8e75052e3cb2a43c0790ee61dac3b69485883206640e48164a8f31da43b987110e32512c20b825b1c361d9c3ca8e1ca89701e43b9876b0ed21db412b8391083638740cc816503a21e5c6f847d595260f441d083d50fa92c3654983a105221c9438c8b0c8fab2a4c1d082910e4a1c643ea8b0d86b61e3c58647d59526) (ReplayFast.packedGroup 6 0x1db420783ee9107236c441486f9de22a4c76648399d6e514c749433b91b621ba180c2fd0641059617e839e818b031419d83011dee05947e547d59f621bc41298fd487370a3c7bb416595261f543b9876b0e421c643b787690eda0e6c4c288391306105c20d8391033205a40b293d30056074415f82c3051e091412f821701720b4433285f328962c8c3b5876907b231146358c4f18b2318458785d10ce64b82591c76b0ed21db49818c9f197a32ac6598cb50ba219cc80749858faa1dcc39287190ede0d841ad823727be09141bc82bb16450e6e3ea87730e4a1c643b783f916461eac1b0835b046e4f7c1cd47ab87f21da43b689850f564c0a4c1c7690eda260a59ac6f719752c8e3b4876d165e2ddc1ea8b349307261463d48398ed21db45c68b2e8fab1dcc3b7876900f601dc15f89288cb70dfc1ac44158ed21db49be822928263baa180c33b0ed21db4a3a82e10602513c1f94301867603141808eed082a3b9c9f993c900ee0b84a3a87730ed21db41fc945126c64f9420f819d07ee02ec19985011df201d432d82df1dd6206414788c903b61ffc1144415a7e64f2403b94750ee61dbc9ef945b0737091415d4301a8ea1dcc3b5876d00f20c0219dc0c50e4a1c643b4876d067651d41cd84151526522c0d1892507e60d74178823b16e61b8ca388b6a882b03141cd833b28ea1dac3b4876d082a0fbc1fb82f103562d5477e85d70ba22d342bc8b5c882b03141cd833b28ea1c4438c8769082a0bc4207938d16e63bac3ea824f04761d9c77f8b6b0cee2dd23eac7691dce509432a8982882b031419d94750e4a1c643b683f3034e105473c835c882b1db4a3a83f303563bf40548243049a4d4c9ef8ee51c563fdc58a87d487370ceca3a87110e4a1c8438c876f0ed21db45bb82f11c360fbc1f981a3034e2c8c5b2835c86770cec38887250e421c643b7876907363bc441c82f1130a10541ea8e1b16460d645b2c243049e08ec77f864d1c2219c47024b238e221c843b7876904ae09941c08eff0c9a387433e8e04882b0cec1cd8ef110720bc44c282eb0e4a1c64591823b06b2099420a8efe96471da4371940f1e0120e61cd8ef106761c4439287210e321dbc3b48b7707aa0f6459a8b2306f22dcc1ac8243049e08ec77f864d16d619c45b2439b86761c9438c876915260e6c1258361107226141788b8d96ee0f6459149858ed226141e983d919fd26163b48c6d07aa305a41cc39b04ca3f5420a87690f261e7470d44158ed21c8438882570ede0994326841504961c646778cfb0ce219a467a441585e20e445b98b650cfa2dd21cdca9300f21dcc3b5876d290a1c9438c835b06761c44390876f0ed20e6c60b8cfb19fe0f647668fb106723d5c121824f0ece19347ea8cfd0cfa33ba1cdc7250e320d6c19d876907360f541e98c6c87371c9438c835b06761c443b48ecd07362c8c20a825b042e1d9c7ea8c5918d619f463444158ed61da46228fb10ee61c44392832b1e6a2e3418e831b06d60e7c63588390b12237c61a83a190da4d121cdcfb10ee61c4439287190ed20ce41b283691eae090c127832b29210cee3b987110e4a1c643b4876d26062cbc17882eb197631ec19d839b15260e841ad8c0107ae3b347d8833906ca3d5c5cc824306550e863b6876919764c0c38887250e421c643b7824b04ae09941b0864d180232cc1eb8fd50ce219a465a439ba6061c44390876f0ed21db477883d718020e6c12b826507023bfc3268cbd0cfa32ca1cdcef107423bba19dc76d0ed232ec98183ef07e602dc0d181a70dce39e47fb84150da208ec65a40c58e4a1c643b4876d018a4c0c1cd947506762a4ca4581a3124a0d7411d8cbb196a260e371947086770e6ca3a8291271a0cec3b68769018a260c7758e79130a3b9c20a81e1034e09fc1fb8809066623243ff937c930b1dcc38887250e421dbc3b4876d0486093c772832b0c9a2fbc5cc44159d6e3bbc39287190ed21db4773835d067230021cdc33b018a4c0c38887250e421dbc3b4876d07363bc420a825704ca3b943268cb303fa2e646ae837518f61eae1eb8c00882b3bc43b4876d130a0a443b987110e4a3bbc1d08c7b05de0a2c7758415291a0cd4772832b1dce0a5c3d58b991d2a398220ac76905221db44c28ef11dde0e8463d82ef05163bac392871918022f6c121835887434c0c3b987110e4a1c643b4876d07ae30041ac8243049e0cac3b38b9906d632f21cdd3030ee61c4439287190ed21db4549839b06b630041d08c7b07ae3b347d8836506d20ce45cc8cbd1eae0cac124876687431da43b689850ed61dcca42439ba6061c44390876f0ed21db412b82650c9a32cc3c98c7b07220e0c65e8b991e8e32ea19dc0c526061c4439287210e321dbc3b4876d06760e845498ba907363e5c20a8c7b07ae30041b08375048a094c5cc8f2d0c9a2fbe0fe8cb2882b0a445518f7115263b1c7cb8ba90ee61da43b68379083630040cc8415067e09147a8439b97521da43b6930317de31ec1c8839a97df1da43b682dd19752ea61488aa315264c0c3b987250e321da43b6841706b631ec60083d71f2e3ddc7d88407052a523c78843a1818a0cec3b987690eda3bc477683a11dde105c1fd8c7a87433bb4062833b1de21da43b6898526060a443b9876b0742029405a80b917523b9414982991dd6398414682d10032)))) (q (q (ReplayFast.packedGroup 6 0x1da4373839a9cd34dc417348db873232721cdcff7295e3fbc46d819b034e1dcc3b58e69083650a4a2c943907363c247ab8f5f1ea21e24a42439b9cf21dcc0d3819b083602d4054876b0ed21db40ed81dd07360a3c9b787891e163dfca42c4010b2e339273cc4f700e202743e788c90ffe1dcc0d3819b083608a41998fcb0f12521473c8f190b2e51caa42c7891cf21004a4294729cf301c427b876b19ca39e4a42c5971f3d51663b988db034e066c20d84f7001202d405487690eda3b9c7788ee31dda3bac3c48401051e26b40ed8e78a8531dcc46d81a7033639a420d84f7001201cca148ee71de23b8c77681e1080239e2734c0091dee13dc46d819b00e202743e588d70f6a50a473493dd28b139a627b8071013a50a4a1c87cb11ae1ed43e088db034e02d405487690eda52cc3c48e690b2e3dfc14593530522521474254b380e202d405487690eda3ddc14593530522521473e4e6991b6066c7be8009016a1dcc3b8876b26a638140c98ae102de4f747345439816e02d4054876b0ed21db4a1c542989ee01c404e87d1116e21243e588d70f82236c0cd81a7016e02a4a1494b30a0a4e1478b8e8302de5122a59c8db03363c5ca5788db03361dc430780a9016e069c27b8071013a1f4445b884928521f2c46b87c10eda3f2c3c4839907ba32c40d885fd289150a63b58769296652d4a148fcca96b1e241cc840507b952ce3b587690eda3c4478c83990d42165c64f48db91b63b42a14c5970d4250a2a58c4ed013952be46d81a91da152b605a80a90ed21db40ed81e1051e3b0a46dcf5d2952236aa55c2910515236e46d8fcaa8b702d4373540b8d423dda73cc09d0f961f3c46b88c9102a1ffc173822b0d961954a0748db816a042473c8f5d0012104477194ab00123b8c05b80b50ed2502c19c8f0f081e516c36482e0917f236c45f870ca9573d7473c8109016a1db420883ef0666502ea059406a9530cfc9cc54a783c20e64a52c29104f5528604e87cf11921ffca03549b9dfa067c77154738ed61db4a3983d307ae3292a49c76b0eda304467283d918ed524605b80b528c539e6a488f5d0eda4e6419983ef0ee606bca498e79083d524e9cc8339066626147db5491a9364e64a4d81af021200240d69491016a3b9c7ab80d9189e524c5c687df1cda05ac0b688c91d3a211c9b294a11e9a528e1cc83daa937526c7ae54a185224d4c1558f511e4a527e01c82df00c252763d18818a92700247738071292202d405487690eda05bc0d994930fee0e6445b8f4d0f8e0a2c14880350105524e06c80710fd20542a48c76d07f2524419983ef2936524a1cdc0b501521da43b681db03c20e6aa4dc33f1f951fa63b587e90fce232446c87df0fe6043c0da85610bf217b2a49c3f90eda524419983ef035e00243b987711eae0cdc1e983d71ea6524ca4cc13d0321524e0048ee70eda2af40b6813d1d3952469cc8f5ca90b00d4a42548f8caa1baaa42c16f0105504e7c78e051e95002600480b7016a1da4708948f29225214a09549180e63df2a09d41328125142a47c1a51fdd504e0d28fef28260022a46c40126e900260048f5ca90f00d401b8e6d28fa3a72a09c0b7016a1da4a09948589ee1b9c7fb547f9eee0cdc7ba547188020b9aa1fcfcd066e3ee2a09d45103463f2c19b943f28263ceaa25ce111eea0914794543f9c223df403993eaa82709147db400980125142a03c0b501521da43b6937d0452504c78553998226223c40182290016000c9cc4009a87e069405a80a90ed21db40048113111e200c9be822928263e1a089c7bd0fc6501a004d43f016e02d43b48113116e1f444008229045a002432a809d0dd625a627b8ff68227044ca1f8a9303461c9438c822706c205240628199016e02d43b4944b28e251fc4b486e718e23c8436592e926e608b2a3fc199016e02d43b4878928b5512e3fb87e1022650fc54981a30e4a1c641138361033202dc05a876b0ed23124a3987892896516e3738f20822750fc54981a30e4a1c64113836103320694054876b0eda51fc7888fd100c21ed43dc87bb11ae232445b87db0fea51c408681131892034c2e9945aa8e71dac3b68c4907aa2feaa38c7f70fc202a43b5876d021a044c06985cf28b7059c0b581b4a8b33c2c7028f04a89702a43b5876d021a06cc069944aa87f50fca2853b5813a4ed40dc53aba7561f2aa28ca931da150fe19f943ea89705ac0b3543f83463f2aa17c4f30139507e7cb833f1d8d4f7e3b682c928f54f6e06c807307320cfc0a88c4f27fe1fa29e1c7ab18f54dde008809d27861e929b7c7690eda3cb47b8807b27890d2e1a58984a6c74d8c7804e0583d238129b1c3991f1d4d4e03b87690eda0a9c145530385961b9a970c78d15a13d1ea17809c9dff035c06a8ee715263b02766c76b0eda50fc086807901a6059a74acf7107323e5a749c76d27b5384603d8b649c0b1da43b6807b054a0a3267ad43d036533be3c68e08996b318c1ec8e1499671c8438c866898d70e640a84c598f461f12627c0d9021930d629c85cf0b392fbe3b681a305920fca5edc07304f52ea63b9876f0ed21db416182c117330b141474b658ed21db45b2483b91b620ea5c6c1b3021a2dde9ff87f496d701dc06082af283d2d960f782cd051d1eb644787ac96ab04b42b84b4d813a4dbc0314b238ee604940908418930b) (ReplayFast.packedGroup 6 0x5122a2cc7710ede1da43b684e9012251c43b4945881134f542ec87190ed21daca1387210cda01f44b480710eda3fdc3c48f7d05160a3c01784ad011251c60a68cb9997e32e43658cc2a8db00d4043408989620a4404e87cb11ae1f0438c87210cda1da40448e83012251665818aff0d962be2a2bc24f0cc550c63b4876d197e1c8438c8cc3049e1b2c3318cb8a7cb17f46584fd9a8620fda423c0650f4620222eccfef27ca0b5c7e593e505a20b5416580b91fb201c47be8f5d1f3a07843b4876d0dc21954115943b0ffe17644648cc31012211c13d82dd07b9512e0f08b0d961a50eaa1cc29526dd4f969f294278b2e3f9a7eccfd91fdd4e9627586e69fb33f64a1393a509fa518aa14c02301754e967ec93a5284f0b5c7e553a5a74a4f962809462a74b3f642cb93a500e200243b68c6b1f9a3fe416b83f709de0ccca0453a5a74a3fba9c5d00500e213b49f2938b1f0d4f9680284ed00e21da43b6807b05164d6c1788fa6a74b3f647e5946d1fb23f2c16b859700e21da49d294271ff213bc9f253a59fb2165c9d28f7d09de3edc7fc54278a021b9a9f2c0090eda3f3416b83f706660d4c9c58f5ea7af0b5c37353a580b600243b8876b0ede1da49d2807d0a0212ac7db84af1eee109c16b945709d202ec06093e4a74b01c400487690eda3dfc7e6807b059e2d9414583f3051e3d7c14881db27ae0bc47cf4fd98b2e0e647be8fe71f6f1db403d876905a20a3c017876b0a0212ba751c6eb16471954a1d47e989fa1f563b483e185a21b9a1cdc60d0a5906b67c38e711f06165c9c28f7e8013002477b80090736384458a83e1035a066c0ce819f284e02743e688d90fce3b447be8fcb01b20e640ab41ad835a1fa4a4880b7274a1b3e7fb8f1726e213c40b79416835b52441cd86cf284e0f840048e11162a02743e688d90fce06b40d393a502a6036476841ad8fa222dc44687cd11b2201c3f38b15035a1f540aa8f7d07323f2a3eac7d51f960e647ec47d58ed63ddc78593bb1f0e3e3c3c485df03622c8c67243e18d9e00241cd8e11162a1f540cd819d033e3f2ca13809d0fa222dc424949107c1003e1cc87690eda003a635ced90b2e3b4a1f0ce111efa0e647fb8fef1da21e241f0833704963eda3eacea30faa1fa60d481ab00120e6c7088b151e2e3b4463580d90fd131ae7688f7d1f96036463547d5a8525244a1c87d51e4150e605b816f1fee13c427a94171fcd50a60a686cf00120e6c7088b15013a1f3446c880728523f660b58f1702da05bc7558e8316d64d947ec8f3aa8530e6c9eace111ef94e960b586cf00120e6c7088b151e2e05bc7418b6b27d63cea751c0090736384458a876d284e3a8c0d6809d0f961f3c46b88c90fe21f7ca1493a51db24f5478e53a5a8523a8ca1380090736384458a8f17274a3b42a14cfef00120e6c7088b15284e3a8c04e87cf11921f7c2cb814b029a02dc3b8876d1e2e3b447f3810f02de505c2e785d70a0a183c6584ea38736509c7088f7d00122c540d38fcb0732027475187cd11b21f9c403949102a2002c13d82911fde00241cd8e11162a02743e888b710921b3c05180b51fee1e241ee83f905ed509e05b80b528c625a47f74ea3873638447be81a700122c5404e87d1116e2124a488fef1f960e647fb878907ba3c5c0b683fd0266049c751540f8d9a32829eac1b327aa313a9ddcf0b02da3a7a974c03900c53f660ef94a499ff03149ae8f0099c31dac3c4859715c11b3e3678f9c801f1a843c28cbe801b0e64006800f02ae122413f46cf816e02d43b486e70736124c7e58cff0736384424986cf00121dcc3b68ff70faa3f647718f0b08360e646708c809fb3067c0cd86cf0736384467f8ff700122c5404e87cb0fa2235c45b881510924ba43c4949b1f0e3b641cc83db066e3f041228fd91e854ba6004839b1c222c5404e87d1116e21240cd8cff07ba4ba476183991d6d4ba6004839b1c222c5404e87d1116e212467f83df07ba1f2c46b87b5066e4ba49ee944aa5d300241cd8e11162a0e64062827926e93f6614982de99ff0e6c24984031f9533863c48fef033e3c5a3eacf1709ee067c7f746d38f26375a367c39b016e02d43b486e7092633843678401080e1f547ec46cf873602dc3b480b50dce124c3b981af083633849748ff700120e6c7088b1526ea1da436786d319fd4ba605b8769016a1b9c1cd8e1125d23f647bb86f105263f541248f34a5d30b7405b8769016a1b9c1cd8e1100121db49748c7b13064d8c11d940ea5d30b7414880b70ed202d4373839b1c220024051876b0eda4ba463b8c810d9a3c047c7936705260a547a58e8f0492091480b8fc70df6402c9dd9385090e400a974c0b70ed202d437380090736384458a936304f24ba437887cb1f16092446b8f290f6a4f72670c773035e0e6c05b8769016a1b9c249841b1c2200243b5876d284e50a46818ce118fa33ec13c8f8f1dd63ddc3c4814f029a0f647c381a9171a3b0aa14ce110802101c7bb94811f61509e1cd8e11016e1da405a86e709261dcc0d7841b00121dc43b794290802509c778807f02de064c15f8a9ca8532c543b4876d26d6340c63e8cfb0db24d8c7ec5427816e10047ec942709e213d4a4a542780120e6c7088b1528354dc6a138ff6a6df10041cc8b2a9cf30274a0d87cb11ae2054a388f7705263cd21cdc0b7016a)) (q (ReplayFast.packedGroup 6 0x517a002c0051f95003646c8858800b001427584f126063fda002c00d000a236a7dbc07b058a02ea46dc76b001217dc2b0949b1eb9123e03e84aa800b00347ae8071013a1f3446c8859100e1f2c46b87c109fe02e405680650ed21db47db8fe711b6123c24586a1000a3f72006c00d1f9552de2778fee801b0034a09c0652606504a9ddd3bb1bad00367e58065001a529e03294138ed61c8438c87691fde3fdc33687891bae37449ddc6cb1bb5003627580b9015a01c43b4876d0a023f9c7ae809d0f961f3446b88d90f821f9c403885911b6122c002800d1fbb3df41ee828b1d060a4404348db814e02b403884b1096612d47ee8e8307ba01447be94a7012d052e28287710c1e01943b5876d20263c84a0985fd11b5022605987250e32022408f813306b1022605c80ad00e21da43b6802b01a6036c147815702a60e649dd406580ca1dac0448009029652d62f986031fd55296004876b28e101960a594a5290252d42498064a96b052c044876b001217dca5294811fee13c42b080710eda0b1c03283f706660d4ca26d44d1da1529604480090296529403282e129671dac2fb87250e321db416483f307ee103c2b7835ca94b052c03294958ed24f5a032c0651f95511e1a983f6a8631dac3b4942b80fa12baa00c7690eda32fc3688abc8297019404485031f960b8400480b90eda01947e583f7066613ac038814b26e70d4c65bd4011da1052e04480651f961db405c800907ee0ccc27f84eb00e23d740a58b0d813a4dcca234481957a120465f4abd8eda50ac65b48698d42300240bc4fb1fd51ee602e82c701751b3e3b58f0d25fe3e8a032c08900121dcc3b5876f0eda205c13b8399161a13fc2f994a500ca52bc7ce8519282e5204a4a807f052a3fdc36c82bf166114663b484f128623fda032c07d0ed61da404484ff095e109c7ee80090be617e425584b104ee05243b987710ede1db436793031f3a0194a0b8feb00fe0a5497f82bf1e2e064c0b78a9080cb00ec23080650f72232443486fd0a311b3e3b584ff02921dcc3b887210e321db47fb866d09e2505c7f5807f25fe1b3c0c98abb15e62af2a52c76b0112002458684ff0be617e403e8769095e109c25584b1102e01c404e87cb11ae1f044338fdd007652947ae94af1f3a52cca0b8295010d52ce2308510a95f01f43b58769095e109c01184ab0ede0b1ca1480bb01824c3aa52cb0d0ed6022427f80090bee1584a4dc5990ade3b42586cfe70112205c586839909da121c275949526064dc2a4ac3d10ee61dac3b4876d1fd63e7497f8f170836523e2008c7a961b205c586800f1fcd2c360448fb71fee2c34a40c7692861509e1639462961b02247db881700e21da47ae81e1161a3fda2ccc0710b313ede2818ff69e77140ca184817811201c43b587690eda509c03e84ff095612bc258802f084e3cec7be8fb7051e0a3416282911fee3e747ee84f10076505c40b948e9e771dac27f807d0ed212bc017876d1efa3edc14782c5013a3cec7fb54278112509c9b894811efa052c0448071013a3cee03d87cb11ae20543da87690eda3e74a478291051a07a49ee8f3aa91f1dac16f82e308021bdc78b92ff1fd55216115800300c1052e03d8071013a1da43b682c51c0a0f74145828f0522076c7f387cd11b21e943e588d70f8201c479d8e830072052aa40c089284e3fdaa38c6030be5504e3e588d70f6a4f74a0954278ed2140ca13943185aa1b9aa13d4270fd33f9c7be84ed0fd23faaa13c503282b01c43b4809d0f9e23243ff8f7d27ca0b44a4753e58ed21db47ae8f7d00f60b44a0a53538a064c0e3b493028b33036419f8598811302247f74cb9989e3b622ecc6d5197512063688cba87bb0b149a9414ba8da020c240814b0021022604485d9284e32e41ee93e509263f2a9f2c5d912d201c4044942719720f7404e87cf11921f7c3e588d70fe200243b682c7285250c49f28fcf07ee0ccc1a98c4f1dad4f9600494290ee21db4a4093e4a8630024163942900e202743e588d70fe21db40a694311f9e0fcca42945987f206caa18c2c728e202721eec071073209dc4b487730ede1db404e87d1116e2124a188ff70f120f74a2c9495270a0afc6618b3105ba3e72a4ac76d1f46330c1fd900904a63ef2a2cc76d19861bdc7ce54319fee1e24a184cb98bb20224a2c8cb91f960b24a4a4cb987321c64390866d0ed21db465c5485a8524f0478d54598bb25164a42949585c23f2aa42c5d912d201c4a2c809d0f96235c3f8942700121dc43b694291fd65204a4293e59f964f0478b860f27c95216038809d029a51c2a40c0090eda17447e583f327820fe40dc8f16a8e31f2c46b87f100123f2ca3893c10bfa3c5aa14c07d0ed61da4a1454718eda3f2c1f993c107f206dc78b54598bb21c643b487210cda02243b6839919733fdc3c48cb8a893109c06084e8a85313e40679429095d02269ea80891efa51241678fcaa8933df42ec8ff7284e1dac3b4807d0eda0a3c01784ad096212bc27c828b05221c64390866d12d201c404e87cb11ae1f04433946d1d06133404894590ba22bcc28a8fea95e71da436686d1285605345794089a7aa509c03e876b0ed2022405c84af005e1db47be828d0bb21c643b4876b284e1c84336807d095e109c25589690eda3fdc3c494590a0a32e4038809d0f96235c3e0807d029a) (q (ReplayFast.packedGroup 6 0x1c9438c836100ca001406287730ed613b424384ab26c64bfc20d41139eba2c349b98a9328c60b44a07941702263abaa0bc7690dc1044e0f080730caa2c8ca0684f310063b64447833f02255056a548ed0a81f52a4761535d9ebe3abea548ed29d574f4474f4b0d80121dac3b680ad09d64dcc0b480dd1fce3aac03a85df806e4fa2255d3d11d5d01967e5806500121dc43b5876f0ed22c342ef8e11058e236c9ae93e10a0a01f425584af28921ee22efcb0d000a00243b587690eda177c03e84af1dee00b40b445df80ca2c3400280c500121dac3b6937300f22a4c0b488db01a60b149c185df28123dfa9c1cee11f1e3db419f93832749502e400937ca8131dac3b68079001205a40698a93000a031403a84f50d423d349dd8ec2a7cb17dc2bc85f291b71dcc3b8876b0eda236a9f0c00519fd4f567618b8d1e154d7600280c500123bec780942926b94e8614793a0961b02e405980ad00ca00243b587210e321db49ea9373152605a40158b0ca7ab13ac05c80ad00121dac3b4876d26e62a4c0b4802b01a60a3c7be8f5d1da201cc9ddc33f27d94e862758005018a4e84039809d0f9e23243ef93a50d423d7c64f8ed2a74b3b8464f8f6ca74313ac05c80ad0a323d347618075067e02749fb9442a6e7001477b4b0da8ae2c32652c6a11d85327e19f810c961b1c9438c824104960d6a46dc079276205a400f80dd102f205c05d40658ed20b2c37384eb015a0194039809d0f96235c3da800500121dac3b68ef702d203749e88eaa902f030406581968cb713f49814065a6060b2c056800500121dac3b4876d1dee01947be4519800a00243b587690eda3be47bf8065a7c205a2002c00500ca0b84032881709d65252032c817000a01943b9876b0ed21db446d865b12d23e7458685190732327c65286d920264bfc20d8f211fbb100463b4519902e196c4b485191fba3f4232dc8170cb60b543b493a48cb73f2c03280050ee6196ca3c93628cb71c9438c865aa6c751cca4948db902e146446d93629b9f1004a494c8380121daca389012961b205c4b485191fba40123eac4eb0fa9205e0028817161a0b8240bd3e50a3201940388dcf1c2202743e688d90fce201c9b993a11f96205c038876b0ed21db41cc8c9f12f2055c0aa93bb0016035c0b5827b05220a5414994170bbe3ad47478f4b00a6320a9ddc76d0ed632943b48c9f281e402a9d0d3d51b9f01c404e87cb0f9a235c46c87b50fce373c7e5807100ca0e649d081569b9f3f2c7ae80711b9e02743e588d7102a4f94032876b0ed23df465b8ff727761dac3b4876d0daa1b44a048c9e996f01ec04e87cb11ae20543b4876d284250ec19981db28e60a3414882de9907030c04948db8a32236c3ea8f7c8a3332dc27584f11fee1464a4a8c8299430e6419f8bfa990713c47fb876909d61b9c1688f7d0dc201943b587210e321db47e58669073232842838691190532de0028b0d05c232daa04c3d505cd32de9f28cb71f96384458680650ed61db47fb8f7d0dee0e646504cb780ca2c3465b93e4a8071dac37b87891bb532de39087191fee19b465b53e5800a3e72586c07100121db49b982d707ee0ccc586835328123b42586c0051f3a00243b682d707ee0ccc0388f5d26b62c329b9c0650ed61db46e78e11297252026e7cdcf00e21da49b98f570faa512c7bb48a18cba22fc450537380e202743e688d90fce373c03287690dc24dcc1cc815700162c8c7ae5373a82a373e0388769017202743e788c90ffe517c7ae940d27c932de37b814b8ed61da46ed8dd30daa373a002c009000a0b1c0a584eb196e518c9b1c9691fba3fba65bc4eb0ed613b4a5b85f3295e3f9a0a5c005058e00243b6814b07ee0ccc1a98071196d052e0a58005058e384402e80650012205ca31940b26c64dcca01540b9f9e3fdc0679429281602ea9b9c76b0eda4dcaa01c76b1f1e3ddc7c18789019e28cc05d4817902e3df4a018fcb1fde504e3b5876d07321e24652540391b63fda9b9c399194a25e43c480bb019e402a65cc79b1bb5052e9b98005058e01c4004876b0eda052c1fb833306a6504c65c85f70ac2513265cc071280632e2a09c14b000a0024163876d07ee0d4c19983f307f24f04a09414ba6e600140a5948126c63f2aa05d40b1f994d8e708806500121dac3b4876d1fde17cc7fb94af1efa0e6464f85df8d423f9a0a5c071013a509c7e59373000a0b1c708805d00ca0524004876b0eda052c06580bb12f228cc3c4936282971f4445b888d0b9a001470880650ed61db40a58789194a177c1cc85fd1e15509e9b9942700094dce00282c700e200243b694bd07ee0ccc9b9541380e202743e587cf11ae23243f887df189e504a5bbcb770371504ea098eb8992b1dac3b68ca5193a174c64a54bd9f96001470894bd00ca1dac3b4876d1fee3df41cc8c9f281e3292a5ec0051c2201943b5876d2973140c7e58f7d29363fba002c009000a52e427594b3260652ee1648feb28524dc2a59c4eb296652daa5cc00500e23d7400482c90eda0fdc199809d296b1f2c3e788d711921ed43ff8061000608a2a09c5fd0371502e3b5876900f6502c5144005800a3f2a7eec76b09d60024a5a40059fba001440b80090ed652d27eecfdd2825529e22e852c99c305bc6704fdd9fba529aa4dc3990f0e32927eec00511b713f47f548598ed2) (ReplayFast.packedGroup 6 0x64c2ee8f5d10d202241338ff290d31dac3b68bff1886053455747e390d217766418f5c8a331c9438c819b06c2002405b9303016a02a43b4876d0bba02247be82670a320a2a0cdc719001202dc98187210cda1dcc392819b03520224133826306b210649b185971ece3f0419a87e290d31da43b68f7d0fd30e6443440099dee3f2c3f4876d00121da403d82c5051e00843928719194a0d845538e491fce1dbc3b883dd09ca022438c87210cda3fdc6148c831d820cdc1318f5298530f74615876b0ed230a46214c2b8ed23fac74184b518561b546184c2998c2120c6144aa79fce1db4004876900f60b1414587e901121c641338ca50e4a0d8428ccaa70a3232ca755c7951bb52a9e38c87210cda3d743b587e318863fcc7fb47e38b2e404c7f987e2954b1db45598aa507aa2a9a724c0cf09f602ea652c13101111fa677b8fcb00e2196c3b4800900f60b143b6828b05220f7470282770fd232940988fe726a61c6439283610eda1da403d82c505163fbc2cb8cb385e24d8a652c0051c9a00147288e311c4200fc25a8bef9e8e021a28cc59718d60cfc7b340099f963f9c7be851919fe1c9438c800906c22fba650c5790bed2fbe1cc8bef190632560078f6c99070cfc7684bef8ed21db460086a11fed2c360ee822891b71e2462447e38f0a319a28ccef700123df4392871906c22c549a985191f964d4c981865b073205043f1488d9d820cd476447e38e461c642b887710c1e22343f18fe6911b1dac3b68bfb192a3d9c19f8ed88fc713ac2cb8c6b1ece03649dd45198e4a1c641b080050ed61db47198e291c8617c465040099efa002467f85190fc510568098771082920e617780ba8fc73f2c7f3876b26f617761cc87690eda3fdc3508cbf0f123fba20ac60f082a402a28cc08902523f9c0048b151efa02247e58399001e13ac0538f6d1e42078404e87cd11b21f9c403827b05224d9c0a880d702463ad220ac76b0eda0e64a098c9d0bfa3c82044c0051c91002698182cb000a1c8438c87690012022471540098a0600240028519082a04a47294519800a4fc220ac0091efa0504208c597000a1dac3b6949b1c850026004930282af1c8438c87690113099c032c6690dc5002628184eb0cb62c54002809d0012022403281571de238ac773833504c63bba0abc5031f960ccc00293630be2098c08a85971ece0cd47e041159ebe0cd47dc406589d602743e788c90ffe02b41658065082a3b9a032c4eb013a1f3c46487ff0a061c9438c806506b24df47ab8f5f1ece165c9b1400b801609ea032c4eb013a1f3c46487ff0f9a23643f38503000a01941cc800b04c608a4719400b801607840ab8f5f0b2e3d9a044c77308320b2c3b4826519661b8a032c00504c6390a004c7d1116e22343e688d90fce13ac7bb8f7f1dd63e0c7c38f0b0b2e17f42ee8561011100160328411000a00245868492801300143f19372800b10440028065022a0b82002c065000a002439287190eda0b241f983f7081e0d745498ef68823019420880090eda0b4c1fb834907e601743b9876b26e601e49d8816901a61f8c20f81cd017613ac41c809d00e601d428c483980ca00243b682d307ee0ccc3e587cf11ae23243da87df021a0194004876d05a60fdc1a9800527a220e23f1c76b0eda01e4004816901a64ec40b5806528a60b4c1fb835306660fcc1fc8e1100ba4f0446d93d5014e13ac03993b9013a3a5c01b93aa895f2fbc9ef840f06b91046257806505c21044275949500c9104603287e328ea1dac3b68079001205a4069802b276205ac54980650ed20fcc1fb8411051e0fe419993d500e602743e587cf11ae23243f887df0366043475c47e3895e00147768ef91dce1f8c27584f309da3bf4a528efa8fc7001477c807500ca00243b6809d26b61f3c9f08eeb11920b5c3ff8fd8895f019400280090e4a1c643b682c907e60fdc207833306ba2a4c77c8ee700ea52d404e84eb2966518ca5d406580ca3f2a089c5032901019603281130fc6384458687690ed601f400280090e321db43918ff71f3a3bdc7be8a9302d201cc01684af095a13ac27c84ff096202747f58fef0ae21f2c37b94030f12235c6e188670b9e1452591c6f70a252c3628094808fc7001477b8f5d1526505208ac00500121404a18802d26ae3bda089cfe70226045470893e10ed61db403c800902d2037403a87e326e202723f1c005018a38443e588d70f6a1f8c3508eaa8fc71f2c46b87b5279d04569b98a9326ba044c032937300f22a4c3b5876d001205a401580d3022a1c9438c83610fc62c3427984f509da320c8054b0d954601d43b5876d00f200240b480d3152602743e587cf11ae23243da87df274a2c34591948700c12c8e03a809d0f9e23243ff87cb11ae20543e08291000a031417193750d9651cca1d822d0906000c0ee833f010e3af41558e5e961b3b1c64f8f508fc71dac3b68079001205a40698a9328124e0a3edcca51dc112ae7cf8f710d423eba08ac7690eda02e49d04113961a5204586937300f22a4c004876b0eda05a406e946305a2034c08985f70ac204547a68ec11ebe01cc08787db0fc2235c45b87b50fa212ac04e4115961a1da43708b0d0ed6002408985f70ac24dcc03c8a930eda05a406e946305a2034c32a940f281a01cc0f088031646223c3de87e309563b4c19f81148957))))) (q (q (q (ReplayFast.packedGroup 6 0x6ca20acf9f1e321004801877308361da43b68f7f073231ec640827b8d9a31f2005c0090336002c7ce815504f63c5a208c33f05b31e1460e427b880201c43b58ff709ea4f940dbc07b0ed21db405c828b05224dd20aac7730012106c0cd81b70ee6106c0aa8fee836f00143b58e5b1c5a17c472984010f1233920d6c07b0ee61dbc3b4876d278e0a2a0aac7250e323182005c7730012106c0cd80710e421c6416c8473001604bc02c815500ee02f405d84fb0cda06b41cc8feb29621f3446c8807036e078464a41b78eda09ec13f82930d423d2c790840104c231f437d9016835b3e3c7858f8308021bdc67b41558012066c3b9841b08e61dc43b7876d057e064c0aa8a9100161dcc004841b0ed606b427d85f30bee17e40db41ad8012066c3b9841b08e61dc40c9815503c201c40d688d90f9a52c47f541ad873201c4403800f04f60a5474741559e1639c4200816f035a1e44563412f800a1da43b68e5b1c6e38b43508399291d002e004819b0ee6106c20881b102aa002c0974155957206c40aa84151ecd11ce7b8800f1f5d066e0048071000a1da43b6819b00f60b441458291165e1f5423980651c9a3e7c1348c011f712cbe3b4819b05a2513a239c76f0ee600243b4819b00f60b443b6828b051e07a41618473017e008414880710faa02ec2818065165e2ffc1348c290b2e3f04600c3fb26e92ffe1688769000a38cc2f8945f196d2cbe0028e3b18023e9a032c7210e321da4032447383361db4168876900f60a2c148800900e211cc7cf8f1908021f549ba447380121da40cd82d1289e1dbc3b9876900f60b443b6828b051e07a416181db00420a4403880050faa11cc28180bb017a2cbc71d44738ee6106c03887710ed62b0459780bd017613f43078bff1ec63c242398f6697ff01c45ff87cf11921ffc3b4945f045530062cb826918512cbe002948d1c592b0600287710ed61db471d8f0d1f4e02f42cb80bb09fa183c7d185fd19ba32741ea8dca83371da40cd8ab5816e516a548cf09287239b2097cf670b2e04ba208c7730012106c7a6800b10d1066e004819b082200140a08e4c8b3313bc04e44119efe0e647cf87730ed6106c78c840118020d0e3b5876d18ee32047fe85d70ba231d42bc8c78833700240cd83430b3205043b592ff000a104472947e7800a3b722ccc76b25fe00146218e368687066c27e800900e21dcc3b587690eda106c1a18f4d1ea23c241cc840118f631dc2438597013a3d9c3e585f311ae17e43f881b88687066c27e876b28e2002a0dbc56100e21dcc3b8876f0ed21db415f8193035a0e640f081b719060d0c7328295165e09ec243936886870d0c1cc8c830ee61dc40c987690eda10049b78c7b156a0a542438e5d0b32048c72f4343800a1db471694391c4106de1cc80050eda38ec7868e7502de2a4455a829707fa3cb412e8f92835b01c43b587691ee239c4785816f080206dc5608abf0fee121c1a1400b8ee6002420d80710ed21db40d88ab9035a0e64652812f0b2e3c742008c7b090e02743e687d111b222dc3f388071092002ca518293066a3d0c12e8fc0825f1dcc20d87250e3204ba652c7250e323e9c630c597025f30a40979362835b01fc3b9841b0a0a1c9438c8f711e1606b46e78c29025f04bc1b04ab98ee61dc43b7876d057e064c63083991572320c2cb8f1d28723a22641c76b0eda31dc5968401052a399255cc76b0eda3c3473a8fa702de165c55c4c618ed63dc47388f0b1f0e05bc2008597157d06c6002876b0eda38dc71d8e2d0be20e647ee419b8012066c0a081b11e9a0e640048f510ee61dac3b6841b1e12100463b859718023d9a0d8c009033605040d84c439f0e30ae2cb813f18531dcc392871906b2105c9b141b18012066c3b9876b083606c40aa8c018a064f920aac0bd00e221a41cc81e117fe1f3446c87e7100e09ec1488aa1154e05ac0aa815101b231aa5ffd4b1285e4012553c0bd276521a63b8860f0ed63dc47858f871f0611ce20085970bfa33720d8c7730012106c3b8876b0e4a1c643b784e5032606c428185f70ade0d8443441b18ee61dbc15f87710ed61db4307847307322a9c2cb8ab91912327463b8b2d010206c473244738ee2183c7b88e711e163e1c7c184b5080217f4665419b80e200147198e511c6e38ec276839903c202743e687d111b222dc3f38807109209ec1488295052638847188077009e066c0c380bf1c4a024c06b816b02a1066e1cc80050ed638b43f184010a0617dca51833f0ade38a2004c7690eda002405480b5014602dc0cd8ef900ea2ffc67f8f011c0a0f7414584f51dca3984148803f17de001471584b1096e12d47798efb08e614a25ffc0b726052fee32b943a97f31b346014ab7a0163a3c80b84b51ab52abe35093c291b700143b58e331c52396c2f88e53067e236a555c0050ee61dc472d85f11ca638b4a098e3707ba064c6708e20882b165ca09841490d31dcc3b8876f0eda13940c98aab07321464557833f1ec63c244348e6c955f1db475c8ed710d2397a555cf831e163d347388ec3096a05bc19f8aaa954f1db47448f1d200a21a60b784b5156d1f8e3b8860f000a1dac3b685f11ca6394471685dd8bfa327228cc76b0ed21db46008bfb09062fe20cdcfcb1fce002405b93030e321c8433687730ee21c940cd83610a32067c7fb87e307ba) (ReplayFast.packedGroup 6 0x1db47cf8fb904f63cf20cdc7250ee61c4419583990ed61db40cd83430b2e2cb4201840585263cc21a1c76d1f823d0c13dc3fb05262caa0cdcfa71f26165c2014155822a0e64007800b0012384400287730ed61db471d819b04f6055412284171c7e0fec63b4155800a38ec3b9876b0ede1db471882bb02a90b663b68fc71dc20fec19b8bf684f7001408985f08337001471d8e4d0ed6396c3f492ff082904560048e11080a002a007c0090336045412680051c9a003c72d419b8012001416c800900160454126819a833f00bc22c419b873209ec06580050ee61c443928719033e01dc121824b1c7e1d9c19583430336100e3b5876d18ee328c1b58b9486871c943b987110486092c19580051c7e38c403b80cb0ed61db4a4882f10f72061c2818e250be20c745ca427b858e1da433086e2833f001432d8e5101961dc43b5876f0eda388427284b512e632240cdc5f1033e140c3dc411580123844002824d1c6d002e0048e11001604547e68f77033606c67fb86a11fee38447bb8f97000a390c3b9876f0ed209541238fd51e6a0aec378829316e5066e3b482d528d63c443b9841b0ee21dac7e794810a06183c7e885970bfa372c3c98cdc822b1dcc005841b001238443b4876d022a3e7c78c8f7f08020e646408c7b0686044c13d9002825f091c15d41158ee61dc4004800b1c22106c09781150362100c9b8819b01921dbc12382bb08222a82075c11701d5066e1cc8e11162a1c8438c8255048e198c0cd87730ede0afc3b68faf1e4250dc9b744039c222c547b88f8f1e1613d412a82471f161bc473c41b1822a00240058773083604bc70881b10732095412882470ee61c443b782bb0e321d9c58a872126e2198c20180bd15421dcc3b8841182760642201c7210e221dbc326877109ca2adc0cdc19b0d4250020d8cf711f1e3c2c7c184010dee1e14681411580121da416a946b0229066e04e87cb11ae1f040cd8f0d1e5a39d40b7803f052e020a0cdd4372835045600482d500161dcc20d812f1c222c5402e8769290202b405b8503157221a456086e30ee2183c7088403047609441239363033604542cb829327f24dd2097ce11000a38ec0d88113025d002e004800507fe002400282d9001600241268e11000a396c0078e3680170024163876928ca002a201c4ed1fd5002e004800500160ffe1268e4280170024002800b05b30934726400b8012002c1268aaa80170024708865b049a002a0cdc76b0eda3c6c8028f831f7a165c1cc83fd18ed04563b5876d1e523d0c78283990b2e1772005c0051c6e0e643f140099dee3f2c03880050ed6066c005841125fe002472690031ff213c404e87cf11921f7c094813f1da604546274009833600243b5800b08224bfc3928719100e3fdc16c83ff06b2100c3f386f70f563d8a3f3c76d18fa340c1ec8c188f57260c37b86cd1f7a0cd460e43ff801600141ff813f1c650ffe03880090336002c3b5841125fe201c7fb84f505b20ffc09f876b25fe001439287190eda394437b812b06c238a419f8c0307aa31c21ffc7210e321f9c1348665201233da16cc8070e4a1c647a887ab06b23e4c19a83ff05b1146628c83d51861206e3b4876d07322aba403c76b25fe01c43b987210e320fe420b8ff709ea1eac3f382690cca40244038f6305ce206c44787d32961201e13483790bb23fcc70a45d98ed21db440383d90bb22af2403cc630daa2c3a3f3c0051ca2027437b8e688f5706bc00287210e3238ec7a886cf04d219947d586570dde1e1470a4415800a1da43b68e371ca20e643508b348823066c00480050e4a1c6420887ab1c9a3e7c8018ffd0f12105413483591f7204541fd8c1c882b400c7cf8f5f0e421c6420a47ab8822002c0cd8009000a1c9438c87ab0fce201c7298f67109209a41ac8fc107f60cd416c48499ece1c8438c8665201e1bc432b8cf7157a0f5470a48078e4a1c642cb8c2926c604ac1b047e9800a38dc2f894131ca51eae0028e5b1856404a208c19b001200143b987210e32105c2088e4d1ebe3e7c8018ffd0f1209a420ac6651ffe1bc432b8e14882300243b984170016066c00287210e3210542088e331ece09a433287aa8823105420887210e321fa413483790cca1eac80786f10cae32d455e47e986f204ac46d47ab8ed61da42cb87890296375c239c6cb1ba11056002813f1cb51046002813f1c75101600281411c6d05561498b2c8017066c00480710ee61c9438c87690eda106c00580a9016a05547af8f9f20063c6420084731ffa06a41b08ed313060cfc5fb8c1d07321b643668f7f29564daa0aac00b016a02a43b980090836066c39287190ed21db40aa81a906c24d8c208828b035a10147848f211d720cfc16c87ab090610545fc8c06880b0a44392871906c24d8c03884050802260c2439374880b1c9438c83611ea23ebca0f840505b110569b1814d07aa2a940488c3088231c9438c83610ee6106c3b4876d082a10447848f0b1e423ae419f87e888234d8c03884011306121c3ed809d0fa222dc42488070d4210447a648079eda3e3c19f94a2882b1da43b684ab1d2a4f0a0aac7730012106c0028155194a38ea0dbc6a12025002e3b980090836066c038876b00163e7c78c8401082a11cc7fe93e509d606da239cf19200601c43b5876d12d21e2404e8ce519021f2c0a688d70fe2)) (q (ReplayFast.packedGroup 6 0x272094c7250e320024549813f06b6003c3b984170eda010c769943f1f3e3f347dc83fb17ee00147268149018a01e43b58f5f02523c640cc93d3276205a40bc80d31d5a044c9f78f7f1e7a06b413082d11ed2400a094c043001e3e7c09f8f5f0ee6105c392871900122a4c1ad8ed3287e3f347dc83fb183a1db45fb8951029203140898f7f15460a449fd86d90faa400a089d37d04f24c7a04ec76d16322c5c1ea8b2880870024007804302820b62021cfcb0012003c09f827b00ea0524392871915260d6c0628773082e1dbc9b184870906010c70882470576044c0949357016a055404e8f0f1e0a3c2c1fd833705262c6204ec1490e4a1c64549835b018a1dcc20b841128fa02720aac76d1e1a3e4c7b8833702a904a60a487250e322a4c1ad80c50ee6105c06980dd025202747878f051d2e0fec19b93ee813b100404e9375066e1014a3f41299e1a3e4c7968ea1066e06c2089c0750685010e00481490e4a1c64549813f06b603140078773082e4d8c243827b00ea01e43b4876d0252010c08980b5034a51440cd813b036e4f1404e41b79e123a5ca0380d51d3102763b6840126ea02745fb87cf04f2232474f87df02ad066e7868f931f4e0ff43c38c1c82272a4c0a480c5022604a49b1848700f21dcc3b8876b0eda4ec40b480d301ba065c0488aa3033604349fb81b68337066c761413f801e00245498005027e39347e68f9f1da6094412e8f5f1e7a0cfc0ee82291006223c3e4840303324f4c9d88e8502d610560378299007e020a201c009001e04fc0028e4d04a23d7c12e8f3d03ba3f345498ed3067e08a43fd88d7102a1c9438c83611f3e052406287730eda106c78c840117ee0b7c13c829115463dfa09fc27b04a2097409f8fcb00871dcc20d8a930e4a1c641b0827b00ea05240629363090e12242418343008602d405184031e120cfca50440395261044a3e8403080202749ba87cb0522235c55087f102d606ca208c1ad08221004a1b9374882339d47968f71052e00fc5f74043868601e43b5876d02d2034c06e84111e123c1474b833f03ba010c11480110f5a200a208c76b0eda01e40b480dd276205ac549840308024eda201cf511d423cb4a0f81dd273a055a1a1ca931d723b1c75e840126ea0a441498aa31d8509ee03a8149018a2a4c03c80050ee61c9438c8e431c760b6420d8e2d04f610045518b6505220d849ba84871b9d0b6603a8199276205e40b593d3000a1dac71d8e211c4a00f416c80830f8623643e694b1013a394427992ff1ca50b660028291052a2a8c71b427b80ea2a4c0028e3b1c5238b4200827b1c4a035416c81a51ca613cc04e87cb0f9e235c46487f10fbe06e4086810f0666173c9b142d9800a2a4c71480750ed64ec40b581b30fea1fdc46488b70fbe1f44087809d0ac213ac27985f71ca509ee0028e371c761dcc3b7947d01ba388415f9357052a069459d87871ca506de03a809c82af0354086400f801e09340444115836e3e1a007c0091526052403c80050ee61c443b587250e321db41b0800f03324f4c9d8816902f200ac0ab811510de390c7ab8e7d1d4e3ddc131825929063ec41968f3517520ce413d411580f21dac3b6819902d200ac0ab93b127a605240628a930282045213dc31d160d055e3b4876d173104a6094888c822b07249b180050ee21dbc7198e4d1c5238dc19f84830d42045472d865b09c9003e0048149018a0014007886f1c863f347ab807504c609641338fb11e6a3f5419c81dd02ae0b140328ff728d22fea0abc0751eae3ddc9be86a110063fdc447865b0fa652c47e7400f80122a4c392871906c201e43b987710ed61da43b6800f02ae0f74162828f0056059c09d81968227044c9b1415780122a4c392871906c2003c13181570ee610643908719001e099c33287250ee61c4412c82630656031c0a480c5080609ec7af90031f723cf47568fff06860c7432b8be884f7031c2018a930292031403c87730ee21dac3b687db05b204a413d8415032e024417b80b502d2034c208810c882b3b34208c7e1116e502c7be44038ee61dbca3e80dd05824d5c05a82f687ff03549f743438d9a176216cd3630fb6120c08a833f1e9a1a847b6415780122a4c392871906c2003c165815682ab0ff40aa427b82523c2474e8f531e4a3bfc0d8c3fd27dd066e3b68ec11d723b241fe833502ab2fdc13c8b188227120c089811502530cdc19f8f52822b146460541139d823ae476483fd066a302a007c149018a2a4c03c80050ed61da43b68e331c9a38a403a833f0016396c27a86a11c6e2a8c70283dd058a0a3c1488e311c4200ac01f8bef26ae120c0d28c490f12394a005c075000a1da43b682cb0cb63944276809d0f9e23243ff800b045e076c0f0828f1c6d002e1658858801300143b9876f001238440058ef11c563bac67f82d5001e3bb4128824728ce105c7778ee505763bf41fd82930f0e2cea007c00b001200141268e2a8017002470880050ee61c443b587250e321dbc0058e431f9a3ddc0078f9704aa09441238767082e3ec479a82bb06560a4c08a85971fa2044c0d8411596122d5c1b58b32801f00141ff400b801606bc0048e110ee61c4439287190ede003c08a839902aa095412882470ece105c15d827b0336044c1a1812906b6206c16c43438ed21db47d584ab1f5e1b3c3778cba84f7) (q (ReplayFast.packedGroup 6 0x5062462c79b1505230e02d81a70175230616582f6917b1af432548bb8c461772457c3f307ea0f0445748b781aa4e7a45ac2c901820abc17b48af861a4c72454c3e70175229e16481ab1c9122960d5887c91471ba4373889f8c52192a06dc0db023d06c60d3805b036122660da8085112f1b5c3f948918856115a447c03502de06b2446c339189d2226281885490ff0d541a8872c884b1094367487d85ae4c4a43ac6230c9503ce04180f30fb21f12437c6290cd121ae9cd822c90d350f40da42bd857a4df2433c2fd0739218e25c808490c30ccc1f648598e5e1e0242bd4192779215616b86e890a3180c296484f82d6041a15ec8010f0e0db215cc2bd0efa0ae2426c64908ad212e3e986d290934efc6274843810620d640387c48007000c403483382da00dc0d648318186135404b482785c61e7416f442b885610a4396481b80c24e54627481389ba1e02407c0390526077c13e88099012201e3d1806086bf00d40d6435786ae1c7c1af480380de2fba3ffc76d1ac51fee037946c8be300142f8415180e20542043c06f010d09f6039827c82a701c40a9408380de020a246c0750919122e03a848a810b01bc042427f80e609fa248c07509211fe646788c08fef233c45147ef919e21f23f6c8cf112d004646480108fd3232441847d991921f6235ac8d70d691f9e46b88b48fcb235c42b47e3909e210a3f0c84f104d1f7e42788128fb7213c3f747d5912222223e9c89110fd1f4644888748f9f224443147cd91221fb2212c8bb08491f2e45d88ae8f9322ec45247c3917621823e0c8bb10a91ee645d88988d73237c35c47ad91be22a23d5c8df113d1ea642688a68f4b213443547a1911e20d23c3c8b710651d9e45b87f68d6f236435b470d91b21fe2378c8c70e191b4e462870c8d9f230c38646b9917a1c32212c851084900463d480108d6f1e9400846b58f420042359d47512491ac61de93488cb701ec995452f80f614ba329c07b26490aa603d82a88c0f033430344a780fa129a04dc0770135025e03b80968c9b1cc4326432f8e6a0cba254c07d095112b603e84ac8ca31da4359424180ba0902147c07b051d0a1e03d8286851301ec144428b80f60a2a327c07b25e50a3603d828c87671db41d945b38ed616ca325c7690d6d16d63b585b48b6f1dac2db45b18ed616c208fc05b023d025603b8094812701dc049409980ee02622eec7310c95176639886528b731cc432745998e6219422afc7330abd14663b486b48a2b1da435c44af8ed21ac2196c73506590cc639a833086571cd419544ab8e5e1d9a1dcc76d07710ed63b683b487631db41d8448980f24bb20b1c07902c5058603c816082cf01e40b344878ed616e2005c47f0015120639a931688e701749724411800a394a202c0051ca1100e0028e4c87f7001471f43dd800a38ea1a5c0051c6d0d0e0028e3285b30014712427b800a3882128c0051c5508be0028e42836f001472b41b185ae51820d6ccf500c1066e03880d702da05420ccc62f0061063e35e8780831b208c0bcc8bb101d05a6360878082ab063c3bf818c82970f2436282ba827f0cfc62741158f3606e204ec59909de17f43e588d70fe2219c0dc82dd0a29010e2f985f50a8a16da007c88f1095002e00487250e32002c54984ae801700243b6800f07de010c00482c90eda003c1fb81a7016e26143b587210e321da4005809d188a375c08a82670dce374c33281791fed04560028e291c7e0ce4719409d8016031400482c90eda003c1fb81a70356261463585971ece3f047c3806586724e9a005c00905921db400783f7035602dc3b4800b013a1b9c67f400b8012003c4c282c90eda0fdc05481a7001602dc3b587210e321da4032409d816e01d43b484870b2e3d9c7c3811503c23a8a032c2670dce04fa005c0051c5238fc71983390015003e00482c90e4a1c643b6800f06ba069c1f980430112002438c800f27821dcc3b8872102aa064c04e80c500ca4d4c3368ff70ed61da40a581690ed2053457f8af315f505a63b4876d0901019606282c90ed61c8438c876904b2099c03286651fee05a42cb814b9bae052c0bcc6d11b9905a67b38f871d123d0c80782970cae50920aac7190e4a0d745538009034e4f6204ec09d26a63fdc3508f7c813b1dc400493c10eda0b2438c8725001e0d740d383f30ede02747718efd1dd633fc730865b09ca3bec30785fd096a322c13c82f116850276004808905921c64392800f06ba069c199876b0e4202741338065027f19947fb814b0d9a11ca04ec2c90eda0fcc2cb8f67022a196c9c5404385e24e32007c2630666003c004876d0592103c1f981ab000a1dac3b485f10139003e00780090eda0b2420783f303564f0403a80431c0a0f749c6829104c600147158e2d0be238c471080d9007e05bc0418153025f1f04094c8d70fc9010e004876d0592103c1f980a904c6002e0028e331c6e1a840058e5a801f00243b682c9081e0fcc0d580b706961dac3b48ec11d6e52b476c8c6b09e6010c007809d8da6337a021c00906961db4164840f07e606ac75b8c6b27823ae43b987710ed60f740c98e5f02de2afc3c98ae0801f01d43b487db0dd619549c0822e801300143b987250e321dbc3b6800902922a4c007813f082e0d6c06280431c9a3f347cf8fb91da650fc1fd8bf7025238447bf8279025e) (ReplayFast.packedGroup 6 0x27e609180ab015201dc03d90f521820cdc1fb90f68bdf3a9c2f788c492ab251c077890692170f0c19545ef8afa17bc485492181da154a485ca130f36286a47ec07d00f217042da45ef8bde0f1c1c780ab01520fdc72b48ed8e9a12aa2f7c56112b60e3c09180ad015602a4013807911fa17bc476874d04820fdc4fc892113ba0f644aa814d12152776946919906724962476c58911d924868ef91730672471a476c123071e256c47e88ed095624842b080ad015217bc4ee89f993f2289c2eb8a5093f3173c3cd8a2c93bb048c03b807b137627e44ee924d052a0a5c928825b244d27e603d9185052a0a5c8c5825b22f9277603d833924e20a5414b928304b648e24ddd10f218a0ce487949218156009c347824091db158405680a90bde0bfc03c892111da245c48d814d0a6a173c8ef859d22e60cdc9a048fd9cc202b4054807d00f223f402185b491fb0e3c2b08961024a256c3a582ff00ee00a400a807b0ef616fc75784531d5a26ec49088fd13f2277421d80810a663a8487c8279147d3ab62df8125071e15844b08eaf0f36281475689e89d5f1a642554ead815a027c01480150a4e114c4e5843b0a124aea4b0c0ad015201f403c871d0bea121a4adcead12b61e6c4b04ead9d4e163c4b24ea78f1a1e545444ea383aa107a744c07d00f621d403b8029002a1af47444c8987b23222750c07d00f621d43258a390c22110c74fc6d31d3b1f442a84e998fa21b4a74bc5cb09c93a5637485149d1f44fc898816f21693a2627384e50a3e115a742c63d1d071ee44114e7d842e0ae273cc2fb064139261e3807700f2392273ad13b02de42c2738c2db07a2106a736c6150c79398605580a900fa0fdc0044e538f2a296a724c5c503a2064a721c4830b35049603e80790b7a049271bc8250fa231d24c1c7e110ed049629f85b6824739c405580a91c92394c7308e6d07ee0fe401280a9023e01dc03d8079024a15f4483896505fe38dc4c191cd219e0e7c41e88211c8603b40908123083a413401a806105e21eec4988787052e0c8c1b84e43825a390a71dc5cd0b39260e01280a9023e01f40a68a2f1306231271bc07700f238ec8eb81211c6d04961c98125120d39c673080250152047c2be812b93521e4c5474125825604947214e6d9cc2392401280a9023e15f4736483f84f20e8c35287cb107d23164628a4a9cdb25941ec8a8e9cd31ee431d4e658f961a92519c3d9135d255651983d912a938ee03b80791c75390e03b80791c7f38fc7214e61804a02a408f85790f2e1e545224e3f9c7e45040b890dc9c87390c8d94e5f8f421ef25cac7351729397640387f498b314b427247fb98b21fea72dc3c71caf072420c4e5380ee01e4093812d02a9392601280a9023e15f44c585791c9139463bf841e9c9b1e544c44e498f2e25ea721d13302e6433a71fc16d02de42da71dd1d7220a05c48a94e37a20a05bc9024e3380a2025a718c7010e0e1592716c1f303ea1cb2715c6050be91ad60ee86b49c5301d427994189c4b030415380969c43068c1d781608197032c708c19d0175381616282a51baf07a41434dd3a4124a04945819d0592104c1f64dd18d0219f469b4d2f8cee19ec3398d2e9b9f1e543c68d449b9b358c6e6878f0f2634026e6ce1f0f3a34126b1c7950f1a1e646814d5b8c2a190267fc035096a021267bc5970915054606c815099eb01ec16780ba99cb1af43284ce181ce4d5266fc6b70f6d337682186a12079332e14a8cb783c22f6a65ac1df052609f2659c6f705cd32960d080e3023d328e1d78652856b0ad464ac0c1012d322613c86cd24ed320e1f1830d076132062e58091032d31ee16483f6871b0e341964c778c2618f263ac5330aa51eae3d5889298d704041964c618a8a16ca624c0dd02c1311616783f49887030c295445b8e121902228c4510036116a615c0c3012d30a602884cd1803109c2294bff8e3619325fdc7e1063d29be394859894d329bc3c78a6897f30c1c98e4bf78676225431d87070aa1168e2eb85a297df0e141984be982362ea63ab857097330f0c10d8330972b0f0c3c04b73889a16625b2d34706012d0e3ab811b06b52cee36686a6966b188c2574b3383a21062597c5bf093a16c2596c5c11657057c2d94b198c4e00c258bc88510e2154a58ac6270c4a00c20e7c3bf0f0106fe0e781bf01752c3e0bc883e82ef03bc0bb4b098fbe0a82583c6230c992bee17e83a295e707a41444ac180ea01bc5604ae180ea01cc55f4ac785e2105a560c50d09792afe30a86a8957b0e442554ab98a6a168255bc2cf075e51ea27ac07509ea5062557c5cb26520f1c05d80770325225e2df85b6810706cc44b80829557014404a43db8c5212ba007c4012912003c1ed4aa78b8a065a552c5bb0b86058c00b80949547011c04a45e98bd215142d84aa18342038c0b04a938d8a139a548c0a7014a21544c2c6290dcd203e19b810c8a6f039c183816084ff10040d640f7901e0784039803727a203543da87b70d6a4f34402939126fa503413f874906720cf419f861b286a0e7c07b883d0a6e1fe24c1c5450b7617842d849738ade047a43ac6bb10e925a60b093af01d216c24a8c071271106663188198924b17243c048df8322172c04b48b7867e22da46dc8850b3523660bc829c91af0b2417b48cf83ba4f749c9822891930c1419548c789de)))) (q (q (ReplayFast.packedGroup 6 0x144e289800719be19aa78bc0b30142131c2944cdf88c23c5c3018cde9e2f04f494f466b8a26001c3358cdf0c061814718813d0b063c5c94f884f8046004c22e84570c6a017400f84652546494c4269235007207749ee87b70f761c343b38205036a0c644274f179e224a5a784c0230026115c36084529c6304f49044cdf827a4a824ecc86927b914f63cc8a468a2719ac2aa8507948e1e5452040078cd63c5c8b18513000e27642858a40800f19ac02c90331e2e458c232916722aa1d942898a4711ce1184784805d2296001c2ba844d141e14f451a400780b240cc23291670eca3c2402d912b08ba164c42680070a0e2902289c05920663c5c8b1846522ce3c24754916500ba452c16c866b08ba028401180130c0a18048a28583109a144c22b91490f0218d401c81dd27ba1edc3dd870d0ece081410181b503720c64148816b07f20f3c04990b902de0a5c89b83a9229d14f639e875f119a232c44a88791c62159431f853b0a7a00e40ee8cdf27b93c6e784845d0046004c78cc58308a53c5e8b2845d016602844284f0b82de20d2335c5f90cd53bde310864c8cd73c2c09e8ef68ccf19ac38d86669e17286422e80b3014214b48b14f058e1a1edc0304ef79432117477b484d8046004c4264eff88ba3b5a0c4c18901253bde76b929e830302bc00f801303023b041de81069de749b414a92809ddb156c3c04835806a20d40424ee99dd246dc0b890e09dd305cc0b690d293cb1cc43c086c113c9001e2b080070f6a4f749e89148800f4efc087800728313b7624e84ae94a71b1404884e89433143c2aa898e942b0774a1d4a0187820fca4fdc0af003e058c7639354938302c4057840b07e926ae0fe8642931f1e5c53f45559dda26ac3b2898f0aaa162422e80590046004c8428edd1e21268e78890848aab263c4d5866f1dda1a3c34a8555134616242be89c10a1e27d45078a35147614cc21f89c78c264d3c31d889510f52706011801308ba115c02e805b1402295c21f919d067249724d1cf0512ad15562be858913561a5434787610eca017402d835d05f215544fa8a0f146a28ec29989c08aab3bb42aa898f0f3e266428789a29383184c42549b387023baa4c7c5550b22263a478c3c11dd115561c885891dda1554255874d1dee3bfc77985911381155634a868f0afa23c4076855514a628544d989fa8aab1a642aa89c711e215f407685550cde280421f855910e621b43dc88791432184c31d4eef8a664d3a50cca19087e3bba2aac8f10d3203b4337879b136e27d451a857d087e283c299855510e621b43dc88791ddf38c431d48f18d3223c4776802300263bbc76e8f08936714cc9a7933918e923c61fc8eed0eb6016c02c8f0b006e16440a381c91e2e26cc78c806311e21eec3c383709e333bb402e80230026118476e925c936700dc3ad805b0046004c03087bb0f0e0dc41b783390d2a115c4788461233923c64d980ef11e13c5e2be92a1016602bc2fa4f1188c24a4a787c33104b6105a785c57d1e153c362df8b949e1702cc05780590bea4272784cf0908c24572784c05920653c16287895e8a27008c009864708ad1446288879b0a253c063a8837d09553bfe02c92d508ca427277ec6c30f013bee51f8c769df352741714ef7816602bc3a785f4930b19a44c2866a9de702cc058805d0caa1ba4778d26325aa195c96b4eed816602bc05085910afa17d429692ce93573bb41c98ef1149a1e7c4d54ef18f221e4c4cc4eed9dd63bb44ab879112cd3bb605780b30afa17d47764eef93a21e444db4eed80ba016c95091a90672498a775c751095532061e68c809dd317040af81909dcf17043c04ee59c6e0c02771c983060129be361821f14de0caa770c6210cd13b7634a84569db310fc92e498f936e1e7c4c7484b8e8e212c9a74ed7816602842964ed38e4e1cac0fb4153877e0eca097c1710b2e218c09781529da30b4ca234ecd899a3b2621384a682a7035c0b881528b5716ac9aa4ec787824bd20bdc0bf02f6024a407c0d5101d3b0e217872c9d8306046244ebd83ae148430741bf837e3ab2641c3bb190518de40e87e10d72235431b875e9d731db41dd87809d6f10fc75ac6150c753abe381870526693ab62e2860e9d4310f4340863a9d13067467a4e618efa1dec726c1930322013404b4c018c9a177402b8c009913014404d489f80fa01ec44f4bfb8f36292a51fcbfb1139289e03b807b0d86087c160495b80ee01ec1788213057117be2f7895b1c9a262a509c07700f207240aa497ba30e493c19f927e92b717bc2c7897b0f3626222f7c5ef0b1e256a4fcc0ad015601f403d871b0e9a3a524adc5ef1c92256c753838f1cc2048c05680ab015201ec498890713f2170c5418a13145e049474483f7151e1b9c6448a78942724c454185c31c92241c17f80ab00f6009c03c814d142629e413c91cb22da0ce419b91c3239a090451391d30cc2093c8ea86f52391289e03d807904f23ba437c86ed239220fc20686150f021b045304a138b8624c403e8077002a01ec013807910ea1af47448a612622192c399851f0c521e044e78a6d0d360f0c33a8947044a07f48e049f9824602ac054807d00ee01ec03c89ed010227e413c8a7910ea284c517814d219a42f419b83f7219d284e53089ed015602a403b8029002a0494504845907ee2a3c22183d92229) (q (ReplayFast.packedGroup 6 0x469c8f7815702da0544419813f06660e5c1fc83ed25690e9e0f2838f072a14f44cc42ad8022017419482ad084643c49cc8333071e0e9ca549116874f02c405783a707d9180600380ed00b601640a34423800e05cc19482ad002200dc057805d003e21a40f29261075205841d394a925690ea602e9261016202bc1e083c729524e6443092b4855b001c02d918f234e430c0f282ac865302bc050801f002606143358092855b02c402d802102e623e41e083cd050e24748c18295052e462412b91788303117405980a1030214b20dac037100d066e299884a8303004400380371cba06020c4c609031106062fc8011000e02bc02e805b003e06d40b58173033643c477490c302c206041d383a9222e22dc87d4181815e05ac00f80070022066c77481630b7605cc02d90c301aa01748789109006e11741568f1d2236118c89287651e2e097c890806121de060421186b50f690ab67408f2c833705b40b580af0142007c00980950b861354264819b055a058c0508013012a13242e1805901120ca438a86030b610ca60508013012a170c22e8188855b0164044845d1dea06220cdc0a102d6004c049816d006e02bc02e805b003e0ab415b83bf02c247b48de91cf23ce47148b8842327ba035409787b68023016400390850022050c82f88e90bf2016402d903b01aa043c9ff87f51c8e022405780a1002606d40cd816b02e605b48139051012a024c552930683cb17f450c417d82e60212097c07303c21ada022c0af003e05f41d3816080230164194909b11d24214003845d016602bc0508023003e004c2c1858f0286004430085bb0b86171484e816308a6129c04a9051212242648138045025d00460038059210a23a42fc905f0652066c723808908ba0284009860f0f0217347849091002205ac0b99027012a1b140494011800e011402c805b207623a42fc80d500ba41b40da87f50fb24ffc07a81570a6610dc19e83410aca21ec45f81e513f623ac008419b80b2016c81d80d500ba41b405880af125a06d43fa87f327fe4f2c0ab8c9f0666423420583ed072e0e9c0cd9050925b01640b99027015e028402c801f002605ac0b68cdf01250ca64748059210a0ca4304858f00b2427c02e906d00b640ec044845d0166028429484b112c61a043418a5706fe2794496895e92c7016484f805d20da016c81d8e47011229fc33f8a5d06fe1b044b18781125b0cfc4e0908c865323a40038059210a11744fd837f00b2180c84e8765014202cc29485c300b640ec02e906d1c8e02244b1833f211a0994840892d03121e04813803d065124b605880af08160fb44d383bf1259263e393855e91d33bfc02c9085072a016484d90850286417c47485551432141a474c5fd0a0d200e848909b08be427a003c00700b242140038059027a40ca0c4c1890f010ca605980b101420164010852909621b1435e84c70512426483b84f310060a5414b908104ae419a0c4c0b301421364294400f80ba1d4c334400780ba001c929813d2295001e007803b000a02bc00388e9131e17e4304860d144638c48aa8fb50f023b34785832909020f24760818910d2476c0b791089e17007c0098ed78b06041a766c16b10d138c630485f9000a02c4057805b027a3aa489587811c623b5c9cc88692952456c199816b07da0ef47664ed7881652a48ad4ecd8142004c04990b900b644ac1e78869295205bc8ad83a7226d38c602d912b1d52001405880af26360efc9cc94a906660fb48ad4a239c6245124c7c0b311d20284a5348e9801e118494f813d22c521a64348060800f003c2318461000e1174474813d22c6459c78b916100ea13cc12f8f3491d3003c01d8461000e117494f8f17253a01d427993e8810f0a6404348e78c1a3b5a0c0c8e90f2a23aa007c00f252604f48ae409d8c421772007c181000e01640078a2322c640cc23291670eca0274287898e813b0164819846522ce1d94277805d2296117404e8ecd270e1e8ca2288e70d36195412f822b03ba4522473c6491e15027602c903308ca459c277845d0046004c0a19145013a115478d864911ce3cd69f59148813b016481985cd096216fc04e90b9099a45842d88e290a7e1ed44268f0ba7ba452204ec059206613bc03780351006027413291509d9b02cc037807521723b348b04a23827a0602427c6d10cb9003e0c0800708ba3bfc09e860900b202242898f1d0f0218340118013228a003c78c44cb815e007c9aa83c102c5003e02c90330bf2173405784b1098613548b090b900ea13cc01a8f0b226e003c4b4816b1131003e02d912b00ba452c05880a1072e0eec1df83a705ee456c8a8833f001d060622e85130166028401180130996213c78e8a2308a612c426a9155221214b402c908507f61834904878103023c2c8ed4a23909e117405980a10aba288c1cd913e9447016c02c81af028d213e427855d22a9213e0039155253e04e490485fd00b24214427920893f71e343ca8a84899701641fd845d0a26001c01180130ef6156c22985c309a216fc26589fb22aa4a7c94e91db0b2e04e45118f318bfa4822796c05901121e02794cfe908c23f6a792c1fd064a3c8674186429e3b02cc05084d30a51269e53f82dd134d337e828866b877e05820c4c0a100260622289c02300261ccc39884568017002c20140078a26001c02c813d2109) (ReplayFast.packedGroup 6 0x1b144f189db13d62b8445687ed1d6e16044ea4835924e24bc48f8ae1115a1fb475b8581122920ce33f806f00e607f4150880d10161fb43d6864315c210fc3ca879b10661af453b89ff0b0228f2419c9d513b616044f54809933e1af44c947dd8fba250a403c6fd097920163cd89428fbb1e3c4a547d3877a0ec232dc3b307720efc32d46e38e5219a2370c6230d76193236dc33901aa043401b93968d6b1eec030466b8e560d72305c0c30131180628181ab0be5177e02981068b574aac95986a124e515ae2218d5a8ab71d1c39e87431c2d14f633f86790d0637f229dc53b1a761b2c6a0453b8da21b3469a42a5a63a0a943ff452f8ce219fc33e8d388a4f34c46978d2a8a2700d442144cb81d216aa242c059017a21f221bc0bd154510d629f85b2884b18b4018442387ee0fd41dd931c875307bc29743a589fe16b42f94341879229ba19ec6bd0c5e126c2574329834e0fd215bc1e704810ace37080b90dc50ab602880928407172c0cb41e58b8e157a0ecc7150e1e15c20dac5350aa106263fe822882a31e543c78a8a827f15c42c941298c121e0207bc3a5055101162b5872c803f1e3436d4011a5624aa43509270800f117405980a1002203dc0c480071e220e6c94f40078022001c0c48fb501ee00dc22e80b3015e028400f80452546119494f8f1d0c1a149c25884d109aa442403087b70dae02140b58171261a476c75c8160808b001c008803727520624003805b231e035422e80f711ce4a7c0da8605254213bc0f283d10c163ed40d780590112028400993bf0252043419981d92502374c2098397027e1e0402283c1077e476c049815102e244220ecc05d00b2008416d8202836b00440c4845d000e03dc02d918f11ce4a7c06a805d00b200840da92a109de07940ec93d10f6a080ea0c807300de01c4936910923b609ac1558ca283b30624003805b231e035422e80f711ce4a7c0da92a109de07947da8059011202c405780a1082604fc0ec816b0406043c086856106660fb41e08eed0046004c22b86950b25080e008818908ba001c01b805b231e03543ee931927221eec07a93dd0a9e213491a41e580b6463c02e925306ae4a2c19f88e327d906d60c4845d01ee016c8c788e7253e017492985cd0aaa286452381b503ca0f4419f835712ad0796940928b08261e644cc41b58312117407b805d016602bc02c82db04d621342ba8e2a8313050c07b41818302118423192d083034aec23292be827f02c4050802300260bdc36286c308a904be2318fda81ef004400380f7241204bc901818103ca0acc09f81b51e2a0164044845d01660284232921b0312149a0f2c0a10026025c09fc13f036b099490e418180b645d406a805d23fe00dc22e8023002643840378181036a1f1404284b104ae47e49ee81dd0f6e1adc9c8843501ea48542a784528303438402d917500ba47fc01b816b1dd20604a5492128303007c0578161072e38849008181052e095c8fc418180ba47fc0f0880917b504be003805b01ee45d406a805d23fe482400880af003e4f443da8805277e327c909812f02d606048708ee91c420584900839719950606003801101ee4824097816b27a21ef43d780a10026024c1488826827f1194231921b09aa4852097c05b22ea0354076805d23fe4f443da93bf193e484c3db870d27221b5c01b845d01ea153c097921b027e4854231843b086e487404290e104be47e435a807511ca132490c413f8046004c22984b109aa0214870412f80ba47fc22e80b10142008c009802108c2119490a921d109a114c22b91f9096218d40ee808504064384148829309b6024c900828719460f040c840f7825e04fc00880f7075104fe2fc81e4825f03dc0c08011000e4a7c02d91a701aa00dc22e806110d21ed43db85f9277e4e4408780f50ac2153c1ca859281ef060400880070142004c0b5817302da03dc89191ef01260a4400f80af02c20e5c02d91a700ba49849e894a90f6a4ad44028e21196e49e207bc00702e605ac00880a100b6004c23080f72186467404a84cd055a469207bc01f02d602bc003801108c20adc0b18173027e1174050805d002603dc878925d012a137402e80590112108c7ad878081ef001c06a816b003e00442308465056e05b40b9803706524424892826522064f449cc94a90f6a1edc1a0833d222e4efc710810f21f601cc07b812f283214ec242861d0849108e01180130b7e156c22943a78b7e1392194c13f0302004419480a10026025404986c5015e007c0b185bf00b202242668f290f010ca60508013012a024c36280af003e058c2df80590112117426f85130f010ade0b6816b0142004c77491e7012a13348f682ad80ea13b42ef413f83020044003845d0142004c3bf813f0c1e0ab4211816b02da0ca423083a71dd2479c04a8093099a0adc8f691bd00ea13b49f54329a2460ca48f743a98752001a211c011000e04fc2fc83a9806e21a21d3c77d0046004c26583290b5a446c9888f18855b06043bf813f0c1e17343be8011000e03b422e80af0046007c009807f02e60ab41e0815526aa16b498883a708c23c640b992b9096a20d21d3c05b0752469a156c0110b0615e42c788f311ea2414299873d0aca21ec3e9833b11a61d7c2319322827f060430082ad0022001c01b80b1015e017402d80610f6a4efc09483a724c2))) (q (ReplayFast.packedGroup 6 0x1fb475a49e7a67e0e8a4f2c14d15f5278e4ee878f0f1a36624eecd9b0f2a36724eac9d50f1e1e446bf49d59b361e6c6c142cd93aa1e4c16649d599aa1e646ce49cd938227264e2878f0f1a37ca4e2c9c11bea1e546fb49c18f221e6c3cb8e1e917f22fc4dec7910f36386a4d8c9b1136b2f4c3c78bd693631e443cd8bf2934f1e7c6f949999332267e3cb87990f1a33b24ccc9990f261e7c6fb49999a0a1e44675499399fa1e7c6f748438f32210a4c3c9870f2e1e645d2498797aa1e7c5d649738f3233ea4b1c2f1058525869a3886692bf1f4444d494b8c421a2c33141a18342038c0b14943919a207c19d83210e16154a499d2e3267a31d2497c0cd0a5924ae344862112550276344809c925b0bc410b82c2924f249c6c9492b8e9a198a493c6d11b1507060e09332923f1b3436a8de8923b1b3436a8d8c922b1b3436a8be48a8f14d455c933d0aa104762a3811d1751244e2eb89dc92231c3c3c049058d963642469c9050f3a1e7c4694905920a1e443c78ce8920b340c3cd8cec920707a42cc48f981de31d247ac43f264523ce22782210b3123ae58080ef1b311f5e3eb878f0f1a38623ebc7d71c3905460a88a850f1a29fa474c78d0f2a2fca473c8b30f1e1e545fa48e59bca1e3c6f148e38f32339a469cdf50f2633a245fcdf10f1e37b245bc367182d0b363c68cd283df07bc166828e91672fcc3c68bf091633c7c80685fd200d21f61b3800690f71e3457548698f1a2f5a432c791109f1e6c58148438f1a2eba408c6711df506a60d489728fbb1d04427465b8e52196a3e9c5050301121603b8484810f00fc04347cf8ce63742065c2c90195168e29c85a28f0b170442143a5834a0e92356c3cb18d505f601e817c8d57172c52946a78e9e2582346c1a71da1193e3388c768bf70e0c5cc45ad8ed61db40b3802d0ed24ebc05b942b034600222cfc0590111162e18387d28b0f1aec59a44cb834a132a07bc2cf01ed16061e48a26897b0b3432742a18d4e217c04b41758fba01c403a806f00e6162c2c086bf0d7624ac52c81fd0542202ca1986f3130e12f40ba90fd21aa1aac1d791270b0e44620bac4bd0b02162c35d8a590fba1a34037807500e61afc49581fd054220443e784bf087a27242218a03101650cc379898711021a7425880710b5a47449168175009e173404d859f02be28aa2d6c4bd0b02162c35d8a590fba01bc03a80730d7e24ac0fe82a1101650cc379898700e21aac1428833249246fc1d7923f0b0f1e1454344bd8b02162c35d8a590fba1a34037807500e61afc49581fd054220443e784bf087a27242218a03097a202c440869d00e21ab443290cb0b0e17342d6859f1455161e03780730afe43fc2fd858690cb1604356858b0d7629643ee868d00de01d403986bf125607f415088110f9e12fc21e89c90886280c40594330de6261c440869d0efa01c40ba85cd0b3e28ac2d691bb03d620ce027822482eb01d4037868d00e624ac15088110f9e12f440594330de6261c3e68881096201c42bf858702ea20cc51585fb0b3d05d6038806f00e6240c04d8175009e17f49174861891e12a4017842d16560a3242fc0190036217614480b9095121365218791150d210e0af85b490671df43bd880782be16cc395931c8de701c40398afa8d4f02940538289005e12a22c0c58b14e61f742c585808b0b140c16880ba8b031a3437984b10d8e01d403987df1502160442e87ad0d4e1aa436486110c3229a43a686890cc516063ef8a8100ea01bc25f84bd0b02280c21d8591139116062c285811392142452147df8f1a2a1a379c07500de1b0c52c8ae111621f3c25f8443087a280c4e4857f0b0a290c3cb8a808b171f742c586f30f1e29ea2c5c6bb0d7e1f742c588650fbe1e3c421458b8fba1a3435d806f00ea12fc3798ac10b0e12f428588330b16201c3ca8a0690671a343798ac11066161a2c5c4430b15210e03780731266298c0fe82a08b1701d4037858b137a142c21d84bd10be21c49918579142d162e2c5884c90671bcc346807500de15fc2c088330d76213435f886110d2142c21e84bd10be1fb442148698f2a2732430c67f0cfa2732421c64303fa210a426c79514bd20ce3ca8a768b0f1a3403a806f00e628f435f86bb123e28dc0fe82a110221f3c25f843d088626e42c389f690131a6455e46f583a23ab2379c68d0de601d403986f515c22cec49986c314c51bd6346807500de22c43e784bd0a1612fc3ca8ac10de61bd440489cd14be2924221857f140d202603a806f11621f3c25e850b097e2b044038a371372110c2c289f6900f162c2c089bd088626d237ac6c31222247c2c5892e8de701d403780730de61a9c45988b10fbe1f3c403829e8de701bc03986f30dea0a7a379c07500de20443e786f309791a3634686c113ce1e3c4f7468d8d1a29643c78a628d1b01bc039868d1012279c35e8a7312562b840fe8b091165202636289e68d1b20cc346884d0d8a26c42c8879513d51a36419806f00e607f4150880d101620843d68ae110121c24309831f14d21e541b188610e9a12ac34689b10d7a2712404c07300de07f4150880b0f5a2b8440687ed0c7a19bc338867d14d221843a684ab0f3a0e44404486194ee1af44f5484d906624442c888438f2a24ba41ac30d06b120ce41988350d7e1af44894835906619fc3ca879b106a) (q (ReplayFast.packedGroup 6 0x22fc4ea8df30c2a14d42b5878f1aae36ac628848311b515ae30a8daf16c631546ac874b03fa0bec9c7856a8de333f4141c9bd11a629fc1e085cb117e275430a82831be614d49a589b10726072420c841f07a20b6c378878f16be36ac62881fd0e96175c3fc880d110a238414e859b0d421e2a378cdaf16c631545eb874b03fa0bec40686f105461f8403f832301da065a141c3c10b96275445f89bd11a6057c59693290a621c74393872b1be20ecc3ff931d196e0f9c13b83a9050612543c285030cda247c62c88ad10e20724490c921032126f62c4857d1379341e221843f1a0d26f64698a7f26961e6c3c889b1137a370c6cd8c7105f618543a585331d3e10fc2c88d449e1710ec9918e310981236e2eb88da92bf257c6ad4b99973215aa784c6c70f0133f60458cfc9dff1cbc04585c10d8e3ae277dce990aad3b4633f8be091b71fe446d4bd798aa36bc7688bd6811b02341014a63887e3a7a48fc91f14c637d2768c5390ff30bec3a587f89d9b05240c8412187220482741c5d10ba6368262cc6150d492cb60af83c1112e2cb424a8c590be9398626781929c43155c4af8eb48977120c25d4a8b8906110c0da854710e605243e58a8b263933f6183872f07821db41c5832b065a1b1c3ff81830f01271622181b5062b257c321408b939a27144ea8cfd02be05242c888d30116201c1c988bf1cc2221444388710f961a546f984ab0e9a06d4710831499fb16444698807138a0f0434a8cfd0e3e2af2730cdf31d9a37f43c78d569c431e3c7684df39b961e3c6e4490385f614d499a46ad8a1612ea045c9c513aa201c04589cd0b221e6c3c88d691bb626f47418d448d271d1c150c5331d3d04de05385f4811727341e0815f0b82022c62c82a1026e240c39585b709fe15f42fa41378d2604da150c08b139a15f42e0876d078221640af8c590bea029c0e48e6083d70e14356413782be0f044e685c1011617342aa81eb061a1d4465b8df300320a847108137095538ae1ca84aa99fb33f465b87ff003200bc22985b8988b1c7c2554903a63a31141d946938782057c4e2808b0b822734349830d1206191c15081391c553bb60a194989da337246ab8de909061a8a531c6cb1bd507ae2e586c10782298c224844f173e07aa766cd591bfa372a150c3c118b21db40c98e6100ee02940539337115e0a840214ec789fe12a2481d31d07660b3c4814ec388764c8a045c15f0b82022c2da4ec18c4216e2715c3c11c553ade1c78e5a9d3b23343af4e838a6a10ec28484830aa212ec718c7c310e538ae67e87ff196e166400c877b1c4306440ca80bf012d37f629a85229207240c1448df7803200bc2294b2b89062caa6f9ccfd0ffe193218acd59087634a20f5c3c119fa1b042ee864d088e07ac18a4d03888e1662606c36b18192e965d28369171133f63948627196d31660548cfc973f01dc03e809f015a31625c1cbbd173e0da45c149d19a062742141c02103ee0a0c05d4df180f2009c65b4def8e721cfc39d8c669ba7186436586a49ba319a433182390dcd095e20c82570835362e1e08cb70322065400c81cd012d35060ce81909a7f174436a848325b90c4e1d983b500f60c4a18ac3c1062600c40ad8cb686270c4c18a80309a7701e403b819493ff27fc2734d3989ce030c29649d198a60d946754967858a0a2243ec96710fa27424e2cd390b12271269cc78f0f221e342c48df29a6b1a244764d2d820651da695c755047618843458664906b0f8c1bd883494c7177453185d89a070d9c1b58c1299fb02d40d59336900f1cc43608ae082431a3c476408b8b82201c09086c1011533b621384ac947f28fc33e86831a5928fe70086811a791c163828a3e99d33a0c63b4ce78e120c8a66fc7550c5a1cb266ac04d0182024a11ec7270e3a08f2665c17f0abd32de98e83b3059e0a2211ec23d0cd9328e1b28b268fef1d4c396465f915a1fdc32f490392060a2264fc71f0cd131ae18683b8982f14cc5f0c43f1d6e2e6674e889a96771dfc2e2816326392cd62998da2965710ec2a349038c4e240a58cc535161310fc2a84ae18eda3b1a42fc85f14452b0602b8456954b110c5fb4aa38e1e1c4c3314a8b84ee2afa543c0ef1456356a53fc30d19060f8c3a8837d07520d62513ca27113529ee3a8837d06b129de17d87490d7129ce2ec864d089e2c62537c2fb063d022e1e085bf092a057c40385b30e4e1cac3ff83b30b320b3c26682890326022c0108e8894c71ca43ff4a5f8eaa0d7252ec1f90c99290e3aa8a428117022c0e3819294b31cbc75c4a5785f60d9418f4a53809e026a434c2fb06ce0c7a403c5c10782201a430c42d1d850c861908a2710491a8e30c86d50d4512fe04084be90bf1e5c434485d8f1a2f82090c85d10be0a841d4807d10c20f040af8193017202dc24f93150b66065499b81f30e3a048409b81c906ba0fd243dc79710f5291e1dd830d07c60eca42ec02b005a2172515c89b113a1f843e88a2b064522de1b588b6948708ec3344a3d89f2183a51bc217057528ae3858556944f1f442ac4993885e18ca471c9930f2e238a511cbf50f222f5250cd139228e05bc85d4a1789f212a24d6c79f0f2226b20e7c76d039d281e27c852c92c70f144b14a0382b606524ffd42b09f213a24fdc67d0cfe34fa4fbc36718b527be1bc835693d70f1442c47ed915a) (ReplayFast.packedGroup 6 0x1a3c34a872b05f228ec51a8ba90c26283c3a385630d9e1f243ee8a4c800f016419c80070b2226da02cc0591366255c1ca80b1015e016c8d5918f066a465c1fa8591024226dc51d80a18cf2290202cc0b30142016c02c802300261a5434c89b70a5a469c81d8461233a162422b4da18c4201746d0492d878a24b2549c09115250f2e1e58dba915b1a4445648f38d8a23ca5b9c6c116e512160d584849a9f17046a7420f8d86083a74fc3bd1e21138e3b68e9e89c3138c3bd84e09efb0cd45864f7788c2525a7b8c8010f76521260ec3c904260caa608c0ef06010bb616182c105da0a3a5d7c651097a19b25d1c07700fa139a5c9cb93183a0d9c5d74b87970e30445d14f6d822e0d72608c36718212e1e1b58369170d34166398d0506ca2fd205ec0bd012d3da60a08196974b27445d245e98b8217a27b3c5d90c9a18942294b9386d20dac5c94c0d981a2e0a7b1c155194a051a7afc7290e360d6a7aec1cb02aa051c2bc8ca48ff31ce43fc4f57878e07445534f538bc6183a2f4cd8b0b6e17a40d280ba9ea31d543344f4d80d609ca7a5c53f0a864d52107c627041e193259acb351a093d1e0ce81548e77156c39d429d84f20a721eed23b22220a5c939434b8c320bf4150427b87ba0d2c13d49498eda0f044a44f438fc223543af4f3d8f1248ca79ac07900f64c72796d26724520a6487a4eff80fa3bfa790c4fb0be9353e0ae8d4e9e3b0b141454f1b858a0a1a78cc27907390d2e9c693f3052a0d2a431c04110c53c5e0f4828c9e230c1c1964f0983464d520f5c30703d5167e2cf8193032e01e474f80dd28a601540048eff884e00c2756c4ad0c4a109c2cc410f81aa043a750c2cf051d3a7e017802b0ed64d549d180b71b7350c400449c9814627223fcc55b0ff1066e30c819a9aef0b5c3754c1b9d3e2df259accc507a631ca382c705166a35da0acc1590b651eb66dc8c1a8d4b1eb435241a98352051a74fce1d04f2331274bc4652109398617e8e9e9c770c2418580309be30c3c6f8483180a220c2712c5451b1537c6188803098ff478c93a925725224f6c8ca4c1b98fe0f6460d4d9f8a66367a6eac5390bae4d3a3abc75726a136fe0488e969b7704041984be997d2164a6dcc3d707aa3012070c5c102b216da06fc0df01c21cb26d1c6bf0ed21e025ebc73917ad3686344874d0cd12a4e2e58a929b1717042d84d6586060f544b04d5385fa0bec5fe4d4f8a9616ca39dc73b1b7533f63c68cc2996f1cc435f83cd0ed225262e2878090fb21f44a448a987ca22a2641c6bf0ed2171498d4c0d981a1d6c1b38b8298b3131c3c04c558ea61992623cd170f1e346a5cccaf30b152d5e790831e966f18547504b2d8e721cf46e14abf8e721cfc63849b5994a06424b9c6730cfa2f924afc79512e5221e3ca8bea8d5309dc35447f98e8236e2354c47f0d5118b6914923d0d4248da010c0210b06022a291c6751c25008601085230eb61f5a010c5230f2a1e344af8021110e31c2010c5230eb6278c3ca878d0116257c0e885c507821db4010872b0e2e0c1c3c08bf30d8e18b43fc85351bb50086291875b13c61e543c6895f157e00845f989b51bb52afe0f5895e951714d42998da0910f022c0e883c1110d00860af8021196d26f616483f4936b14d4316c6150c59257e6b1852291b7236c19549218f321e5459b46d3888626f2291c523165a1c5c04585c507821db4784808b0af20c3438b82f90e56022c2e283c10eda37340e8878113c61fe43eb808b03a217141e08615188e2f5c62a87050d721b4c43687d50aa603b4101819109b2052471d86f48ff30f040af8e610b6d148e3fc852291b32de40fe8bf08ff315e404547ed9a8e1e3c6a1455192be06d2291c8d9136a373429187f90fda36fc6b28e1d1baa14cc22185d70aa221b4440859d029232da3f6c08b03a217141e086150fda07ac4908a8b08862d5c6d18b99179924861e08d531a9e2ee438285d70e862484617888787c60dec20c47ed8fda37723fcc08b11b226d46e681d1078217140af8c588a4723644da8dcd1ae236546a58615196e05240af8d770e0a120c2918885110e1f2c55f8277190630e43fc81eb177932de04581d10b8a0f0462cccb7263a362c0c980191c4a04f420f4b998a6607f45cc48d9965a1f5c6e68c4718b21c1446c8ce38f1e370246cc615011607442e283c10e86175c4f1878f16f207ac47381fd124231bc6418a4707c609dc0a4841b0b3a0b6c46c888692431fe417d88850da616743e88149124131660108c558f1e3762623c08b1b8a367470f85331da216346a34bd78e861d1461f4b63870e1062596c58f011529fe12d84aa9393029c2fb40218782057c1d983e507ce0f046f8808b02be32dc9968021017612542f187848c9f4e3c32749c183963ab24dec43f1a1126d604583c10b8a1db4363885891cb04f420c47058a6a14e46b845218a42146c05d46378e0a18f2212c62b084918b639f8636846b18b411a8668888b11142af48e199c60d9462348db8416086401848ad8eaa08ec3158668901b0fd416b82d30ccd1ffe2ff8f3e8117022c4e4808b13811fb65458d6a8de31fb462c463785f60d9c35c8e9f0c6e232c18f86390ebd0a0e37888e481170a0c04588e50506022c378c7910f363822141c5890afa0a0a2b5c9830aad0a0e4de88d314fe0a0c3788eff136a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6a43ec70f0e2a2d522b8c7170ef21dd403d80771e6a0afc2f74113937a08b43bc803706c6105c0ce87170e6a1e3443e811300f201ec0558422822700dc3bc8363082e074c0ce83f90e261dd4059812d01763a2445482d305ae19447c68f6b1dbe3eb419c8c07022631b2059c12d1fea02cc3878715114a15c24dec22d0e5e1ccc407c1d50b2508b60ea81c90af61e5c56c41118f1a2f2201bc80f0af600dc18e8111025a0ccc4de8b7f04863aec19b8f3282232aa41168037063a0d8c3878717025a05047f8811104860d745d94bc3914a198a088ce2f1d764f4406a939502212ece398872f184e317433f8c6e955308b44078037063a0d9c1b58bb304b209345548f44976700dc1b3822d176639549e887b5277e40f40968eda976700dc1b58367101e0c7455482431c5e4f443da93bf207a04b475d4aa986c61c5c399873517661d5c60f8c0903922aa25d9c7310e1e1c5c340868326a2316a4b9c97317b219dc5ee403797861d7401b4bb18e621cd46d68bb10ce62eca6d6c7310e6a1a0433d8bd8806f08b40968141006d2f0e116880f0e5e1cd45f88bc3200e15ec5da8bc58a1e15e45ea4bc38e5e1cc439a8bdf0cfe15ec5da49878af2261a407c80f045a04b40a08bc3006f3b6c72a803700c21ed49df810e97871cd43978bc70e622f0c33e8bc4901f1cbc4078c33981a30cc0e58dac901f0dac1b18733101e389c2098e418f2a3362713c70f0e2e04b41ad4c3383923032116c22d1866104c0968e27063a0d8c38787170e5e1ccc12d824f1d760d74791880f067230fa713c3630e1e1c5c3978735178e2e841b4824f06ba2e12619c22d025a0d8c38787170e6a0d6c7138c331709389e38b83630e1e0d6c3978733101e30fc619c24f16fd203e1b3836b1866303c07781c915590ffe336869a845b093c38b83630eae096c13387310e5e15ec09689bd16fe410c1fc869b0caa39041168f2307fe3afa116c22d10024f3498c87b5101e389c9ee8eba9c833d5476586db1c812dfe8098f5506723b2a554cb7f01de2aa2821c579187126f60ce84131379404e19b83351d7d36b68098daca07b035408841e383ba078c18f50178f2a2b72809c79f19b5403e384831e9df31e3c6bf44c98992030c77c500ba71e18ea804c78f1b3928ee51d8aeaa00b1cbc4e6500399a61e546684fff899a11627fcc61314ed2bc6398872f0e6a2f7c0778af098731cbc4cc47dd8e5e1cd43ee4c0d8e5e1cd47fc4b83981a2e0c61c836519a53ff639787330e6a343c5da80ef159d3fe65e3872f0e6635c47f9c0ef15bd363657480ef1b0136163c78e0a9adb1cc439787331b12366433f8d0e93fb0de41ac49418f3a33ca480c0ed0eee1de469d87330e6a27f448080ef12812f063988733178219dc33e8d8497831cc43998d870ce636324aac0ed0eee1de439787330e6a34ec4aa8a08902f1ddc3bc881695b31ccc39a8ad9178203bc6b643a385fa09e41d14fefa4aa464c19f928e958f0e4456349258e660f344924feb8d2209c27f3c04d01353f7610b86c30c993f6624e87849fab1dec3be819295cb2be43c88ae48b7b1ccc3b585bd0f0102f62dd85c502c5011e02380bc9b7336e421380089fa34c8c299933a873b0f6417f839c9c8714e47214fcb8a064f5a7cfcfcb1f3e05c48d848278532511440c88269f9f0dd4464451f8a3e26627e6c7790eee06427e5c1731f3d3f060b9816d21913ef632982891d3e161c1124fb985a20a3a7dbc37908393ec6965925f0cae4b327d7cfaf02e205b486f4fafa1a205cc8da4fa79f4e42e27d1cfa3216521be373886f0dd13eae89a816f22853e9e8a2816f226d3e8e897816f22793e7e86d816d21993e76530893103fa251a7cbc78d1f271e545814f8f878e064a7c5ce2d050d3e1e0d183af12d13e0e84e859721313dfe72e81ba9e230a5416f4f0d8c92309277cc4f90a513bb62d682509db3028c05b8528873f0bfc1cf4dbb834a05821a6c353069a10726d0c07300e2432a5bbc02f005a0c5c215410d96ee0432409c78f1609101602888310126025c20283c710252b2e565867f15e9158e35d856295cf18845734cf9871e302e1e28ac6973b127444b458b877622a42c58fb7082d2e065ce8c0b06d62e025cec36906ce2e72380c0ef1cf118de380863698cb0de41ac835d04e60fa417a88c298873be40314c3585aa0ada0cfc057033e0892612c05704492c1e1c5821b188a0cac3be8b06984738ec01880fb065930861de832e97ff0cac3be864c885f1c9c2d985b7085e3b1a5d4c7690d7a2162583cbff0955283e1e18a0e95cf1a2c3264a4d8786086c5074a41894a16c251dc78f15cd28d609083910d2a3c04239826c86e70dcc9a64a0f86e623224fac76b1e1926de02b8efe92af13246214933a67e167240dc65725451f76637836517e11f266328cf906ca2f9a357cc1f184630844998c2483eb0a2c14381f5095d0f8635783e08d2f1aec34b8b068ac7188c32844358b7a10d22aac33b10a5141e34c89b287831a4433343818672206a058c5c102be0f0477640a1829a30d202dc5330ac901662e49326800f001c28340238e521c6c1ae401385fa1ae2003c591136e001c02e85890026368434a8a3b01424992009c9f5136e01740118013146a115c76c40078aaa173402e805b00b2001c4ab8751070226cc1ae8a410cde) (ReplayFast.packedGroup 6 0x1dc00a807b004e11ec3bf875704b20afc40ac22502760cb23abc0ab013e01dc03d875704d92036159880c828b19bc0a284aa8be71ffc2f9480d901a20544f0867113d1205603e88151512291453a8d3f14592056338878f14c92036535878f14e111ee03e807709ca11ec5cf45f38cde2984541867114da1d5411d85f28fff19bc4d947e799ba40e23eec0ad015601f403d8e948f3f41ac35090728be702b405589848abb157422b4577815a02a42bb85f28eaf0b0417b46db877a302c2f743bd80f601e41de444d847619a43948358877f01ec03c83bf07690ef61dd83b4862701ec03c83bd17f1010e1cc908c803b113436d807920a201dc81380ab015219bc3ab877d003a010c3cf831307e51e7e00e807920a201dc81380a900f64c74186880d06273924483816f03aa417a00ec07920a201ec83b801d0052005484683130732262a3abc44d0db6227c53c807b20ee01f484c86a1214202b405588a28db719bc3a68e2a889b113438883950db51c4653086711505010e5478a61011202b4054807d0052005403c8a4b0e22010c2f985bf024a27b422c8a0908864242388c07920a201f484e8f830ba628bc5108545090d1b6e33784ab015a02ac01389f90ea21bac2ffc2410ae3428432b906c889b29b452a8591138619fc53543fd8d8229ca116c71b0e3e2ffa0e3c6c10bb9044e2e3844d131e2dca088c02d0a92225c6dd85b081e312542f185b0812b01ec03e8874803f030404a400f801e1cbc39989e2801f044400f80f106d60d9c00781131c82003c00f80f106ce044408981c70f2a30f20e3c111001e007c078836701de044c80b83630ef2003c20c83e302220bc41e8801f063a03c41b3811305b603b43bb81971f9a01fc0a48795169e0ff464c411386c603b42bc811303771e5c3ca8c508223003c3bc8363083e007c078836b06ce0c740768e410ef20d8c20f87310e2e15e42bd81bb0eae0444116823b1e8a3cac79f86fb0f9e33c20ddc797182503c600f831d001e0d8c07687770e621de439787330eea1cd40e380f1083e336c6798cd30af203bc6758ac5032e15ec664843f0376013c2b88fdf1852115c01788331b7e11422b8c7790e5e107c664850f1a0106ee3ff8f0281e3007c18e872f0e6603c46b887330e5e15e46c0857b1a1e36646b6850f200e096c79f40f185b6071c00f831d001e0d8c07687770e1e1de439780ef01e2090c12c81470376303466d81971f9a1064178807f029232941e88b51106a326c1fec2a3161e05920ddc36301da09640a3825b04861ddc39887130e1e1de439987350af215ec2b786690376065c157804f106600bc22b8ff10e621cbc1fe8d310a7a381a1fec72f0a5e350c21f80b3212106ee3978af115d22b3c57b8675116103c600f831d01de03c40e3800f06c603b43bb87790376064460686db07f906ee78183630e5e15c4199811306de1fa43fa8dc50f2206ea2b8c72f07fa30fc652857087fb3cfc781857907fa15c409881ad1c5d15c61b181471d76093419c8f2287fb1cbc2ff8c52838f003c0768363003e071c2b887110db63f343cf831d1e060ff479981a305921de43bb8197018203c41fc89550e5e044c50f8a1d102e13ac3ee845d00da2d3471747dd8e5e28743988db30eee1c4c39987751a32164c21f860f1e6e229427f83f308a212bc6df80208f3f15c43bc800f01da1ddc1b181c70db6065c1fc870f0e2e090c45a83588e230d8c3978733022635c236dc0ed022630322b8c00f1f36101c78a422d8e1e1c5c9a8811b048e051a0e3c01f06ca1cbc61f85790f3e314a00fc72f0e6a007c5e385790e6a1cbc51141138e1e1c5c9a8811b049a051a088c70f0e2e4d4408d8255028d00de39887130e1e1cbc34d824f0cd9007e00f85790e5e1cd442f401f8e6a0442007c113006e003c3978733038e08b46cc80ef1602072468087dd0af6007a116c00f006e044c0e3831d0af605040968579045a15c40e48c388ae31cbc3998ffd0a1e3632116ce4f1e7e3b5412486db1ec1071e39a872f17e2071c3ce8bac838f1cbc39a8bf103aa1e6c5ea4113801e1cbc6194037801e1cbc01b8c3280bb072c4cc40378af600dc0078ff100ba050472380b306c61cc43978d431a623ff429781c904e608ec6648365176502ce2328fe880bb1cc4397873517be2ed45f8867f178a401a007c05d0e6a003c3cc8ba10e6a1cbc4c3401f86c604b400f405d801e0dac3ca805d0af6336202ec79506d6003c398805d19e21a04663405d8f2a0dac007873319a21e541b5800f0166017466c40b386d60d9c60c405d81da003c1b580ef02261e541b1870f0e2e4d445a182d301660172089c7770ef234ec47740b3838e2b0a00fc70f0e2e2aa41ae400f937a08b43bc803706c6105c1fc87310e1e1c5c0ea81d30392007c9a883e9016619bc6978113001e2ec45e080ef15c9044e3988d2f04762402059c19d0eee1c4439787330e2a017403c807d015a010c5f4405d8e1e1c5c1b1935100ba067401b80bb01662aa456c401f828200dc3bc8363082e08b44de81d30ae221f408987310e5e0fe456c869b1f36195400f8e4f27a21ef43d7879505cd007e27886f7196620543f3801e95b33ea480381411caa4f44a4e8cb290fb1cc4337800f17620d9c56c400f8e261c3c0078bc310f92b6669787cf18ad2aa6398872f0476)) (q (ReplayFast.packedGroup 6 0x20fe16b8e10867f13346764157867e21ac0ab47cf878e106a297c1a31e8d0dce1e183728a4f149c3e7852f1a8520d615986e90a02192a410c30718411ffe03687fe902f188c2cc439b819a13f41cd4815880206e2406c0cf101908f6187823d19bd203616594609017099c12686668fff13ec06488508f6738b414747ad898614a21cdc47907351d8e0d3811e8eaf1efc0334659849a10720efc1df045508a611493cd0cb11d365b281648e233e7c74746f98f5a2cd2372ccd3158a03bc5d641598b82056236dc7770e5e1ccc38a860f17d11a9e9ee9393282117fe02887310e6617fa352c055020d17fe2138ffe8be73d6c32b8ff48b373fc42328e468aef2e2458f81fd1895130629a8b170b3511ee0738160889b163c2be85ec88970064017845687db18640a6883e87af14d41eac7b306450f4e11d8272877b10cc0e3401d9d4e00721dbc0ef14310dd63cc87951349098e1dd8f34828b075420c41238d8a4bea00ec1450ffe0074091814507a629b44d48a4d0e210076091801d07a605141fc87ff06ea017c337826304360edc13a426387a61c44536414587a6048c189866f028a262c4c08b0712fe19d42c88970828b048c1c583d3003a017c13189a9028a26721c5c31312b617ba131c123071202ac09183f907a6009c120801d00be027c337827104e6084c17b4145815602a418983ed004e0904056807d00f601e4337838b04e2051410991e509561d3c4fc847b0bee1bac7d88263256e165c1de891a87a7048c33783d5071623b20a2c1451466254a0a2c14507a625aa1eac66f003a017c09183d506260f5c4ad812a87af25944c580ab013e17bc49886a713520f4c54182f705ba4a1a1eac31313160dd4182823b183a199c7a8827304e224c436486110c520b6c0fc8a79053a09e4352880a87730204260412382461b8a1cac38f015a02ac03e807700f601e472483c703923f5420f82f10bde022c4518518828b0f541eb894e824719bc0a280ab01520e541dc83f30896048c3a8844d134a16444ce86791321048e4d783b912da02ac05483f3015a009c091895309560f643a6874f08f609042fb89951226265a225c7930cde05141ca83b9089625321dcc0ab015201ec03c8eeb07ea31141dc444b872a19bc0a280ab01520fcc2258751089a2a242c88a710cf2274a225c98d0db625aa0c0c66f0301051605580a900f601e47808abd028a1c7c21144499cea44b20c6d0d7235a05c489d4043831a0a7200ec0430cde26cc00e43bd92f209e45144263a4fa195c925401d803a0ef42f9809514f224c422589a90892098c536801d012a29e41de8043015a01ec03c8c6b1aee2a3c36a928905ba2a0a225c01d077a17cc498809514f2010c03c8a470893262c13c826314da007404a8a79015a02ac03d86e508922a0a1dec2630086007404a80ad015601ec03c866f077a3c0452382f114f229b44c586e5150624c413c84498d9649f21dec263008600741dbc66f136629b404a8a79015a02ac04f8077004a005403d80790dca0bdc54185810d863f741db82170cf21b2c4a3898b058217644e7877f079a1124225842f120e041c5048a2f01de053489c43b780f601e418683b6857f05c486c42638086007412ec66f0c42290a021c01d0cde010c13186211fba15dc15f8621012a02b405580a900f601e412e83bc8aef18842bb8fdd0bdd15de3108fdd057f02ac04f82f684c7027c055857700860bdc337801d008615dc131807b00f205142f7840d057e4c722bbc01d0d86010c1318095015602a403b807b00f219bc4968fdd0e520edc1f685ff0df22672131c07700f601e433785770b021b0c4968fdd04c61ca438d83b70ead15de13180ab013e19bc2bb82f68eaf12ac05580a907da25944d4894713161b6e1b283d3251515de03d80790db610342f7931d188a1b8a021c0ab015201ec03c866f008615dc211871f157a1b8e541878f151d15de05580a907e90efe7799108876b3ba47d342bf8bfe1c7c55e8a6c84bb108c38f8dd080870074337825d0dc61d5c15f804313150afe15f89a912ca025403b807b00f20c4c1da83bf0aee251c3be893106ca3bdc122907520460a5483f47578bfe29b2371c01d04ba0afc3ab86e30bfe26723abc01d04ba025437186f90bff02ac00e8095015a1bac01385fe8df302ac05686eb14d629c44ae8a670d9a0f5c84746e3812a02b405586e71255010e03d807920ee010c828425d8dc61be412e879312d61d5c2f989348eaf0f4c04a8a7d00ee01ec13c92e721ee49a441e8299104248ac52b821b129909762f986f90cde0974486898905ba09744a78123160e24dc1b283950156009c255897b0e9a090237cc66f04ba0afc37c896c84bb01ec03c83b9076a1c7c394877d0956097432646f9857e02544d089530be6243c13c89a5146601ec37c9268857f01dc03d83bd0bde1b0c1e282be8dc7051409545f380ee01ec73e4145871e1b6a00ec01d0be60512353c0ab01521a9a0a2c14514c201b44e7867f15051a9e2f783ec8cb71c7c37145778cce01ec03c83b90cb6327a23dc07d00f21c743ab86a6828b02b4054807d00f2051438e874f08f615dc2fa87578b7616da23dc14500fa1c7403c84870156009c3a6824100f602a438f842313f21d8c36d858f0156027c00a80270cde203423d877d0d8a0bdc40a826c88f7) (q (ReplayFast.packedGroup 6 0x20415141518b1e05425f7c595094d2fb61e680910d8a0b0a5f5c8730ce2184c7344be9866e0cd48c04b5596aa496a5f1c6130ce218ea5ecc6690a452f461c782f517a11f4e3e992d097ab0f0c20f4bd183a6107a5e6c24907fd1ece16787b2947f02e41fb47d38fa6427a4fdccaf0f2a32b2224c71b0b7105b60b68448831b28fc70189fb1c3105b60c6817302da431a176c4af05d92f263bc841e978b020485c4bc382aa022c9aa4bc1852643aa5dcc6c11ded260e51080ef13052ed65da8cc70f2a33225dac7990f3a350a5d9d123259212dc95d4bab97561e3c5d8cea715052eae7538a8e86eb4834887816f23bd04ae1ba812a974b33cc3ce8e068e731cf439c407380e601bc03a90fc8abf4bac2af4b939c161e3c7034b8f8b1a26625c4c78d0f2a35a22a5c54b0a9200c2278c4f109da4b3228bc4f10dee145a06cc0d902192e1e1e2841e9703188c5bfc3db13a12dce2ef86a50b312aae34a89b289b7136c555427d9bc636c42e98e0883c3078413e4b6988e619425b2c6030a49299e533860e86b312f49bf83588b0b01ec2c2447b83460eb423d4b63814602dc2964b578ba2173c68d4b558672466a5a7c0f902a92ace559878f1561206e959881b24a92d3631784a50a292d0e582878f16012cfe6e08b3d8f1e371259dce171c3e19c47054b3596de2de43388b68966716ec2f185b481e700f414a80d702e203ca073c155032e170478440af88f6039c05785bf022238ea591c3c904260cc258fc0cf0a5922de45b8a0093f328644fc44df89ca0ab426f4b1781221b144ff4b15a64615542334913842e244a587c06b04d5212e29c85cf109503ae18880ea83ef18c40fb4b07878a15f42bc899895ef1e746564933805a006c08343db8dbe0f6a1cfc14d0a6a24cc1cf4215841208540184af1a6421a92574c67f16012b96771934495b311ec9978160958f0524a3742b9849e07bc15c4ac597022ee46678365185d260e4c183228f671c7c38b87250e561eca072c0e50ec526364c685b681cf039c0b34a918b122a262c189cc8e731cfc39c8c4094ab2f5c3a58c72907f033441f4499933a2952071c31101c5044624c811094fb0f145634a7b89e22c8a2cfc76d0b3d008631a802093a7033c4e94a79819e2302222c5c7088909ee9e4827a81e316ec0784a75806a018a4abc4f912ad0f8628083e08e771d6c39d4a738b863af245dc6bb117529c60378da094db1a5458345e98a8a17a2176c3c505d9167e3b9859e94cf16ec59d473b8e721cea532cd131a3e174c68e40bf817e2aaa470cb8711c22f323d6c4f90f59268e20687808cd71c7433543a793464a7a0c2c185074d295604586c515c1221e4438bd10f362faa0e6c3c705ea073420f4985878e2612525c6211dc23cec3314a2f945e23d2521c0ed1d9928de3108b72946708ec4f741cf8d8a073a443c8870b1e2fb241fc4fd107d0d6e106835a945f39a44394a298d860f141788a36944726f423983b0944303bc2ac405188a2115c0289310943f376c0a68b02943b49d488982952509245648a8bab17e20da45c74915922a30641b58c6e922b0d941b38d00916f286448a86cd0da222dc5f14915943a245436a836718c5287645b8bea9433286470986d51c31286636686d11c1d28065c98d0493f3385c70f86cb1c3927a603793e293a713f429645eb8bd605624e8c64b095e0b44374455d80aa15723fbc6210fed273e17e832293931a5478049c384d626f61698240936b2cfc2c7879b1679267635e8ae0902f1aec40b49978a8a2cba4cac1fd112a207c673863c915f07f444a881f07e7403c31e43a5913e1c9c5ce434790d61992022c0450eea2674457899507e60f1c16b81ab132e140c4da8579074a228c1a38ab6936b0f1c0d582d71392057c1fb834786f22692022c99d115e0b5c0d58995132e0fcc1e3819728a6140c1a383f702be0eb42fb88890ea62a4402249af8cfe19f46a349a99a0e343421e8d48868f267445782d7035626544cb83f3078e065ca2983e3099622243aa8a910e5a0d1c4d2c2f5083d26863ad89cc933b0fcc0a8812111110fce16b81ab132a265c1f9815f0c02140c650499783263e3c50049958b82171430048af83560b5c28188a519ea01e44578f8f1c921704a2e499185fa2d5a4c7c3c316c526360b08167034a16c2020c07f052a3cb201fc035007e0104832498b805600bc6fb83fd08ad261e02a8890930b0dec72b4981a3ee436414b91fc92ff13cc67b497b832601340c8497984f2374a32cc65913dd25c606e816292db32e46e5437786ee4d32427c84f15d514f65d2896c8a4f1e3c6ac45238a4e14f429186810cf637ea291c53d0a46381a4b6c9d117a925ae2f2815892cb1af476e45238c6a14f4291495d805e0a1c14682d106790f2e1c483ca86b72c542dc40e387c6291c071837906b5256e1e48e3b065d25561e18bee878308ec1e04399a51e49cc1cc91e092a7173c6e1494f9b923a0c6ed494d87761062260c0ef09811a8e3988efc8cbf1a8c30c865e926f0f1c59949358c52188c34d49319e0229ec1278416925b1b14294492b819e4c1248dc76d28ea0fca489c6c30b31243e13c839c9203052457d48df91be0552477c9b5028d22d60d585f491631afc140864a913f127445e48978186024a43ec6c51b7d21ae394871b06b12146361821715cd) (ReplayFast.packedGroup 6 0x16fc088459f8ee2167a2a0c6251a5d0eae1d587b281cb0d4407244458a82111232fc37d1261162e36a865e86270c4c2c5404185b601024c5c0191315292e2328ff08f932c443e446a9837e1aa4549463b8872185c31d494b8d163b02175c6c10c99052e1c48c1d1646318c10982f1029607bc3d9826b026a1072147cd631716268211cc2c305820bac147422d8eb6308c345821b1dee1df468d8389090208b4198894b1dc208e45258ab507ee2ffc4e64a4b8d163b8411c894b133e51ac09c8a4a98973c741364c2395221e544d08579068a1d6c2c6878d1b9e1f5c4f18dc3182e38224c3ced30061208618387351122261c10c882091b70e2464c88da969f07245a74c1583a217147ab80dd1f1d300e47785cb180523be1e3838f039223ba601c1c9078e3d8c5e8809691b7308c01588da976b06ac63d42af855e32525d3c219020a25521a2c34513412e6e9918adc8ce7337c3398e0897170f141788cb895c70bec60143ed95c62d646f08dc707da377a15fcfa31f820afc8d743458b1a0d12588cb1106ce0da45d34b11982a0dac5c54ac38356106250fc47b03462486624832c8d0738cc0cb45e5838a1792320c7070c8119ee17d836701de0c821a2cdcf0cf61a0c1a28cde90531e34638475d943e330a1a2c9a10b060d1232dc88716222e6c4878bf283030604848845f21350f2e74b929e868b34ec4288d1d068a1d6c5da8795189634ec10d8345189634ec12e87970cb6349a1a2cc4b1a76086c1a2866f1a76312c3418ec11dee1b046fb87990eba24841e58ccd19f632245618081071212041468c7d04f243d21a2cc4b068a34ec10d83ca868b312c69d821b1a76312c3cb834504ba196e1c1865a868b1a0c12e8c5104360e0c1a2465b8cde0f0c3108481045a2ffc751866305de180655a83f6868b19bc77b86c11d824c846fb877b08661cfc1e186210eb612041958331045a1cac17c80ed00aa156464d886d026e198c32d8829044e23941e88601068a042409f4c4b9ac6373c62581f91a76188412e875b0cde1a0c473878d139a1d746388a6f104a1f446c693231b4315e46e14d8d886610ec0e38d689897373c69d866f1d823bdc36086831b1a19bc77b86c10efa3b04219825d0eb6239c3c689cd0eba31c417d832101da312c7ab4d8d8d062bc4644875b11ce1e345bd8d691606020407790b89b030bec1ea4b99816a0f9c5cc4d6d85fa0f526a0c5bb131934fe60880ef1c6d34ee3c68d3b1a661a0c7044d3b8cfa1a046a249f793ee2f72472c13911c934c63ad85929a5f111c0e3434984ea0d2413746598cb2051a696c149074509763ca825c9a3b1d6c4f14cdd8b8a4c9a12ec25d13421e3470a867b0b1a351212ec25d19b9346e10d8fce949b239c5268dcc9a330bc40a84d158d864c6a689c21d041a00c2687c23b1dc1292e77b877b0dc2292c30745e58bca183a0e1c1c3028d34361bd83eb02320d5a683c5cf1bd534162dd878099ef005c04b4cf5878e34b2677c97b012e3e3a2f5c5450bd506f60de841899db07d428c4137931a03742db40a3814604da29fc7330ed614fc3964ceb828604b41ae4ce780d209c266fc78d1c2933764d089af942e1a043ad858d135d334e1bc894d85ea10721a3c3e3129908fe1f4823f083a1d5416482cb068d0c461888f6c999f1e543cc8cf0942f1e5467740f18bc616c407886f5093e128c50b4cc987d602ea1eac53301de0f52663c1d7134932e61c78ea28ad714d42b583008ba329942e885d71a2932ce1e680910b96064a657c7911a4d26be3c689ae93cf373c3f649af9a6626bc6a246df88a210c225bc6dd0dbe02ea1b0c2fd04f212da0d0c1a106c101663998058896f120c29c814d13ce168225ac1990a2912ce25b8caf096a12cc8834cafa52a12e488544b7a21a4a9c25b929698972f447194c39a6aa3e3a4c8c1fd132106fe1e68c38815302a405a80b70346067462581bf09b23f52650c1a31a81193e299864e90730bd441c455f81820262003c0070abd161600385848a97001c2a54215800e085241fc007107d256e003895a9317001c4c541bf800e06fa212c0070849327e00393fc936f001c4db480d800e203241cc0071071162e003858a9847001c61145e9800e17a264dc0071dfd22a600388a89933001c71d4521800e1482635c0071be10ff600383fc8197001c0654aaf800e2aba452c0071149229e00388a68447001c11140bb800e02ea28ec0070a3900c6003803098c70c1c1c48c1c98bb073c4ce80208c9f184c3a3864e98af25a42da4c53800e1bd440681509897001c05b8ed9037d2a965528e9c93d71b144f54c458c323a625d7c629175d2ea61e385cb175130a61e282f118522c8a619c38307860bc41098c32988307543074c398d8a02441604c33964609d4617c135083d30a609c841e984f4b1c961859723d5026e04d8c89009e205a610cc21075e2e72610c6bd093a227c28c86291111307e5978fd90e4e307a408c1fd1021307e2df849d113e3e1c2da46d39a1e1b4c6984a41800e152c520803098331cb40ccc0070331236e00388da86b7001c1ad4b4f82b62d3a609c3af275d303616781e904be3ef2604c03903592ffe1c283c302892e563608a8496e31af4542c5c3172905461e38b70800f0544003879b0f222a12378c2790de12fe621f8613145d0a8630982a08547)))) (q (q (ReplayFast.packedGroup 6 0xf0c5e88b630712096c4648481066231ec472438996c60f0c20f841702721ac41bb8b1c86e74de403093dd068300ec876429d81420c1c01f808502de41420a5c0a12102414483b80f32065028680c9021111a406a039ca6d08a20fe4008836307860c645d38bd102960dc40498457105e20b43f48787005e10842148427001a4efc3fa87bb014201ca0b1d0ab21461a8483d407382960f0c5368121136612ac15987190e3e0cb409c813b11ca107c16489bd0512058c258834104a201cc2df829c86834de4179832f88ca448a039c07304a20a742ca85b70b62068c2fa84eb09163ec4837942320f10a762f6832f053a4272197c6790cfe377c3c88dfe84a3429c83e86a1215d02861b183c30142099c0a0841e814329b422882510ee216fc3378a6d174e115c014802f08a2052c1e18bd1012604841b187350ec210ac4108305015e0282128ca6d174e115c213842107862f4422884b1065e134c9828859082216b4128897f08050cbe5368ba708ae109c1e18bd108a2052c04984e50ede19bc214802d005200bc09083630e6a1d842158821060a02bc4c680a181420cc409c812711ca26f4197937927ba43ba197c3f9060e0454607829d0bda41540b7902a860f40dc82d888d208902865368ba708ae00a422880af0cde109c0a583c3024210cc1b181f9064e17b41838c0f1516028451f4307860e1b2c3cd83ec860f1e6c6bd85511bbd0be69bc93d121710bce96c92cb0d4249ea176c78f1ad50b066e08dd90bae387a0c3c187134a024a158d2af254e1a84937422b83ba209c11542a394fe349a14fc79b1b5d0a7648f894e843f36ac0e0c7911b85066e3cd8da682f31e3c63940118022163c4f380110336163c0e0829d0c42204c2c78bff07860e1475182db03aa2dc4076810502760fec5ca9009043e05e459e421f803e0e141e183410d86087c1588df709023ee416041798a66154c4398179053e12040fc878f1ad60a8c5be429f8aa621cc0bc878f1ad62df460d8081053d0a764f1829d1da2361214ec533167907061e183851d4607542fc89f905663f1c90881c1172a17ec082813b003e121c84541c18a461a6c959419b8b1e2ffc1e883c3070a3a8c0ea8d4316022a0c6e08d9916e214cc07680fb020a04ec2a983fb10e621b43dc817911ba50cc70f87430382066c703829d0d922ad44068fcb0f16183c2eb85bb1bb10a76541842507860e147518e1f05b607541588b7905da283c1a381f9053a3302176cb7918de243c1c48cc085630e141e183410d86087c19782f30d46114c21384db1bee1204176419b887e066c6ad82f903f235720e0c9f905664a92008c0110b25066e30a8a6282c7134c268885880230e141e18011141e0dcc2d389b280230e14158801111da1a24337819b0f36058a0cdcc0f1599004615880111475058e3c78aea80230acc1588385078600440e088e5131e105c3588331025a3814121853703362d1463f401185660ac41c283c30de21db4358830709020f9c07d81390276107c1528b6b156e058c12d8011168a4844845835f22251bc61c283c30de2224c0cd892f168a4ac4957850f1592174c5684b458d9650b2497cb1f125e107a0cdcadd03362aee2e98b02856304841584a8b9a4e35fc2a88de2929f36ac6fa85d7129d254e3cd8a7e923f3a0c4a9894e890f444c0dc80351cb90ac615882b3090d169e09c936c890f0e1448f92a486eb1e3c69442b1870a0f0c1ba876d0d620c1c24080fb027204ec472841f07ce0a9455b816304b61e6c008c3c314fe29b420f82b30022169c42c82b10d8e131c59140118b56121c008827d0cea28763c88e14890f24ac1e54375870a0f0c1ba848711260f0c1c282b317a214b494f850f0a764a921bac6f1070a0f0c50e871f0ec2357419681390276239420f8a1f11262c7c5b592a306ea0f2c6a285d31a2d28761c284ab14da0acc1c283c3174e0e2c61488db005e0a3450e88e51e1d28761c28c2914fe2e9c1e18bd101261bc450f88930a5a287494f4a7f8f22351250ec385185219bc6098413143a28fc5f087910a66370a51fc7911c1128765a38d9b123a2872449c0b928811bc61c283c305fe121e4728417065a0cc438f8a7e85ff06ac51f88b483372ac456e8af515762b5417f819a87db0cb4198872b05f21ca40fc8487086210cc378855107da329a2a8cbe10aa2367a378cb451af21bc464640a19d6a224c44080a115162f82050cd6f192202846ba4c139e620dd2607caef15ba305c56a4b719d3e0cc450f8b6b0e212c8e1e592a2962b2c5433f86791bf12c7651f852c8e970e14090858f0cde15f41e18139083e096c48588c905f22c546348dbd1c1a38046c9874b0c2610fc299900a962b1e6c6d48d7d1bce2fe46f04315887e0c5447a4a279a4a1e6c69e495b9bda1e4470d487d944e2f8a2c0c6790a1610ec58a43c98ed62c72197c3c9065e160410f83410656041443e492186d6303a479c07b00ee0b02197c21f0d8a0cbc47987291a0523ce10f8581065e256c39488f28a6f14dc4904b1d8d861cc47734b1b8ed63b9a1c4c38904361202588d08721161a8483a4a938b1a373a172c2e50f7921f62238c988d571aac64d887c94ab2c6c9a28b1c858f0b1c12045e58b7617924c5c5cb18b924c639e8a548a83009c4c543fd8a820ff23d9c76916e11b560d18c128223) (ReplayFast.packedGroup 6 0xe7c68f408580220f0c5d3825b045a0924042838b11b618bc016821317a2024c1c18417015e1d6c751866f0416086c09c838d0d621cac23d865302c6114410888bc82c70f0c1c184170416084c329802d0ec60044317821b03f20fe418c8431094a126c0b182a30f1e0a920b1c3a70296058c102833920750bce41a865085a30b4414342bd85624c0441a862f26290ac6328851900fa0662116c3c3070e107a10cc38709561c7c485405580aa115a0b8c385078605c420c420789b600d41979124826b052c10c83390aa1041641687e9277e1fd420140f3870a0f0c1b984ab02761c7c1c640118022163c08240118b2604d41c1801111da29b4079414b829641b209ac011026a163c3eb4135878604d41c183310022164c536874b144d04d600883c304b60e0c75188be820b00443eb40f3944e2c544ad401f91262d8c45c852c8023004400f838507860a741c2875b07860964039401f870a00441e1813512162324184801f045a09d413882ef048101ce7518592803f00443ad849f002201cc31a8385078604d4198810512161c9424088c9063234c47518bff172a0b2407283ab08f6007c538824f05e603ca102c36d057a20b481c8849208d03ce2fc83f907ee0c1444985e5091e081407987e716220ce415e9076840b0814158862d09e24faa102c34106da081c19c8389007207747828204871345fc8bb86a122f5081e912803900c21edc3dd870d0ece081c0dc898086831fa43c387f50f7606e424342f385923b641fb4135843604d2128c1d5134108661b687870f7608648ce8f77234d08663c387bb0fd21fd441693bf0372313c90a8f77237104d6008875b101e084c10c8011045a0d1403981b7070a1d6c1e183f90e6a0c642c985f91d462ffc5b581711ac20c9c07d813508a222441088a850b86134c3078fcb0eb216ac199836d0fd21e1c3fa87bb04a104d61e1875b0b2608b41a280730e6a04d46e74129825214843634135836e0acc0c081290d8e131c17940738eb608b434d401187f200441b183c306820cc409d83c307f200441b18341119201cc240890b061204d413a827105de09042c987290e3e2ffc4498dd08683086c1fc801106c60f0c10c820b04260d047518bff03aa096412181711ac20c9c1fc801103aa17e418c83710fd21fd409a80730712148c4fc82b30372488a1c4c3c307f200441b181d517fe05c407d8ea305de04d41c4862b0cce3d44a358ab5060a3f2c5334389a62a4f5c333425184a24de40dc90e4868301cc2c9413587860fe40088363071223244858309066201cc1a0868b09162f5409a83ec89172e9c1e1836312160c2419882ef05ea099c12782f10512024c09c83f906320dc43c387bb0fd21fd41b1890b09020f0c2c985f917fe287c072841109b64de401c90c721ce43a403290be86830f0c039834107f200441c480730915127e0ea89cc8917093c34d83c306c6232448587290e3e12042c98bff060a19b21c4c07304b60dde1e183419972164a195cb790f362d82108c9b7084e084422b431389b600d401c8340860b0b5c30042f98ba229945ab8d28854b34446998d0b138a347a0c3c78f0f3634a20b8c32d01ca051a0b1c3711cbe0be20a5d26108c24972042c3050ea233aa039c3f900220d8c1e1808509561c7c195832d00e6096461740f38f3e41ba050c273137a105a039c3c307f200441b18085186612ac38f832b04320cb40c3820b0e361c74780838b14da01cc0908bd10272236c09388e5137a0fe418c801106e21e1c3dd806707f20c640088371105a4f34417800d07860d8c1958d61083e0cb415980a1054a2e64189897109d6165424f842108621144258848b1f6241bca06907881430fe418c83710fd21fd441693bf05660d8c1e18a1f01420c1c2088a7f036614ec0b79058810b0fe4008836306e60fe40088363010a02be2c78388810b01cc1fc8011010a0fe418c83710f0e1eec0334085815e048403982b307f200441b183c306320dc43f487f5010a242c4648331061204e409388e5137a11ec28840858fd2206441693bf174e0f0c5e883631852024c1fc831904b6092420f8417027204b46b086b1143e0284079814b010a12e48484085807a20dc3d2882f0dae02140b8905914f64122057c3c307f200441b1837714da115c014802f08a2048403982b306320dc441b87e90f4a1fd40b1890b1192120419883ed015e04e4093824f0a23254c208416387860d8c1bb8c2914da115c21384510962096c20f8417027230340b184f10a2101ce2c78072830306043e945a78672416a2a8d19d0a6f11848d344db86e21e1c35a4487a6f24382208c371105a4efc201c1b9060d0fb64e1841684f709ec20b437780aa015c198414ba05e3c4481840f3a106414c83d80f3206901ce03983f900220d8c1e18319174e2f441b8882f105a1fa43c386d7277e1fd43dd814b136612ac619838b0e3a1c7c38d809311b60cb409c813b11ca107c164837716c6327c218437790064de41bb846108ca447a1bbd12908c644720a5c36302960dce1e18261053b04ec198414b87862f445d3836307f230a404983890296096c127890b066204e409388e508f60dcc0508307053a06e40d9850902de414a0a5cba707862f441b18c290126048418c841f082e04e409686b1065a0ddc17c937f143e0c244de814a8713)) (q (ReplayFast.packedGroup 6 0x10a43988df7264202d43c6816719122bc40ea80bd876a3e4a05ac30d07763ae452380b5017910a61168af101621cc415283bb0852012c1a6c1d5069910a69908df708a6326c2148d40869b0de4135834d028d126e0ea8fb687930e2c1354135826a2682182c3c7163504d62c18134843301ac05d41358d761da43988cdd102e02c409a82f1017f0de41e282c3017e107a09ac6bb0ed21cc466e8623102e0254058869715ce0de499083051bee0de41c5813504360864177804b04d50c1675c8a47068e071405e40b1845a02c415ac2b506ce23a2058c0b1056b1e5441440b18eb6273424d85c50e6202c436182b50792358c756931b1d72002418284a585e20b821e4c0b1196e126a15ac2b50163160c24d83c91ac60744218873f0ebe2334441833b0b8a02c43ca8d63078e1d6c68e878d0fae2e242548dda816310c4116873f0ebe0f2424d8d63078e074425280b10b8a23343ca883b0cb620ec40f8e7901da06440a48cfd28de2bec70d827916f50f2635d849b0e621da466e8d62836b376c0da8d9a856b126c1e683c88163022c0e885c5078e057c7ea897b056a02c40a844a99bfa290c9a244a583a20f1c3988cdd054a1c8475685990012167c9b08e32893f03bc75789430ebd126e4d0858d091e08b43ca878d1b3635a45818c7117e6351421d867a891f1d6c544448b8b9a4d3a243c78d0ebe31c41b38bf2890334a42858d5883771e5c3ca81bb06ce2f4a23dc49d12ca16fc45889d10a0602dc62b44778ff64de210cd3211bee114c2a5821888eb12744b289d10626068627e84de827f04cc09f41538342054a218c66f0dc20d12210c76918310cc6a2a833083c34df4a0e81e0882318a433642af809e0aba201c2a325350f6e23f88748757172c58b432d8e8e0cb21c6c44f0b3104de09b84a91d8e02dc62485b285470a8c3694135843602e409a438b846608dc10d4207840e359a1c4cfaf1f5642e21c3c5030c1d0e0e58780ba86e3140c4e840b5816a0a241b8437792d602ea1b9c3b107ea0dc61d881a326390db628185f6868318a41ed8dd70c9506360c6864286631dfc3be84e909ce2d8c0648c9e865f281c273432d8c2619743d5863c8297052c48e8926864f51ac23e4313814a029c374430b808e3da20a5cd9b120a365a039c3a700e6052a183c58f11a50be66cc86cd1b3903ee07d827485470be41838d88831b356c0c6422d845a0a8c184c58f1b990b1e13a82c704e10b4635e88bd05a212ba183c43b087e357a17cc43d087e352a143c287167508161028d90831f1da40c742a58ed63412151c8d3045b00442c6822c853b259c1d48272850f19cc33b867d1bfd08b600885911399086e14382f2843312946a042138ed20acc170825b04b206da108c9cd0d323c02105c47708ea09ca103c4431b3108163c88d7a830313fc28a4011830215e400841b98d42444a0c0c9cd0afa00420bcc597214d04d676489d0820300b422b401182020e0c09a801107860cc412c829a8203040400840a9835602a209ac135002105c620f883f082d04d60e4810102e100465488010820b3b640b140fb8cc209aa079c17918dd01ce19c919d0a6e40ea008c3c307060044039829c815f0bc420f4073802209641c183c301e601ca042d2530cae4a92008c085141e35741848383078600441bb812107d900465d38085141e0e2c6ae8c9906120c2c39483830902004417a82f11e3604d408280af04e208644f385930f662ffc1088ed9030102be0088ba7010a35741858309070612041788f1b026a02bc34d82f501261ca44aa8a0f0272049c2c98bff08f603ea09ac817193621d207dc2f11e3629c43d985f9049e0e0c1fc83190d16279c0828c7b1db206ac0a583a7026a417c84e820503720ce43f888c7207d02be0428955024e04e412782f1174e0bd40498383090235741848f1b141e0e2c64c830b0e521cac0088319015e0484536858f131e11ec07d81050862128442a410588a2326c45e40fb8eb603b41fc833d0a2a2d34228847f094222d407d89b50d5e0be44dd803f020a136c83683392081041691c829724e103ee0a583a706260dc482f909d040a04142fe8339207d021610583830786021407d8ea3040e164a108c62f05a626f405d84b70942198c19e871d0dbd081e78081210141058e29484fd193e02b425a40fb8436058c12182f5010a082c5d380110b26203c3d9817108a203ec1938127040e0e2c4f383f90422148c0c08b6b16ca182476c8a4112e2427c90e91f1111e4492108c1810a5213f4333420785de090c17a8ba707060f0c686835d0cd6297c38d87dd11b602ec250843082c70bd4042821b174e0e0c008869d07860fe418c875b1e0204842c784ab07161c7438f871b11b60cb421080ed11ca081c0b1843108a212c435e833d13ea274445282f909d6084c033822c82c70f440b142078022163c1e18ba7010a3c041c588db05460e0c255871f065a049c4728139084200b438d81210eb6090c5b582f504361a741fc83190302114410884b10d7a0cf44fa88bd13a22c8c45286d509d6081c1b8882f105a1fa400693bf0fea12341838411214a17f485142a38a4a274c19e408587060f0c12d8ea3010a164a116d0a5211212341b887a110b5084e3da87bb0fca1e1c24683712551058e23f84a509420be435788a905461e3c6438ad11a22) (q (ReplayFast.packedGroup 6 0x2732254c3c7039202321bac65b0b0a12a43cd83750c6f1e3c6f544a98b0a234c254865b139a29f41f1822d0c6e37a46d58bd31a4e32b430985330e8e10fc73046378b0a234c32d89cd1e0219bc31b8a1c8b0b2a444ea45158f22366a254c8d3152208b432d89d50b263c04337865d0a2a16141bac37509521e3c6d7451596be36ac5e985151a4d19763cd865d0c6f29fc21f86368cbb2db46db8d370a2a2f92196c1fd0659196e4698121139918de3cd87910c6d196602788968c6f184c6a28a2f1b8516166918bcf1b4e2d6c28ac1fd0629122e299848a834b18a428a40a3965e259444f8b9d014606942c243d38d220f4a317c6bd165e12740dd462b8476297a094c22d025118063ca85ab93c62c0c6e18d6d1985162e02982248a2b1d5411d8691096e19921ffc49719d904a6147825d091e26842c685790f1a1d6c47383f10eb607f43ca89e313ce0c546e140f1878e3a8c1778cc70176171449b876b01e2178c38a871d0e4e1bd425a851b09f204a40a98515097a194c0f483ff04e1121e2c6852115824c3a10ac75504760c44456821506b90dc6392871702450db600a802908ae2e8a19ec04b08ad0c2e0c08d62854b16340cc41bb86e212ba0ccc99f030308b40ac41638b82353c185415982b21a0454989a082b310bc2d5836302b234640dd4159885e06ec2e283c702b216ac1b181530af2163449b8151059239240e48cc711de094407c80ff034620e455b86090042058c0cc86f5114a06020acc1590b0606ea0acc1bb0b560d8c21789371c9207442e583c7011a15e40ac80210c560f9c1528199067a0db425a4159837616ac1b1842f0af21ce42c68dcf02a224dc0e885cb078e182465080a901da05643ca8487119a0cec300858a8c57056c07c819082b331ec97c81ab02b1189e2e583c704063e3c07c8f08837706ec2d54609a75a1062300c33b06ce265452a45fb8b96137466545f58b960f1c08180b5032213747a581e48bcb00ec0d645d98e32244219ec33d19ca0a14018408d81fe02322d5c75b139a2e2c47485ab119a22bc1f845ab8f1a1d7c39f85ab16511746178829b878e0e3c14d45b78602290c0b240b184a202c49aa45ad8eb608b4500442f845a0ad42d642a58d7a0eec0ea82a508321c5421745ad8b6e16b433e878d0f2e37d22dcc1fd1b0116de2d68681152516b6116875b139a160c05e45ab83fa18da2c5cbcb16322eea2afc2fd15c515467a18a6e879f2c1c1e744378886155a1b4c36906ce24821b4cba106d22e121a6cd63069a26821aec23b0b150d3605f858d142e0d742c18551069a2e2c21b434d9716157c1a64437817e11443c6879517120fc458189a9086d162e0368fea886f07f404090ec869b2e2c7f384370699075e0eb8cd28aa30d7450788e886bb02fc4d7858306b914de036853686bb08b41ae80bf0aa20d7429d836717161e5461b8c2d15622c9422180ef03fa28ac4d545518f2a27da29dc22d11d10d7605f855106ba1e5429d435d817e15445c587950f1a366c6b48b0316f6110c1ae4551845a21743ca8abf17762a945db453b9b0e127c5774537819214a2288c22d01790d6e00c835a88531aec21444938ac224c20dbc769123602dc3b683ef047635dc249824d049e06dc1a287191d2612ac4fc8ff689e30e3c60144db8b5a2b6225ace4918a512a633f8bf886170c2c520442f9842307a1adc02706b510a605c8b808573092415c440d8e82162a06ec19701ba3c221bbce490b8a03c41bb437b86f60d1a1c2c3851d450d861bd81d5068d0d760778f248697110c321430b80f201f42da41378a72004a05fc0bf1ac504d61e3837b053504762c689a0817f26842c680238eb6008c4e640b58b9233d2011c583004502c667b80be804702d417880b101c61d6c0118135016a02c417a82ef139a0de40e88e49126e0d1c1f580bb04a204dc2f386f509f217a408e8f08826f0de40e88347026d09460e885c5078e33ba09bc73b0eb61e343ca8a4d0fae278c4f38b891c2a370c661843b0695037e06f8b7281c71d543458d0e817b1e343ad830a8047123c05a82f1134202c405a835d01c6075420683eb026a094421485bb0046093412785b906c231242174023826a094411684290b7602d41ae80e30162008c05e8933024e19ac09b402384ce04c401185b888531d6c3ca878d0fae278c4f38b891bb61d7459540bd816a094407181d50abe051c55080bc881b10643be85990bb2093c435435d9342075405a80e3045a2bc412880b10852103432c8aa1016a08b42af835c885302c4071822d264202d4128855f08320fac0b0835c86c309c4346814686bb2bc405ec78d01790c2e3ca88e713c6127c581425181620de4128834684f71dcc13d40b5891e02d20a9c13b061502d605a89a081c70de405840b5816210a405a40bf83a2171460a8c38816b02c425480bf026a02c439885d90b321ca438d8627016a038c1e282bb03de3a844fe40e38e6202c409a80bf0bb21664394871b0c4e02d407185790eb61e543c68a4d0fae0fc45c48b031986376c1b08dc281c702c41bc80bf0bb21cc409a85990e521c6c31380b50c4a1c9c2dd842f026e2a841ae8255069902d61dd83e301c602d4152815304a6105a05fc0b1017e10a61e38452817f02c421486c3017d10a6058842909531df4229c37b1d4510a611680b1026a) (ReplayFast.packedGroup 6 0x17e41bc822d0cb60fe417a8839193e160c25184ff092e128428086f5275e15e42c680990db60e2c06c86231a56300412d821a81b3009422880d905460e6612e80bc81b3009419991d9240e03648c6438b804a1da41aa8117024e2ebc2a6871110fe188c0ebc523017a2d0a08cc3790cb6075c605814503aa126c3be877f05de0e641c5811910720e1c6768213993e084a1c3c80d070d0e66116802500f2009c03d801500ee01f400e80950c960894435824f07320f74486438b86f2196c4f78f5f14660e2a32dc3bb07c60de40a28211139907a645d81e88c374e142f8418793ce16ac2c781868c0309e42edc961060116ae4f38d450b1e32ba2c0c6951579156e17d89828a97188434582eb017d0a2e045828a8a37421c84485972095138601287c888f74854231905e83d307a4116822488eb16fc35e847b08e910a643a84291bad12fe0fe84be89031cc424044bf845a2e421d6c3ad062d12461d68ce0890f131462c4101802e0402240c6c125e1114e34d8523241d0ede27b92a086eb13f437443099e2e312a095c6bb06e90496178821717d904467cb8b42815700ac00b8224811b221ca1a8cbb0f1e32fa012c22d004a02340928110811b00940888309155604aa012c0ab02220094090808d1ca62982055c0250222025469580ad01561b9a012c111090e02542408e4903aa114c2c18ea7004a005408380ad01561bac03b8079128e2a3c5048a19076e241a243c481171604442298015004e023411289230b1a1a6c00e807700f649ec8928297248d12064e68453822202b404f807d00ee00a400a808d0ea2163c4e488090b1228e44df845714b614b428784e117662782088c22d0221113e1e88008884b1cc40b44221841e00c411083fc86d71e3c240411186d6163c08883a5971637321b5c9cd1556044404683090b1e2e2c186c30d199e25021a3c23b0cd90c6e27e89d0861b0dac703421389fe183a088c1111ac60e92088c30d0af21094186836303aa0d1c1d2825d01c604440a88937039a06941778213017e02c410e820d0a960dda109c83905de0f1c39886c102d2148497b82130dea193427f824f04ce002a088c30d074a0d8c2128111017e07e40ea83470b061d6c526878d0c010446186842506c6038c08883a50b0607541a3873b0eb629343c6879513c616ac3eb8b031c2a370c29988f906363112212c08d142e0e921e9c3b516850f060498017009e0ff210dc6230436205a1d2c3a507822aac6e643c1811a0e945d2858f06190e96186857907490bb61768d66874b0e942c6830c874b0c341fc83330b1e07541b7837b105e00341d2873101c6160c1e983c108231da435d8cdc87a7163c2c180e303aa0dec1e984111a862de46e08bf11602387c7098d671b3233043a1843b1d860bf47e8869310e6175c2ed86190c361f0c24884be88231e3c6a38dc51c2e36742c08d6a87a7163c0ea837b02220f064fc83c113f2387c6a38bf51b8a385c6ce8cc51c3a156c33c853305fa186445043c18ff21e3c5bc8dc117e2384c70c8d991982186413c853305fa399436741118d82170c0ea837b0c4606f423a838b1a1a04421d2c30d0b1e02345c9436b97ba0dac67843758c460bca197c38b0cd50cb63e58978861b0c344e641698b9605a210dcdf704350c9e6f1850b1a410c56223844f18d50c360468aab05050c260468282847f326c272423d865e149210cccc50f1e330210ac79116b902be1e280ae8343029c24b81a119d9084618683e30776197a0fbc77d083d07b62098f53107106f635e80a7092e146c26f41a5878e0fac0de41298ed20c3c11981ed1c5a07da07bc43f17c502360468077004a00540138079045a04a431a81a501ee163c7248b8b03aa241c7ce82251dae05b207bc08d00f20694523822d042208542c8857d01ee1e6c3c78a50842b04a40468a83011a04a45fd4211811a0694094812111890696469858f02560232092c58f025503de4a28a4514d6286c4e589890c260bf44258a2d024a281421f8692811b08442bc836302522a441088215011a2e2c2c7858d025208b407b86350a46239c4f3832703fa196c18a8ce281ef18d42918d9d1b1e3664368832c811b15e43aa823b0622343431a81a503aa0dec2c789e3011a19bc11f80f7014e086428d85c30c1e140c33342198cde07545c5822d0c6a114415180f102c20c2404c83890bbe339c08340f790723d3405d408d8b1e18d411d8d0d034a1d541ba808d0e0a03dc3f68be10fad04462e181d5107217dc24d860f07d2148207bc3d3082217dc53984b6811b07541bd823b1a1a1d54188808d02c22e2c116876b02220f0441c821908a6126c5e480f70efa0fa41d284870dce08f4419408d83aa054449b83c7011a0bbc41c84250a420f4c37a8fcb0cd90dd63aa823b0622343431a81a50b1e07541bd8b8b045a0a8c078816106ea08641e0870507a6239c4f387d7182e3fcc71043d38c521b7433643c18b76178c51e8b328433343441c849b04d60fa410c43758c6a0a8c22881f90bbe294c1c489e7062a2b7a078cb8b039a03c4058432d9b1e2ef45a4832d1ae10c9e5a08b5117f22dba184cae9159d08d65f8867117cd0856184821191a608441ba41a580da08b43aa823b042a0f4c1ae86911a1a0bd417781a5046a0f0461283268cb7351c6e28e170cea0c521bac3750afa))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c776822f07f60cd44a840db8e4a1c643b684a505c2246c1f781b704ca20aa068c6c30e620f342e5809101a2048c97e83710bb21c842cf8217012903462e583cd0e62063c06880db0122172c1e686c3042e1a54479820f044208e407c8a0281b7049402e40d1888e189448940bd8e62104205ac27707b61682058ce170f1e384a04ac7310b321dbc396408d85660b5423982f280db00945c14059804a0da45e38c3f06ca336a022c23517bd008e01289f71c0d00060e4838f000248240e483c7071e10640d580250046099c127825b00020bc406d905f23fe47e48ba8339119d008e02282ef05ea0e3c0e4806d08ba02540008023078e016490d846520bd01160e480012439008e17a838f02690006177838f039202f40008267049a008c046850301e2011443788390ea624dc38e80e10bd902361c781c900020f1c02cc41905de01b417a838f0392117403482670046096417880bd1016023405b80b1016a03441fe9357078e04ec10185cb00b223c4226852302063fc43c0410388ba148c3ba86bd13164b6450b89f880b302dc9ab82f505de4d5426583770bd2224c4d985930bf60162068c3c703920bbc178838f017a01b422e806904ce0964405808d016e0bd405880b502b6057406886c10832224c22680250a464a8a068c3c705de0bc41c780bd00da1174034826704b2202c04680b705ea072412680b1016a056c068841881b33fbc5f48b5481a3172c1e385d9062231ea05ac13b03920f1c0a980470ef61dc43bb85c90b8a16947b38419092202d4015802d02b603a467686330e5a15b42f640b581ce2f0c1d78518816307241e3813b11bd02361c781c90162008e09d8a1280030bd40e48eb702320e3c17782f5039201b422e809500022c8c12d83a7017a0bc4952808d1c6602d4011408d800201b41c782ef05ea072422e80951646093c92992a5006e3adc06883e306660e9c219825b07960fec0d583d1017a0f1c178822d0b96063c4d18f1d09ba17d410181930c4e03b403c814909960ddc2f485930d1e052c2ac88730f8211ac467862d01190346000806d071e0bbc17a81c908ba0254591825b07f60e9c75b81ab017a0f1c0b582f1045a0e5406d8839114a051c27592a5006e03e408180230b9605a44d1855d09ba00bc884819300de0eb421587610ada164c2fc88568047114434a864715ce008c2c389f880033adc0d582f1004a036c17a82ef071e0724036845d012a05ac17883f9028e03640b781ad000200e401a803b171a0ce40c5846503ae0344121926483af096c12792248317448c7f492bb031610120b7c3f902d602f417a8eb7004a0e5445281b30fe2428427a909881b340ec0b591a7181211948bc825b235503460d987f50f4611949ee9246812b13ec04a8937163d01b60e4838f078e0bd4177806d083202560d588a71c920252036c1c901a203640c3806d20bd0366068838f01b2421406c81c9071e01b42d5816f1cb60116242804482df099c1c7929f25461bbc95241358392396c08cc8a500ee0112078c8891cb503660c38025072a0364068816b07f203c40d9806d0231036e2b780da82331fc428184f5214103c60e4838f01630f1c05840d981a202f40c3806d213103460b583f900ce1eec3b381b3071e072406880d900be0bc49048025030e15ec06dc11f01b6005c27840d983920e3c02f8147017a05ac03387b70dae0364078817f2432438467f921a81e303c41e381c9032617042e281870af617b2078c0d91d6e0bc41c7805f0392051c07f82f5012e062c03387b5277e45d4002805f1e2a46dc90489a3111a061c26e91ff049e11f206cc0670f761d9c0b5945881a307241c783c7158502f60e4838f078e01f427f80b1958620e204fcc6f02b2316a04ac079015a2abc295406b90720e0a027c11907d20de4116865b0b1e2e2c0ea804f004e005403e8e49012a0894035809f19da1af41a686e2813f0254056809f00fa01dc014801500f6009498088a306ba1af422a8529069a12cc4f6406b815a01f403d81f7114633b2027c1d5171604641f583e906f2196c02780b103ee394467680bd0c1e140c452806b11461ba46eb80fa817b33b427e80bb00d60c4c1a080fa8163013c2c7811907d60fa41bc822d0cb600942c180b1101a148428e858701e202f43aa8629068d02f622885230d3602f420140b186f204642c183eb10720bd402781d51716163c1f4822d0cb600940588ced096e140c1c384b50b1a170c2dd8099275e034429184530d36075c8f0816f22210346214821a81630de408c858307d60bd402781d51716163c2fc822d0cb60fe4012877b0d761af40f6858d0162114404c93af096603640988127074e1c449708d08809f075408c83eb07d20de4027877b0efa07dc66382131071013e0ea811907d60fa41bc838b1ca22f24197835106aa0d4c08b811b026a183c09884ff0bee16a413580bb0842013c0684135865e04641aa83eb071616340ea837917921da41a88861022e0d4c09a865b154208b45c5858f07d2009427c85210c1614dc63284a704d619bc49a853f0bbe02f41e9432f82320fac1c5858d03aa0de4728813517160fa4116865b07ba13e42908c9f00d6051c2c18b65189224cc25385b30e4e4bbc19743dd8c1e15e427f85f70176127403580d11fce051a1c5c1d51716163c08c83eb07d2) (ReplayFast.packedGroup 6 0x172c41d83c709023d5c0e884cd089e16da068c5c301a2062a1f1c78d19250f763ad89cd0af21e5412e8025165a1d7a06fc73101bd06261cb818880df01bc9f443db80de4dda1ebc06f14290f4e037943a879701bc9c3439780de1ada1c9c06f28350dd603793ea86270c4c159837509fa1eb45bf40b5a86622040a680b515f507c6120847303e2108a1aec0ef07ad0b063458c0085331d8c0a342958f2207a2111c78f03d1083e0fe8e8514ad07ae116858f136107a67558ddd0b1e25b20c9c193052e0a647b741939e4e0a5479540419e5a010414b923082ef07a457941758b1e0d7207ec30d087e01b207bc17519821bd40e883c70b8a160c0f585790b1a366445981771b8216ac07b8dd90e0a03b4553819101fa052475c87310582381c2ce933d11e905d62c1858d02ea004445941758dea07441e385c51b3203dc0768aa7032205242bc858d1b8216ac264853301fa05d40b2883d108221c43ea8ec31ace4be46c5819282eb0f444c28c6f07b2387a07ec07f0a0a13647858d6681ef366437a81d1078e03f449b8363041e330407b830115ca31bc40e8dd9286605d45638e1e841f366407e85791b821bd40e883c702ee37649a28871041e22146378a4705820524998420f926e0d8c481417782be05d207ec5791b8214cc37a8e4902ee33041f383e50a4214746b385ab1d8621b443b88810fc203f41b18151019e346464f82510f0a05240c9cdd90582167207ec3e301f905de0bb88b30b1a00420bbc1770b0636620bbc0f706320f440bb8dd9268a2b94436887706c650cc3f08867139e346446c8b791c0e09e405e8e1882ef0e5c1e886f503a20f1c0ba814903461d341b1860882eb17140c985b50b1a132207ece7918dd03de37a81d10b8a2a0c01280f70ae636645728dd91c4a17ac63084f902921d341e888390f9d03de0128301104a1f4440e9433110203dc0ba81d10afe370437a83c70b8a2a0c1e883eb07d205944338521029209dc6b38191032625ec21a80fd018604146ec82c11c8638620bac379126d03de6e08c751b31036e5808afd0d9a2c1204ec0911ead01d607680da80e30d143af406f80e21f7c03740718f2a01be038806f0b1e26b44cd8793149d01be037858f00e30f4c540406f81ee088c0378a8d0f22088a037c22d00de1e44518406f8b1205d42c883930afa1cbc038807500de0f2c44587db0fc60f6c37983fd013a27cc2a38177041e2b8447b409d8b120f742e78539072615f42c885890796222c3f186f307fa1f6c44287ef10e201c403a806f0a8e05dc219809d269e29a204ec72f013a061c5848ec311fe12644ef43db879622143f78871127a24e449d85390b9e2c2477783db127d0ff61e588850fde21c44ba897712de14d42e78b091dde25f41edcd3514d10f2e038807515724b8c4f9422381ee2924512857d142214e40388075045a16844d8888b0fc61bcc0518a4f04222564111857d1421088e3a2807100ea14e42eb85a3110a1fbc2b240f780e201bc1e5872f01ee08b411189b10afa16442c48a111372056c0ba8a59060a16fc47d89db02ee4d0c761422381ee08b4397822307b60c143c8890884470eec0ba8a590b7a16fc402822307bb1e44505422380e201bc07781770fd621c42ac8c750b22083e2be820f13ad03de116884d0446213439780f702ea0c144d8807100de1bcc42087cd02ee1e3c48440f781ee1e6c42643db845a05d21e9c78f15190f2e5468791149108be3ad822d0f2e08ba1e1c0b907fd0ef69af841c87530fa4664430987520c221d7d24120ce118492243ad8d7e1da4492431f863e26c21d3cbd7092637121b5c79b06d50e563cd8de4871733a4191438789a614921c2c79115f203bc6c843838f2236aa1bec33b17ee4c8c56d4377816200940c084e086e32c840c08b2686d3221c1a28e6c86cb00941be83fa86bb1e6c0ad435b85f620421aac47b243906f62e181bc86a700945624351804a28021a3c0250b590d0e1e18384868300ac1ad433f804a23820c6c63503190cbe03793b485c3009445b42b9893e056a10bc2f11452085c51a4235804a14f2117c025030214f2111c79b014727ec0518af718f103de2c4815a814715f464b85910b12028c642815b0ec21a3c1118ca910e61ee434a8ca701ee32b2051cc970b12056c2c88011172e32141c98f0111da12ac5fe8ca90e3a1c6c051886d11ea3b0c9918ca7077a322a051ccb1192e056c299887914ee37543098619193a329c65580a31fba1b8435d8c010851088e2c88c8502b623d42c08ca6844308845658aec844319d433c8aee843711e434d40e181c211d2109c5c3039d083e21d8c46840700ac4b341ed9e7a48e2042c0851035075e39887f6837f1d0c2998efa836f08b4473414b832625ec061814a832b16bc244418b8e6234520acc75b004a056448a4185804a245206dc5cb079a024406d81be82df00bc00d8224808b25cc0224169996a00e4423415d98e2319c3658c6c82b73be46c1405b8bfa016a0a5c4d9125a30aa09ac59528550496284850d0b550466111810682070a6423b40f19d663ac43c040e1893a1af44b2862f0376274438a85b509fa06140c7404380860c0a06dc19504ee2402068c0d10d861c8c3b687690e321c84392876b0ee6214410b8fdd0566025406d80091b720cfc27582c304720ae4133826503b6)) (q (ReplayFast.packedGroup 6 0x9ac0c282d300b21e6c11a86031fd9016601287770e5e1cd438a85cd06520fd41a881d9034601642d985d7067d01460288e5508f201ec03fc12d01f901ee00a87790836009a028c05100c311e47f8405180a201fc00e801504ea050c00a8fa91fa600e43bb87790e5e1ccc3ba873508363c7c200813d035a05d4078816b01de210c372405180fe014432a8093019603f403085f9028e094c03d808727ba1ed43dd93cd0ece504478388151ea9021e00a8f951e9e055c762406181fa1cbc39985250b2612c40a3856104a601ec030930503b1018601c8015018601843da87b7277e4f3436b8087021e3b12043d411010e39aa07ec72f0e66181c30681d90b25032e09c80150ef2106c0c387310e5e1ccc39a813d019603f47da40cb802a3e6c7ed87310e661cd4228810109aa1a940b593dd0f6e1b5c01c84151cf609fc731409382661de400a8417004d01fe00e8f3880fb0be46ca405180a23fc2036c1fd17590146397873104350076389870f0e5e1dd400e805100ae01b412f82450cd201f4058807f09fa274400e82450e1e097c38986690e5e01f405882b300ff17cc7f8407d803a0144122870f04be1c4c02b866900da01f41a28ff080fb1c4c3ba831b095d0146028801d0e5e0e3c5c7407b827a04cc7118e9b1d4a52a47484051803a061c12f807e803b01447da807d1c8a00740c380151f321cd439887130e1e1cbc03982490d362f347ac865507363dc45e48f130ece06142038114803b014403e8fb5003a11e401280150e261de439787750e6a09cc0f38c3508e602847f1865105c10076397869115463f8400e858d00f6266203ec7310e661cd4723807d02de0a4406584b10125032e238845080fb015c398873308e2115a036c7310e66109c261845880a31cc439787330e6a01f47da806d00a1029e389872f0eea11cc32889f880fb00543bc8ea3200901b6186806d087e147c0c3407b802a1de40b840518e621cbc3998735061a01b42218352802b0054028866f00f9005600a824d1c8d01460de80151c8d00de1b38b0a804f1cbc6e64015804e005422987310e5e029c12d824f1e723d6c028869b006e19544068ed9096211dc9ee807b1d021ed415393cd03be3dea028c0a704b63ce41278f5b03ba1cd41328fb5004a00e40138453030e10d4398872f0e661dd479484510202018425885930f6a1edc23b93bf279a1c347408f7d040217fc7e48ea900a21d8c499817f1d9e223477a40a788a6061c0398ff10e621ccc22984510962009c0c384651fd2024e26a84771d0101ce02f807e804f114c0c387310e661cd4148802702de0964560825b00fd009e148802700e601ee03d80cf002a114c0c387790126099401b82cb101a29e427e89d3038a10642fc88c3028e3a049b2816b1c8e3ce44ec8f1481273a04418807f9fe204bc723407d88a61cc4389870f0e5e2f62039cfe908a6061c03d859b00f6114c398872f0cde09941278073089a1a6a039c733086a114c39785930522009c74080c1030e1ddc3988735004a01f466a8093055a005c1d7807f1882183c186812d085e01cc25f407f8c0a06a203ec291004e3a040608453030e10d439887130e1e1cbc39987351382173420188c100da0c3402c866d0a6610fc4e3837680f7093413384530e621c4c387872f0cd2148c7f84027804e01fc1488453019601ec33781870eee1cc439987751fd2117c2328fdb014e391a03dc66f08a6061c39887130e1e1cbc03e8fdb08c601ec72340cb80fe032c0de8ff1038610cc22987770e621cbc3ba824f0d36111c76c84e707c200da0dec2671fe1032e7f8807f08a610d43bb87310e5e1ccc3ba873504ca093c13380cb09d206f47278e3d1c8a12e41518353069a164c20189c0837b114c794818681970b1403f801508a610d43bb87310e5e1ccc3ba8451096213947238f391f6a3d6c213802527ba015422b87b50f6e3aa400c8593279a1b5c0be82891eba3df478a81bd01963f220e1c2c5002a114c3bb87310ef21ccc3ba80cf047e09940e1423f80fa3f820e1c2f7006e203427e89d31db205141f088c307ce139c0e1895d00a9029e22881010a82012c11f407d819e0b1400a84530e621c4c38787790e661dd4228854109863c6c14484af014e203453c89d31152071420c824b10dd01ee1268bd880530c2c50b40279e720a5c7bd401588a61cc43998735004e01ec00a802900ee115c23d822500fa0db423e8e7e86db114c39987310eea1ddc1b681870e5e0a8c3c68a0d087627c223ecf37052e3de203ec47b0e66114c398877500f61c4c03e864b003a061c21a89231252246460b891688f71dd400e877911e6096c7f844758e5e2e3a210ccc519821b3465e40a7816e029c05c87130eea203421044558df23f5a229c58d2009113e39787351626328c59c444d8caa38f492986a71e5d111e3bb87310e661dd40678447015a0db429444478e261c3c406866c886b1cbc215c579139910a63978735004a05640c086d106a1108664f84ae83db07b491e438d843a0e32208ce07160223641ea440597d64c8a020cf2d00822f0488043fd87fa4b42134c26904ce107206ec3c701ba3e3a201c00105350ffe2b8909e87fb4b4c32b92608337066c1fe80b08337163c0cd8db687fb1e546db43eb9a26152a0bad00302ea33421c6c38d017d062e40f830101da) (q (ReplayFast.packedGroup 6 0xad2039c583033101be05c81a080db000c1e3838f02a224dc2bc85c5198e100c0a982c918820944477948b156e03fc07c8cdd020a1b1a00ec00303a2320c1e286c5003a027409180911966138ca2982570471019e15482f280c70f1c21287190b010186586944507950166366888680af19e40c340518006262a022c57f030d00de21f867f1321009e2858186804710fc0c3401d8006084a007c223001d00562218641086d003e00a800f1bb100562c782951be5003e3c681e8800701bc0018141004d000e01b8003071e0112001c023002a000c7238037030e01fc00e826b04e619bc348818700ce003c00a877919724012007c7bb0f0e07e4398872f0e6a1e74028830d09c231dc44e87e100ae01641b782fb06460bec39a872f0e620c3439981750c9e003a02bc7350e5e2eb43c7834680a31bf47dd402380460144013c0151792009a028c38f006e011623a81868047050c3978735116600540018e47006e061c03f801d0e6209ac13981f90cde1a44011818524a6019c3de87af05ce0b8c14887991c0e02c4053861303b6083c1144023802a061c1fc80231f760b9c40c87a31eee082c7d940238e5e1cd445980150e621ccc0128023013e060414d837705f623ac1c540379c8e000c7f4801d1eb6117400187310e5e00dc525869b0caa3ca43bb87310e661dd439a845102022b0402b802f084e05bc27286ab055624cc7bd8ea9281a4e4c9e8403788ba007400a87310e5e09bc34d8f390caa1a9a00ec07300060054398872f0e6a018401b8fa100c6401c022801d00da0d8c03d805103fa0a4c7038f8105ba11cc1bc8cf280a30054001806100e600dc031900700da09143bc877500a202cc15d406d800601cc030803700c6005413a8fbb004a021a031c0151f421cc43bc872f0eea1a6c129824908ba3eec79f92e9004a1ef423987af1f020aec14982df07f2023201bc073012600dc03180b304a60054398872f0196148c00e806d1e561bec1c78d010b1a269a036c01d0e5e1cc439a804503fa381c1c7879d00d9032e00a8fa91e8a0a4c7c44063806e01cc03180b386fe11ca031c03704a6024c00a80730ef21dd415d8ff100a31cc4397801d166900de049801500c201cc398872f04ea1a6c22e80b308e6014401b8f911e5e3dcc03181691f8a1a741594037802a1de43ba82bb0e621cbc13a869b011a3a8c195872f0e620dc439a8181006d0236398872f0e6a0c3422780598b1a08ba028c015012601cc0308275016611cc02c80cb08e60054389872f0eea02343288050819700543bc877500e611cc15d8d6307da105c5e48019046206740bd81f081671cc4397869b08ba00540128f911e5e02cc065829105263dcc25e865b1b99032e97487bd0f5e00547c880cb0f320ba2059c7310e5e02cc34d406d8e621cbc39a806c8167009479780151f22117407880b280db01b467940f1804a032e00a86fd1f2102ce01c87310e5e1cd44598e0703fa310a049c06100e6000c00a8245010e00947c88245049200947e1801d046e292c0f386fb014e0a4439a87310e5e01140fc87130eea0a1c04982f3050209dc1558cc11cee35941728a74814f1cbc3988e070eee1ccc3ba8735184a20cc7d984e9040d024e39782b313f23f12043c24503ce092403980150e2e1de43978c35137a288c0508d63014e1152030c073000600543bc872f0e6a38e472780871caa1bec03081e7048a38f401280a10309018603980871caa00743978731002a38e40018e4f0df6381c39a80450ef21dd4717806111b207f416185ff1c9613b41c940878006393c00a8e3900e61c4c3bc877504a6092471e8e2f004a11cc71a82bb0526021c72c82d51069021e398872f0dee2de45b3842916d901ce7238087052201fc00180730cc2094c1248f3901263eec204949e81271cbc39a8ff51f6a1bdca4f83f9030901ce0398ff080c700e439787350dee22cc3988c4300c607f43df8e070f4a1e5c28b4087800601fc0398ff10cc2094c1248f391fea3fa4398872f0e6a1bdc7da802302b2236203fc0151f3501ce00a8f9b000601cc37d8fe880e71954723800300e608ec22e807f0d0e0a94342407f8f521d5a03dcf3f048a3eea039c0b3030d0076389877504ba0d140468b688007000c337801d002a09d4037c38f004d018671786391c89016600a81931ce6399c1498e6e80a327e47d68f4905263e32001c0611c8e061c028801d002a1cc4397873300061a6c1a4826f137a1504039400380fe01ec2e680511c8e016400e86550126000c7978fc500720edc0374003802a094c0018f2b010e3eb2001c0cb1e923c8c27b83cb00060f4a065c37509ee13cc7b590010456132474640939e8a4054043c4f706e901fe03d80511c8e007400a84fd10aa03ec03f84fd10aa1734387872f0e661c54330813f06fe13f442a865505ae005438b877919720fbc1b983e11e723d6c7f284f307ad01fe0c380150e621ccc7d48f4500e6114426a84b102063a2a03dc0511c8e016400e807f00f6014400e80150e621cbc05280b905ae0b3c169852d04de180c34d8f411f4a3d948088f850caa08ac3d38e870d4213247fd407f803a00541a48aa906fe09aa03dc07f0e621cbc03d8087201a3d0434d82530caa1a9c7b2408783560e3c1fa407b802a2f247df81ab07e9016603f801d002a1cbc39a83631792) (ReplayFast.packedGroup 6 0xbec4e6807d00e20bc403a85791b8214cc63a886d10ee21e435c87e10ace187c30e8323021607ec1ed407b8f1e001c4e6807d00e227e43648d2b0d1608b402c8e1d000e1b3463982fb0af216341d38dc5030e14cc63a887310da21dc3e186b90fc21a7c19180a703f22ee46b54075800e2de45ba86cd16f901ce0038b3e80e3001c4fc86c91a561884345822d00b20bc417a80ed01de036c1e381c900e2087412c824318aa13c2038c68b1dee252c3bd86c10d0501660038bf500b222ca024cca501ca1d8c0d382030845003608988d6800f123c14789a10f1a001c1a280490a7600343ad87951b9a0d8404e8c71157e07e42a8400780923474003853b001a1d6c35d87951b9a01c4078836101de16ec6388903001d01c63ad87951b9a02f458140498f2a012404e81f90a76003455f8c7110d21f8446a8071000e330c68e853b001a358c05e8b031a7e3682024cd1d000e14ec00683dd119a232c40f833b10f21e5466182fd18220c0c58181f90a960dfc70a8073102e10cc2bc81b51b86122c024407396f620ec3ad8e1b1e320f4449b8dcc80bb170c09e4007800e285a024cd4f11fa171435d8623071a058c017820d07d6038405f40458b8603c2016cb9b15a900a64cb800e801b009403d4007800e00941854007800e05fc016834d00521744006402980e600a2006c029000e00b41a685c902fe0f341ee88cd112a04fc006802912be268459b8044805b07e4016817f00520eb40fc800d005210bc12e83dd119a2254321843d030e15fc217825d07ba233444a863d0e12207c116831e805b08b41a2830b07ba233444a881f00b900a61858d1d07ba233444a825d000e05fc6b1800d069607e42e8834c801b2e24003c75b1b9a001c3b6818a800f001c2df876b02fe1b140b88029001a063c3ca8dbc8053003400385bf0ed614ec18c830b07ba2334455889504ba05fc36286151d6a39b421981f90d521e6406e83c5079e050a006c78d000e05fc00685bf0ed61b1414887990f2e028c06e80fb2611003618583dd119a0cec08e818711ea1cf400385bf0ed614ec40f8895119609740bf86c505fa0c04076800d0c2a3ad43cc86b9086614c40f280dd078a05d2006c30b07ba233408e8187067623d400385bf031e05fc362876b0eb61e6406e83c502ea160c4714007831e14ec18583dd119a220c41d881f11960ccc258817f001e00b403a8007026e14e430a86170f1a1e6457f814d266205942d085d507be12340068844800f14ec18583dd119a207c016883b02fe01d400780070aea1e5456e830b0a760f74466883b029a05941e8817f0aea33e43cc8142800f0c2c1ee88cd103e14ec016830101da001c19d811d030e003c58c86350f1a35cc1bf811b0052051a016c02d0f2e160c05140078276001a016c30b07ba233419d811d030e003c58c83e2800f0124185811d0a76063c003802d02fe18d400b845707560c641cc40498616001c12e817f0a860504640837f022e03ac9d781a306ae09540c9400780be04740c3830b07ba23443e0825d000e10cc235400786160f74466833b023a061c0078b19031e14ec40f889504ba05fc362808f03f201241048e6d0606001c647408f82fe024c048816702fe0c2c199825d07ba233440f853b023a061c0c7809106fe0624047833b001e2c64362875b01ae07bc136809f061e0dfc31a81310c561a6a04fc277001e0c641ee88cd1076001c04f40d7861604741bf817f07ba23340c3853b103e225412e83330522064c12a925303c6053c935914d239610e422080d6829f07849be8eb50ffa18ec22093f5072e2f6c180814f01aa04c48b74189849a099c929923b253645648f081e303fe10e406bc0d70311024e29d8319061609740cc85cb0b86171c049419982fe04740c786c512c60c2c1ee88cd0676061c0078b190eb627fc22282cc800f171c5d18006813f1e3404f418f8eb6063c6e6419386fe4a8a0c7c769031705fc07d89a0830b0f1c2e5813c82ff05fc1f841818b62003a0bfcd630302097401283dd119a22bc29d41378e7a04da02ec3f306d100a62bc802904ba009402e8575045a024a02ec75b039201720a5c43b030d01461b180511a323732028c051078e3732028c14b004a2e4c2c68dcd00a201b20a5c363004a3734043c1cb0b1a182449b85c5016e06ac0d1808702961bd20bdc7250ed200941ac8f7481f71b142e180fa82e32c1c06e4169a5324a542cb91d882b3413c2cb909282af08840c3415395b62ab41ad8a96828733640a9858f0285054e3cd8cd680eb0c0c18081f900e9050e66c879519b5000e00184868253000c094413f8006368a09ec003031d04ce0018cdc825f000c26d41238006267208ac003039d044e00189a2820b000c5bb410380063e2a07ec003129103ee001931a81e3000c75c40dd80061e02065c0030e5902ce0018498814f10ec356409d9ac600a404e807b045a0f1c05f85cb0d8210c43ad878d0f2a239c4e68807084a176497b92f9157e330c39280950ebe062c466409f977e2b5c4f28c92813b00a405f843100f608b43ad809d022628dc0768def0ebe233440f878d0f2a239c73c8c70813b00a4218807b0a21024e3ad879710be0ae443d408d8b7e003a043c0031d7233740a883c7126e074418280dd0c122ed4a45800f1942183c09d861a80ff098c2f7407b845a)))) (q (q (ReplayFast.packedGroup 6 0x1f043e180130c2204fc04986c102921934219866f0389001e007878f00020c644f189cd022201ec60888250fa215e463a8072800337342e88dcd078e003c00389cd001202f41c78cb900b2100c5e889c10fae15e42c682ef00021414a358ff7026612040548c9f13c6042c3c7814b01221564091887301621f0c07184bb00da021a003c011139a014408d8dcd078e003c0048007071e0c942c680871046064c02787b91cda1f5a008c1d90235003e4e6801513c6373400485c3045a22cc00e80d10d82028c022808f001e02f41e3842503a24bdc97c87d70bb21c940a18279002215ac2ed843307a2095c04a4011878e0d8c0128086801f37343608045011e0344051822d116600244f180a7001e00942c6801100660e82008cdcd03aa01d405380a313c602742bc8010801f1b04022808f01a2028c2e1800906022074a19802101ae00cc014814502ce1f5c696800e806750cc29a814d016a0372010c0091dc9007600a822d1166170c6e689e3023615e400e80a70042023c02281150d7a03c401b4021803a035c45982fd1716045a00ec11b1166002400e83c70042001c0e88185014603c404787d704f2010c73885da802b08b46e689cd171637344e680e50e121c1c45980150012278c05f803303f20c8c41287d1039e155a019c8b31b9a00cc05886190fae02f440b869701360312019cdcd071e22cc5d88ae712961df46638059006638cc2c680f7018b2bc406240e5916637344e681d501ca373404e80bf13c615e400480d70b1a052c0df40e585fa0bec047837b00e900566e689cd0012278c05f811b01ca063411688b301e20054515845a831b37345c589cc8293166440b86110c421f5c367832d016100a6311876902ea00a443a82d1037607cc0a44123a64615540b44021824600820b4c0570389027e1e3809e80e301c40b481b50a3505460a8929e82e34a848ed85972539057e0cd85d71a0d054694981b5210905260a281d6802b110c1918a2b104a1f4400a413f82960ee203dc07b13b904f68fa92df0b2e4b6a07ed0a30b2e42a2079c35903e60a32075d221243e165c8dc40dd87461f5a062c0bf014e03ac5e280a2813306347638163001d00c6015802f0c6200c2028c9cd01fa02646e6865b00a100c601882850562192c2808bee8133026435e8020813f058c06e40998ba23732038c1db254d01b60af816302fd01465c5858d00d900ce45281ab03aa027c27d84ff045a100c0198cb9081e01c40288608806702e43be877f0776102c0fa851909be224c3eb80990066009487a81b92215027e0d583a9115231ec14d83d10b9a027c0b380f3022203ec1cf8150813f17341e881ab18f60d0c04f80910b06064204fc0f326b200242c1813d13c501c62c7876d07760d845d588a5115205c427f85e70b1e08b42c188e700e20bec07940718b1e100c2e6813f013e01c44ee835d098207f4062811a827f08b42c784030b9a1e3c08889e301ae045c26080c58902161c08584830fad014601280c511cd004607d83d900220024089814f027a173430788e700a204fc2a7853307aa154c07d878f03f221b408b94330d7251bc1ce890f0c22052413b87d702fe1aec40b81cb0ac60b04189413d822601cc3c788e70a66157c0478553022e21b446e94330f160e7448786c904ee04f20c8c11313ba14cc6e680092676154a019c033022105462b989e2827f1e3c06b40c587a200241b0804f0fae4d6430080fa80674d64040810a8013163c11688e7001200cc077811080f701ec07780708067160c4f1400981da3d5c2e885c503a2100c30783c7032200242bc8032801305243b48719018a4e1400481a329160fa43598025027e51aca028fc6806703b47ab85c503a2100c30780c30ba205ac2c183f90bf204cc26c8047012e00cc0f0802506f206940278151096a163c00092111efe422a0f0c0ed1eae17140e884030c1e174409984d9008e23ba0bcd0ad02f2415a0efd21b03bb417c0d4921c83b74ab42cb91dc83b307f49ac41cf8b1a052a0e5c08d02ea05fa0c3c469030d07162338186838711b40c341bd88de061a0dac461030d06a623281868343117c0c3419d88c6061a0ccc50f030d064e33f8186831f16542a6418d8b2a12b20c5c595275d06262ca9354801f16cc007417f8b6a003a0bdc495001d05d624e800e82e3178c00741678bc2003a0afc15f001d05962a4800e82c71704007414f8b76003a0a2c545001d050e3b5800e80df1af4037413f8eda05ea03bc077027d046635e83c280a7014c08c413f8782026209ec5630fad04de3b29208823b0d540c3407d862e18cc065405185fa0bec03e4007800e014208dc007172503ce00380f2822f001c20840f7800e03da089c007074d02c600380b08217001c17640fb800e0862078c00711b103ae00388ea81cb001c10340e1800e4c2a06dc00706dd035e0038dc0817f001c6b340a7800e2c02051c00716f1027e0038b7c813b001c70f4093800e35aa048c0071b89023e0038cc080fb001c602407b800e2fd203ac00718dd01c60038b048043001c0108807172501661c78144806f1f5c543843f0b1a061a000c007045a0164178807500e22e4c0fe89cd00fa16340c3843f031a226c3e88a2101b60004028802101ee00dc2104071800e1f5c03d8e1f0db21e0c4fc86c91a5631bc3a2822d00b2) (q (ReplayFast.packedGroup 6 0x58200dc41d00162a44080844b02c2194c00d40338002002c292801509a2005c1b289eb1e021d440128333098613541c38b63017213ac27d84fd03ea25a400c825b049e494c03092348033002c1168a9100361924322804101be1c4400c401b801608b4548810108961a9478687110082006200bc0011e0219bc0128525002a130c26a84d108662d8c54885050016017c13387ff0276012c02e81bd170e25a44e4845710a61c444ae83bf06fa2a5200ac00116c614940058015019214b405c8017083e18241338f00802f0f14198401580020484000801716c6006c00a87510c121df411e80cf0779005600a801b96c61494005877f098a02347288609031624ac0128170802b2d8c292800b002a1df40fb84c70c1224ac012896902e205fa00ac001001602bc2928075095619bc00b8b6309ce08f423f84f9006a0294067894d04f60fdc012801502ea03cc00d826b0082089c1a782330d1a264c0658145028e03b401d8033042900ee0368a9116622d2c7728b5280671e3c2068b6c803702bc005822d152202ac2ef83b5077e00660278a9c802b0fdc012841f04f602bc11680190206005400d816f0269006e01280af001608b4094858b076a28ec1df8791153d005600080af0956002c13580410d1a051c076801b0f2200545ac401b80da2a445988ae516950066393842d026a019c1e4401780022d8c292800b045a2a4426b84d912ae030c0199305017225a40bf85f102e227ac0128659112e01bc00c80170036090418b807504e218cc3b080cb007315f40c74035831606540ba812e805708b454880190056041a018c00122aa04e409b402983fa2db47fc8b24802b0004548815b00da2a645af80ef02421a645ad802310f9002e0e4800a80271d043a1819a80230bf417d8c06801b2a44102400b80160034039852500020f1c20f800d0026096400582af00e6004400a857d045a009420c82c902d62a441fc8121039a0bc412d840309e212ac07c871d0e3600a4726947b156e022c095819f023a008401a909a805305ac116877b02c6060c01881770bba00a441a865102de0262018ca9107f237dc4db81df006200d40d4835f224900d61af9122806301ac84e4011878e107c009800d04b2096c0084013878e107c178800100160f1c20c841f0592004c02380c702762a9c0cb81550a5e0484133877b02c601e405d8f0100d2224c55b8b4f011600c415e402f80021124255401380020034548812100261a544e4801d858e15041a04013803a003400580730a4a0f1c20c841f00262a4422881510002100c2be8073024205ac03683f9004a13c4093802f006a00e401d81ad21c647ec28981fd050500e6012902920d240fc830803f0366020c3fa82970fd241ec06d8473067241c201ac02500e608b41fc81b5034200d4431901d203e40b48159019049e17f481083390aed00d63e287c70fd21d9c06d81b320c640dc12785a6805f01b41fc802f006a4094832909720ba00fc2fe8083113207f41934035808600e401a90ec808706b490a402fa12a485c6049242803b003400583c70832107c00980158002005c1e384190afa03fc0a380e704221d8a009c0c1012e38cc00b804d00e61494009802502a1004e000857d053100362c88000801700042c880010ba22ea42e583c7083e10641168a910b1e12a4201806300e202dc5b181a319423e3c09d800d0016096c112816f0896004a005c00108060f1c20c80710346172c7c7800d194204ec2c78b63016e01640908ba9083e2a44005824f137a00bc2a08013826a00a2006c5cb0286027c267817e8017172c1e3841900e2328409d81a31f1e07342e8841f0016133c044800c801700042e583c7083201c4650813b03463e3c5d481a70b1e2d8c201841f05921744145816b07f2002c0b8885909ba004c00e801501d6179402140718002163c0598059078e182200ec07102b20074920919d23ce00e41c04071836a01ae84c859720a101660008403078e106420f82c90ba22ea42c7828b016612a42e580250ea23c040d2825b049e099c18883fb10b201ac04781891faa016426e84cf00e1023e056817b030205944c3406b80020f1c20f8f01049e096c0d2841905922abc03c806a810f01b409d915d063a490203dc121000101d600085810d2a1c6c0e340738b1e0002036c1eb000101962e98fd080bb15f400040599faa1364292405180021c6455e404f8f1e2a7a022c02b01560b1a01bc9c3083900ce69c8524804300840d481a121210086010909e805300a401980370086067407e905280874b042cb91e8806f06a40d08158806700cc0d481a1212d00ce854819d258900a60bc8c27036a04f2010c1b5257d00760da925c802b41ec838903f00ca414a009d09d259e06d495e4011a10a4a8c0d4929e801f1e4462f4007833631342e98c6680032a240db89cd074a001c007878f01c2373400089e3022203ec9ac83bb0022024c240805d023607f401b4011801e278c3c783a5085602442999359000204446e680090b1a009c2a98e31027d001e4e68579000e003c6e689cd0f1e2e2c9ac8001063201ec08889e305fa02441ea934503fa21b4019811a800f003c6e689cd000e1e3c5c5935903aa0094000831900f604444f182fd029e15e42c680910226064429985cd07aa154c30781f903fa21cc43685050236) (ReplayFast.packedGroup 6 0x2b745f18ada800b000400181f900e601ec005806d09561c6c002831d0ab2007c439802b0f82017c09d8015037a055c326802f0dc207dc1c382b3049a0ff48b586ed15e90016028801700f62a4400c802b058e00c42a08150800707e403680ef00060064002801f00550016000806d01de000c190870b144221dc3f0870110da0074057801700f61a543cd802918b5000e000806d144221cc3e0886d01de0074057857d002e01ec01280210e061cdc00984ab0b02000c0cc80291c11000e000866f03f215f403981bd00be001400d803323424f740038b630a4a1ed41dd8f210006468c714919e806700042be801700e6049c652915f0712001c29284d909ae296200dc001015e15f400b807b001608b454883f90202112c3528037028e0bd41278ca50ec60ab400d402580da288443987c103f2042401280330056017c0c3402b802e01ec005814700560b1a019c001021201b451088730f621f043dc81f9003a02bc2be801700f6002c3378695037a017c0a3802b006e0b6c019819b03822f8c37f86d11b6900ce436801700e601ec036853305061e6c0144025800201b40fc801d015e005c03d800b002a06640a3802b058e1a543c88b7b03fa3822010c00100da28844368879003a15f401085330ad100863cd81c0803f049c098801700f62a4416380330a82008200ec001015e15f400b8a9100e601ec005806d0012056c51d80250d2a160439b801f002a00e42ac886d10f200f40a38109007e260c0fc801c807f005c039806d0e160bec2b48c3a807b00040048a9100e6056c2be80af004a1a5400f8015007215644368879002e160438f807f0e6e002c1fc8a3b00f601b4116893300560b1c0ee81f900a6260c069870b05f630ec0868568807310cc010401f800202bc012869500e62a440ad8009002e01ec005801f006600ac16381f9006a10cc0a580750a4a35546ab805725a100d6005807314762a440ad8009002e01ec0368559130621cc17d87c1189a05a46284025800201cc548815b0afa01ec0124033828e0b648b180318002005c05784ab0e3e01fc2be8ca500e601ec116800716c614941dd83b307ca047c0018bd1083e01240d885870089007e000857d000201cc548815b015e01ec00f8695004b0094019401f80be02bc0188873003e1f0401980390866061a018c0731522056c00485590aa610cc01185330072369200fc07300f621cc3e0863700ae070a00ac001027615f400b8a9100e601b400a801f09561c6c0188039086600d40cc802702b6156443b87e1007a19340fc82590646107c1dd8d52807b1b042934035800215f409d81310032005400f8031007210cc2558737001602bca2a90b9152201cc1fc803502b636ac7e8914509de0cba01ac001002a00c401c843309561c6c00b800b00da2a440928035187a2b746b78d4d00770bec3608a5d130500e600084ab0e3600bc2ee825903ed00d60008125002a00c425587370e36005c5488433006a352461b912b0d820ce43268247229500d67e885fd228900c600084ab0e6e02bc5488073006200d40198433038200e46c3827d1fa100e600b800b00da2a443c88b7b18e2366c58181fd0ab500d605780310066070451f800109561cdc548851518ea008c436914310f2016a019c01700e6002c0368a9102b628ec6288de31b5616e45af4031952201cc03d819902b600963c78deb1bca36bc0118404803f0004282800b015e5154098801700e61d8434a826704d2095420f8e5103ee4f9c1dd801f09d20dac000800b015e5154282826703ee394400b87610d2a09a4098825527ce107c1dd801f09d201cc2be82ff0276006400a916504c22a4413e89a9010d007e1168a91020a0cf200cc019003e005600a8008803f04ec8aa4019827601cc00c80070776107c133824d13a602148aa8a9100f6002c03683850011006600580af28aa04c409d807b07f2455c9059191221a002406a8173007a06cc3fa87f30fb24ffc36b80f5021e05f43c8814b15f2048c00640178002141c1088007004a4a7c00080170012141c00ac1990029005e01291550002141c108800713920094005822d152224cc02a80010b2204ec0a840158f220036005806d1522366c0778b0280130024005806d1522056c0778a3a800f00343038139002a001c8b24015801a1834005806d0b0a03bc4328a3a800f0004003800d019a183429684fd027204b42928121035e00c48959169004a007c605915b02321e2419b815c800f000400680cd0c1a14b427e84f9027204b42be852502423c0400f8c0b02320c248aa801522ce015c003912b066e456a00ad161229e456c8b486a10f12386a006c0730002002c2928b63002a10cc1c384d109aa130c00b8609003e1dcc1e2841d12562c7c4e98969017213ac037812102fe0064255871b0066193415b8259001a0ffc7788fb10b2e00d48e2865723e500d64f49124801b0004255874f0e6e066c0af8fd1001900ce00084ab0e9e002c1168a910202112c352811f184a090401980850e222be454d81ec8067002c1fc801b02ae0364559401b82da38fc15f8f7d066a20043c380da80330004090822d15221d8434a81050202112c01c807c802f00042928015070e13445cf84c309aa2d8c00580250ea23c0400b836513d600cc58f841d003634d4322831513a2032c9bf801901d2))) (q (ReplayFast.packedGroup 4 0x1cc0028007001e0044006802307290046039829e801b4c8c0068872801f01cc03d879b1bd500363e087b917c605a40cc8de4800f0004002857d002e01ec0368c711c2a38246e182fb0e92008c15040058002005c005806d0d2a160438d80050866001c0068b0318e200ec6b4400d800201ec34a8003027201cc3cd80091bd6015c8b34007800201ec00284330d2a000c0a08017152212c46fb82c703f2001c013879b0069001e03984b10a4a000c09c8df5001a04948b140058002160438d871f042e1a5400181410afa005c039807b001601b41a0802f000e22ec2ee81f902960a743be80a108260ec40088983109d000e000857d003a000c21980050296008c0078791000e3822007c79b0039001e0008017001601b434a8075005e2b4c6a88c3103f23602002ca9100e62752001ca9100e62754000801d0afa002c001800509561cdc003879b15ba0194581400780020074001800509561cdc2be801700da260c17d879b18e2019461e40058002005c036866f0d2a0014077898314561c2417d863f001d001600086950cde15f4548807b00161e6c57a80070059000e000801d015e15f400b8a9100f6002c036822d0006001433786951536001c2ac9323005a0c740a9400790e621b43dc87c110f2001c2998747038a15940cc8aba800f) (q (ReplayFast.packedGroup 2 0x16440398a9113aa00143c78001000e160438d8695042e000c0e9800b00ee001409c857d002e01cc036800d0f22002451d8c5116be42e417d808107aa355c0fc82ea801b01cc1c14007800215f40398007043e001c00285330f22005c039807b00da00246f18c511bd2154c7fc886c800f1e3c002c0010afa) (ReplayFast.packedGroup 0 0x183070001000e00083910002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37416 : (runProg 6 (evenMask 217) (s37416,get4 s37416 0) p37416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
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
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h8 h15 h23 h35 h64 h76 h84 h99 h108 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s37416 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z6670,(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R Z4578 u120 120),(R (R Z7427 u35 35) u99 99),(R Z885 u20 20)⟩,⟨Z1614,Z5427,Z1614,Z1614⟩,⟨(R u108 Z2481 108),(R Z5857 u120 120),(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨Z267,Z3733,(R (R Z6832 u35 35) u99 99),Z267⟩,⟨Z1058,(R Z4723 u120 120),(R (R Z7690 u35 35) u99 99),Z1058⟩,⟨Z1876,(R Z5520 u127 127),Z1876,Z1876⟩,⟨Z2680,(R (R Z6074 u35 35) u99 99),Z2680,Z2680⟩⟩,⟨⟨(R u76 Z478 76),Z4104,Z6982,(R u76 Z478 76)⟩,⟨(R u57 Z1253 57),(R Z5054 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2019 71),(R Z5650 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),Z6292,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z684,Z4404,Z7225,Z684⟩,⟨(R u84 Z1429 84),Z5316,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2280 108),Z5772,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6474,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,Z6718,(R u65 Z26 65)⟩,⟨Z909,Z4616,Z7480,Z909⟩,⟨Z1659,Z5445,Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z5956,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3786,(R (R Z6868 u35 35) u99 99),(R u71 Z319 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4947,(R (R Z7751 u35 35) u99 99),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1909,(R Z5563 u120 120),Z1909,Z1909⟩,⟨Z2735,Z6128,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z573 76),Z4228,(R (R Z7016 u35 35) u99 99),(R u76 Z573 76)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5216,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2071,Z5687,Z2071,Z2071⟩,⟨(R u121 Z2958 121),Z6348,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4456,Z7267,(R u71 Z742 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5343,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5793 u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3317,Z6514,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,Z6761,(R u1 Z42 1)⟩,⟨Z969,(R Z4662 u120 120),(R (R Z7539 u35 35) u99 99),Z969⟩,⟨Z1728,(R Z5480 u127 127),Z1728,Z1728⟩,⟨(R (R Z2585 u54 54) u58 58),Z5994,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z363 71),Z3837,Z6905,(R u71 Z363 71)⟩,⟨Z1127,Z4987,Z7803,Z1127⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5584 u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z6184,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4296,Z7073,(R u108 (R u76 Z590 76) 108)⟩,⟨Z1361,Z5256,Z1361,Z1361⟩,⟨(R u121 Z2117 121),(R Z5704 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),Z6390,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z790 76),Z4494,Z7318,(R u76 Z790 76)⟩,⟨(R u126 Z1536 126),Z5383,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2384 126),(R Z5814 u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3372,Z6560,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),Z3675,Z6788,(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1012 84),Z4688,(R (R Z7613 u35 35) u99 99),(R u84 Z1012 84)⟩,⟨Z1831,Z5499,Z1831,Z1831⟩,⟨Z2646,Z6040,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z422 65),Z3883,(R (R Z6939 u35 35) u99 99),(R u65 Z422 65)⟩,⟨(R (R Z1204 u20 20) u23 23),(R Z5035 u127 127),Z7852,(R (R Z1204 u20 20) u23 23)⟩,⟨Z1972,(R Z5629 u120 120),Z1972,Z1972⟩,⟨(R (R Z2872 u120 120) u127 127),Z6232,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z646,(R Z4360 u120 120),(R (R Z7152 u35 35) u99 99),Z646⟩,⟨Z1393,Z5296,Z1393,Z1393⟩,⟨Z2189,(R Z5744 u120 120),Z2189,Z2189⟩,⟨(R u108 Z3105 108),Z6430,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z823 1),Z4532,Z7360,(R u1 Z823 1)⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z5407 u127 127),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨Z2428,Z5839,Z2428,Z2428⟩,⟨Z3427,Z6622,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3521,Z6684,(R u1 Z13 1)⟩,⟨(R u84 Z891 84),Z4584,(R (R Z7446 u35 35) u99 99),(R u84 Z891 84)⟩,⟨(R u64 Z1624 64),Z5431,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u108 Z2491 108),(R (R Z5861 u120 120) u127 127),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R Z271 u8 8),Z3739,Z6845,(R Z271 u8 8)⟩,⟨Z1072,(R (R Z4728 u120 120) u127 127),(R (R Z7717 u35 35) u99 99),Z1072⟩,⟨Z1888,Z5534,Z1888,Z1888⟩,⟨Z2694,Z6092,Z2694,Z2694⟩⟩,⟨⟨Z493,(R Z4119 u127 127),(R (R Z6994 u35 35) u99 99),Z493⟩,⟨(R u121 Z1270 121),Z5200,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2041,Z5661,Z2041,Z2041⟩,⟨(R u57 Z2946 57),Z6300,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z695,(R Z4412 u120 120),(R (R Z7241 u35 35) u99 99),Z695⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5320,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5777,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3231,Z6486,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,Z6726,(R u65 Z30 65)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z4636,Z7502,(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u65 Z1694 65),Z5459,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z5964,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3801,Z6875,(R u71 Z324 71)⟩,⟨Z1107,Z4954,Z7756,Z1107⟩,⟨Z1920,Z5567,Z1920,Z1920⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6142 u35 35) u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z577 76),Z4240,Z7029,(R u76 Z577 76)⟩,⟨Z1331,(R Z5221 u127 127),Z1331,Z1331⟩,⟨(R Z2079 u120 120),(R Z5692 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2962 121),Z6356,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4464,(R (R Z7275 u35 35) u99 99),(R u71 Z749 71)⟩,⟨Z1481,Z5348,Z1481,Z1481⟩,⟨Z2332,Z5798,Z2332,Z2332⟩,⟨Z3321,Z6526,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3610,Z6768,(R u65 Z64 65)⟩,⟨(R u84 Z1000 84),Z4667,Z7556,(R u84 Z1000 84)⟩,⟨Z1750,(R Z5487 u127 127),Z1750,Z1750⟩,⟨Z2602,(R (R Z6004 u35 35) u99 99),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z367 71),Z3854,Z6919,(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),Z4993,(R (R Z7818 u35 35) u99 99),(R u71 Z1163 71)⟩,⟨Z1954,Z5596,Z1954,Z1954⟩,⟨Z2825,Z6196,Z2825,Z2825⟩⟩,⟨⟨Z599,(R Z4310 u127 127),(R (R Z7088 u35 35) u99 99),Z599⟩,⟨Z1372,Z5275,Z1372,Z1372⟩,⟨(R u121 Z2126 121),(R Z5714 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z6398,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z796 76),(R Z4503 u120 120),Z7332,(R u76 Z796 76)⟩,⟨(R u126 Z1544 126),(R Z5389 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2393 126),(R Z5820 u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3378,(R (R Z6574 u35 35) u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3691,Z6801,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1016 84),(R Z4699 u120 120),Z7634,(R u84 Z1016 84)⟩,⟨(R (R Z1840 u35 35) u44 44),(R Z5503 u120 120),(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨(R Z2663 u99 99),Z6048,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3963 u120 120),Z6947,(R u65 Z431 65)⟩,⟨(R (R Z1208 u8 8) u20 20),Z5040,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z1976,(R Z5635 u120 120),Z1976,Z1976⟩,⟨(R (R Z2876 u120 120) u127 127),Z6246,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z651,(R Z4367 u127 127),(R (R Z7157 u35 35) u99 99),Z651⟩,⟨Z1401,Z5301,Z1401,Z1401⟩,⟨(R (R Z2213 u35 35) u44 44),(R (R Z5751 u120 120) u127 127),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6444,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4544 u120 120),Z7372,(R u65 Z843 65)⟩,⟨Z1584,(R Z5411 u127 127),Z1584,Z1584⟩,⟨Z2438,(R Z5844 u120 120),Z2438,Z2438⟩,⟨Z3445,(R (R Z6634 u35 35) u99 99),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3533,Z6706,(R (R u1 Z18 1) u3 3)⟩,⟨Z899,Z4595,Z7452,Z899⟩,⟨Z1638,Z5435,Z1638,Z1638⟩,⟨Z2507,(R Z5865 u127 127),Z2507,Z2507⟩⟩,⟨⟨Z293,Z3763,(R (R Z6856 u35 35) u99 99),Z293⟩,⟨Z1076,Z4923,Z7740,Z1076⟩,⟨Z1897,(R Z5548 u120 120),Z1897,Z1897⟩,⟨(R u84 Z2702 84),Z6102,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z4207,Z6999,(R (R Z517 u3 3) u12 12)⟩,⟨(R u121 Z1277 121),(R Z5205 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2052 u8 8),(R Z5671 u127 127),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z2950 121),Z6316,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z701,Z4424,Z7252,Z701⟩,⟨(R u84 Z1438 84),Z5325,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5782 u127 127),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6494,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3583,Z6737,(R u65 Z34 65)⟩,⟨(R u84 Z944 84),(R Z4647 u127 127),Z7512,(R u84 Z944 84)⟩,⟨(R Z1706 u99 99),(R Z5463 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2551 121),Z5976,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3808,Z6887,(R u71 Z328 71)⟩,⟨Z1115,(R Z4963 u120 120),Z7767,Z1115⟩,⟨Z1924,(R Z5571 u127 127),Z1924,Z1924⟩,⟨Z2766,Z6162,Z2766,Z2766⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4248,Z7058,(R u108 (R u76 Z581 76) 108)⟩,⟨Z1340,(R Z5234 u127 127),Z1340,Z1340⟩,⟨Z2083,Z5696,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6364,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z774,Z4471,Z7297,Z774⟩,⟨Z1495,Z5357,Z1495,Z1495⟩,⟨Z2342,(R Z5804 u120 120),Z2342,Z2342⟩,⟨Z3335,Z6536,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3627,(R (R Z6772 u35 35) u99 99),(R u65 Z68 65)⟩,⟨(R u84 Z1004 84),(R Z4672 u127 127),Z7585,(R u84 Z1004 84)⟩,⟨Z1759,(R Z5491 u120 120),Z1759,Z1759⟩,⟨Z2611,Z6012,Z2611,Z2611⟩⟩,⟨⟨Z386,Z3862,Z6924,Z386⟩,⟨(R u71 Z1171 71),(R Z5001 u127 127),(R (R Z7825 u35 35) u99 99),(R u71 Z1171 71)⟩,⟨Z1961,(R Z5614 u120 120),Z1961,Z1961⟩,⟨Z2830,(R (R Z6208 u35 35) u99 99),Z2830,Z2830⟩⟩,⟨⟨(R Z620 u15 15),Z4319,(R (R Z7121 u35 35) u99 99),(R Z620 u15 15)⟩,⟨Z1379,Z5283,Z1379,Z1379⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5724 u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z6408,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z800,(R Z4510 u127 127),Z7337,Z800⟩,⟨Z1553,Z5399,Z1553,Z1553⟩,⟨Z2404,(R Z5831 u127 127),Z2404,Z2404⟩,⟨Z3386,Z6592,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3710,Z6813,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1020 84),(R Z4708 u127 127),Z7649,(R u84 Z1020 84)⟩,⟨(R u108 Z1855 108),(R (R Z5507 u120 120) u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2667,Z6056,Z2667,Z2667⟩⟩,⟨⟨Z460,Z4074,(R (R Z6964 u35 35) u99 99),Z460⟩,⟨(R u84 Z1219 84),Z5045,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1987 7),(R Z5640 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2885,Z6260,Z2885,Z2885⟩⟩,⟨⟨Z657,Z4376,(R (R Z7181 u35 35) u99 99),Z657⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5306 u127 127),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R Z2241 u99 99),Z5759,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3198 126),Z6452,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4552 u127 127),(R (R Z7381 u35 35) u99 99),(R u65 Z851 65)⟩,⟨(R Z1602 u127 127),(R Z5415 u120 120),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2450 u127 127),(R Z5849 u127 127),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3469,(R (R Z6646 u35 35) u99 99),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,Z6714,(R u65 Z22 65)⟩,⟨(R u84 Z904 84),Z4602,(R (R Z7468 u35 35) u99 99),(R u84 Z904 84)⟩,⟨(R Z1655 u128 128),(R Z5440 u120 120),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2518 57),(R Z5869 u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z297,Z3780,(R (R Z6863 u35 35) u99 99),Z297⟩,⟨Z1088,Z4930,Z7745,Z1088⟩,⟨Z1902,(R Z5556 u120 120),Z1902,Z1902⟩,⟨(R u84 Z2712 84),Z6116,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u76 Z525 76),Z4220,Z7003,(R u76 Z525 76)⟩,⟨Z1288,Z5209,Z1288,Z1288⟩,⟨(R Z2056 u8 8),Z5678,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u121 Z2954 121),Z6328,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4442,Z7262,(R u71 Z733 71)⟩,⟨Z1461,Z5336,Z1461,Z1461⟩,⟨Z2313,(R Z5786 u120 120),Z2313,Z2313⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6502,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,Z6752,(R u1 Z38 1)⟩,⟨(R u84 Z950 84),Z4652,Z7528,(R u84 Z950 84)⟩,⟨Z1715,Z5471,Z1715,Z1715⟩,⟨Z2576,Z5986,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z332 71),Z3829,(R (R Z6894 u35 35) u99 99),(R u71 Z332 71)⟩,⟨Z1123,Z4971,(R (R Z7797 u35 35) u99 99),Z1123⟩,⟨Z1937,(R Z5580 u127 127),Z1937,Z1937⟩,⟨Z2771,Z6176,Z2771,Z2771⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4267,Z7067,(R u108 (R u76 Z585 76) 108)⟩,⟨Z1349,Z5245,Z1349,Z1349⟩,⟨(R u57 Z2095 57),Z5700,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),(R (R Z6374 u35 35) u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),Z4487,Z7302,(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1499,Z5371,Z1499,Z1499⟩,⟨Z2347,Z5809,Z2347,Z2347⟩,⟨Z3353,Z6548,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,Z6778,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4683 u120 120),Z7602,(R u84 Z1008 84)⟩,⟨Z1763,Z5495,Z1763,Z1763⟩,⟨Z2626,Z6026,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z398 1),Z3868,Z6933,(R u1 Z398 1)⟩,⟨Z1177,Z5022,(R (R Z7832 u35 35) u99 99),Z1177⟩,⟨Z1966,(R Z5622 u120 120),Z1966,Z1966⟩,⟨Z2839,Z6224,Z2839,Z2839⟩⟩,⟨⟨Z629,Z4343,Z7135,Z629⟩,⟨Z1389,Z5292,Z1389,Z1389⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5737 u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R Z3069 u127 127),Z6418,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z808,Z4526,Z7354,Z808⟩,⟨Z1566,Z5403,Z1566,Z1566⟩,⟨Z2415,(R Z5835 u120 120),Z2415,Z2415⟩,⟨Z3415,Z6600,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3716,Z6823,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,Z4716,(R (R Z7668 u35 35) u99 99),Z1032⟩,⟨(R u108 Z1861 108),Z5514,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2672,Z6064,Z2672,Z2672⟩⟩,⟨⟨(R u76 Z467 76),Z4094,Z6974,(R u76 Z467 76)⟩,⟨Z1235,(R Z5050 u127 127),Z1235,Z1235⟩,⟨(R u71 Z2007 71),Z5645,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u64 Z2896 64),Z6272,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z679,Z4392,(R (R Z7208 u35 35) u99 99),Z679⟩,⟨(R u84 Z1425 84),(R Z5310 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5768,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u126 Z3206 126),Z6462,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z864,Z4564,(R (R Z7404 u35 35) u99 99),Z864⟩,⟨Z1606,Z5420,Z1606,Z1606⟩,⟨Z2454,Z5853,Z2454,Z2454⟩,⟨Z3489,Z6656,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,Z6672,(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R Z4579 u120 120),(R (R Z7437 u35 35) u99 99),(R Z887 u20 20)⟩,⟨(R u64 Z1615 64),(R Z5428 u120 120),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u108 Z2485 108),Z5858,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R Z268 u8 8),Z3735,Z6834,(R Z268 u8 8)⟩,⟨Z1060,(R Z4724 u120 120),Z7694,Z1060⟩,⟨Z1879,Z5524,Z1879,Z1879⟩,⟨Z2683,(R (R Z6076 u35 35) u99 99),Z2683,Z2683⟩⟩,⟨⟨(R u76 Z479 76),(R Z4111 u120 120),(R (R Z6985 u35 35) u99 99),(R u76 Z479 76)⟩,⟨(R u57 Z1254 57),(R (R Z5055 u120 120) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u71 Z2023 71),(R (R Z5651 u120 120) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z6294,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z685,Z4407,(R (R Z7231 u35 35) u99 99),Z685⟩,⟨(R u84 Z1431 84),Z5317,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5773 u127 127),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u64 Z3219 64),Z6476,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3568,Z6721,(R u65 Z27 65)⟩,⟨Z910,Z4622,Z7488,Z910⟩,⟨(R u1 Z1666 1),Z5446,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),Z5958,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3787,Z6869,(R u71 Z320 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4948,(R (R Z7752 u35 35) u99 99),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1911,Z5564,Z1911,Z1911⟩,⟨(R (R Z2740 u54 54) u61 61),Z6132,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z574 76),Z4232,(R (R Z7017 u35 35) u99 99),(R u76 Z574 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5218,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2074,Z5688,Z2074,Z2074⟩,⟨(R u121 Z2959 121),Z6350,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4458 u120 120),Z7269,(R u71 Z745 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5344,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z5794,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3318,Z6516,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,Z6763,(R u1 Z43 1)⟩,⟨(R u84 Z997 84),(R Z4663 u120 120),Z7541,(R u84 Z997 84)⟩,⟨Z1729,Z5483,Z1729,Z1729⟩,⟨(R (R Z2586 u54 54) u58 58),Z5996,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z364 71),Z3839,(R (R Z6910 u35 35) u99 99),(R u71 Z364 71)⟩,⟨Z1128,(R Z4988 u120 120),Z7806,Z1128⟩,⟨Z1951,(R (R Z5585 u120 120) u127 127),Z1951,Z1951⟩,⟨(R u126 Z2816 126),Z6188,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4303 u120 120),Z7074,(R u108 (R u76 Z591 76) 108)⟩,⟨Z1363,Z5261,Z1363,Z1363⟩,⟨(R u121 Z2119 121),(R Z5705 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),Z6392,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z791 76),Z4496,Z7320,(R u76 Z791 76)⟩,⟨(R u126 Z1539 126),Z5384,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2388 126),(R (R Z5815 u120 120) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z6562,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z3677,Z6791,(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R u84 Z1013 84),(R Z4691 u127 127),(R (R Z7615 u35 35) u99 99),(R u84 Z1013 84)⟩,⟨Z1834,(R Z5500 u120 120),Z1834,Z1834⟩,⟨(R Z2660 u99 99),Z6042,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u65 Z424 65),Z3915,Z6941,(R u65 Z424 65)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5036,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z1973,Z5630,Z1973,Z1973⟩,⟨(R (R Z2873 u120 120) u127 127),Z6236,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z647,Z4362,(R (R Z7153 u35 35) u99 99),Z647⟩,⟨Z1394,(R Z5297 u127 127),Z1394,Z1394⟩,⟨Z2202,Z5745,Z2202,Z2202⟩,⟨(R u108 Z3107 108),Z6432,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z825 1),Z4539,Z7361,(R u1 Z825 1)⟩,⟨Z1580,Z5408,Z1580,Z1580⟩,⟨Z2429,(R Z5840 u120 120),Z2429,Z2429⟩,⟨Z3428,Z6626,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3527,Z6688,(R u1 Z15 1)⟩,⟨(R u84 Z892 84),(R Z4587 u127 127),Z7448,(R u84 Z892 84)⟩,⟨Z1633,Z5432,Z1633,Z1633⟩,⟨(R u108 Z2493 108),(R Z5862 u127 127),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨Z288,Z3741,Z6847,Z288⟩,⟨Z1073,(R Z4730 u127 127),(R (R Z7734 u35 35) u99 99),Z1073⟩,⟨Z1893,Z5535,Z1893,Z1893⟩,⟨(R u84 Z2696 84),Z6094,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z509,(R Z4120 u127 127),Z6995,Z509⟩,⟨(R u121 Z1271 121),Z5202,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2042,(R Z5662 u127 127),Z2042,Z2042⟩,⟨(R u57 Z2947 57),Z6304,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z696,Z4416,Z7245,Z696⟩,⟨(R u84 Z1435 84),Z5322,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2285 108),Z5779,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3237 u61 61),Z6488,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,Z6728,(R u65 Z31 65)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z4639 u120 120),Z7503,(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u65 Z1695 65),Z5460,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z5968,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3803,Z6877,(R u71 Z325 71)⟩,⟨Z1108,Z4955,Z7757,Z1108⟩,⟨Z1921,Z5568,Z1921,Z1921⟩,⟨Z2749,(R (R Z6144 u35 35) u99 99),Z2749,Z2749⟩⟩,⟨⟨(R u76 Z578 76),(R Z4243 u120 120),(R (R Z7046 u35 35) u99 99),(R u76 Z578 76)⟩,⟨Z1336,Z5222,Z1336,Z1336⟩,⟨(R Z2080 u120 120),Z5693,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2963 121),Z6358,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4466 u127 127),(R (R Z7276 u35 35) u99 99),(R u71 Z751 71)⟩,⟨Z1484,(R Z5349 u120 120),Z1484,Z1484⟩,⟨Z2334,(R Z5799 u120 120),Z2334,Z2334⟩,⟨Z3322,Z6528,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3611,Z6769,(R u65 Z65 65)⟩,⟨(R u84 Z1001 84),Z4668,(R (R Z7571 u35 35) u99 99),(R u84 Z1001 84)⟩,⟨Z1752,Z5488,Z1752,Z1752⟩,⟨Z2607,Z6006,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z368 71),Z3858,Z6920,(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),Z4997,(R (R Z7821 u35 35) u99 99),(R u71 Z1165 71)⟩,⟨Z1955,Z5601,Z1955,Z1955⟩,⟨Z2826,Z6198,Z2826,Z2826⟩⟩,⟨⟨Z606,(R Z4311 u127 127),(R (R Z7100 u35 35) u99 99),Z606⟩,⟨Z1373,(R Z5276 u127 127),Z1373,Z1373⟩,⟨(R u121 Z2128 121),Z5715,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),Z6400,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z797 76),(R Z4504 u120 120),Z7333,(R u76 Z797 76)⟩,⟨(R u126 Z1545 126),(R Z5394 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2394 126),(R Z5822 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3382,(R (R Z6576 u35 35) u99 99),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3696,Z6806,(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1017 84),(R Z4700 u120 120),Z7644,(R u84 Z1017 84)⟩,⟨(R (R Z1842 u35 35) u44 44),Z5504,(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨(R Z2664 u99 99),Z6050,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨Z436,Z3967,Z6949,Z436⟩,⟨(R u84 Z1209 84),(R Z5041 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1977,Z5636,Z1977,Z1977⟩,⟨(R Z2877 u127 127),Z6248,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z652,(R Z4368 u127 127),Z7166,Z652⟩,⟨Z1407,Z5303,Z1407,Z1407⟩,⟨(R u108 Z2216 108),(R Z5752 u127 127),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6446,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4547,Z7375,(R u65 Z845 65)⟩,⟨Z1585,(R Z5412 u120 120),Z1585,Z1585⟩,⟨Z2440,(R Z5846 u127 127),Z2440,Z2440⟩,⟨Z3454,(R (R Z6636 u35 35) u99 99),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3534,Z6708,(R u65 Z19 65)⟩,⟨(R u84 Z901 84),Z4596,(R (R Z7454 u35 35) u99 99),(R u84 Z901 84)⟩,⟨Z1640,Z5436,Z1640,Z1640⟩,⟨(R u57 Z2509 57),(R Z5866 u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z294,Z3775,Z6857,Z294⟩,⟨Z1077,Z4924,(R (R Z7741 u35 35) u99 99),Z1077⟩,⟨Z1898,(R Z5550 u127 127),Z1898,Z1898⟩,⟨Z2706,Z6104,Z2706,Z2706⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z4211,Z7000,(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u121 Z1279 121),Z5206,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2053 u8 8),Z5672,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u121 Z2951 121),Z6318,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z702,Z4427,Z7255,Z702⟩,⟨(R u76 Z1439 76),(R Z5326 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u108 Z2289 108),(R Z5783 u120 120),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6496,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3585,(R (R Z6741 u35 35) u99 99),Z35⟩,⟨(R u84 Z945 84),(R Z4648 u127 127),Z7522,(R u84 Z945 84)⟩,⟨Z1712,Z5464,Z1712,Z1712⟩,⟨Z2556,Z5980,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z329 71),Z3809,Z6888,(R u71 Z329 71)⟩,⟨Z1116,(R Z4965 u127 127),Z7768,Z1116⟩,⟨Z1925,Z5573,Z1925,Z1925⟩,⟨Z2767,Z6164,Z2767,Z2767⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4251 u127 127),Z7059,(R u108 (R u76 Z582 76) 108)⟩,⟨Z1341,Z5239,Z1341,Z1341⟩,⟨(R u57 Z2086 57),(R Z5697 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6366,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),Z4474,Z7298,(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1496,Z5358,Z1496,Z1496⟩,⟨Z2344,Z5805,Z2344,Z2344⟩,⟨Z3337,Z6538,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,Z6774,(R u65 Z69 65)⟩,⟨(R u84 Z1005 84),Z4674,(R (R Z7590 u35 35) u99 99),(R u84 Z1005 84)⟩,⟨Z1760,Z5492,Z1760,Z1760⟩,⟨Z2612,Z6020,Z2612,Z2612⟩⟩,⟨⟨Z387,Z3863,(R (R Z6925 u35 35) u99 99),Z387⟩,⟨(R u71 Z1172 71),(R Z5011 u127 127),(R (R Z7826 u35 35) u99 99),(R u71 Z1172 71)⟩,⟨Z1962,Z5615,Z1962,Z1962⟩,⟨Z2833,Z6212,Z2833,Z2833⟩⟩,⟨⟨(R Z621 u15 15),Z4320,Z7128,(R Z621 u15 15)⟩,⟨Z1384,(R Z5284 u127 127),Z1384,Z1384⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5730,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z6412,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z801 76),(R Z4512 u127 127),Z7341,(R u76 Z801 76)⟩,⟨Z1554,(R Z5400 u120 120),Z1554,Z1554⟩,⟨Z2407,(R Z5832 u120 120),Z2407,Z2407⟩,⟨Z3388,Z6594,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3712,Z6817,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1021 84),(R Z4711 u120 120),Z7650,(R u84 Z1021 84)⟩,⟨Z1857,(R Z5508 u127 127),Z1857,Z1857⟩,⟨Z2668,Z6058,Z2668,Z2668⟩⟩,⟨⟨(R Z461 u12 12),Z4082,Z6968,(R Z461 u12 12)⟩,⟨Z1222,Z5047,Z1222,Z1222⟩,⟨(R u7 Z1992 7),Z5641,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z2886 64),Z6264,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z663,Z4380,Z7185,Z663⟩,⟨Z1421,(R Z5307 u120 120),Z1421,Z1421⟩,⟨(R u108 Z2269 108),(R Z5760 u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 Z3199 126),Z6454,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z854 65),Z4555,(R (R Z7382 u35 35) u99 99),(R u65 Z854 65)⟩,⟨(R Z1603 u127 127),(R (R Z5416 u120 120) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2451 u127 127),(R Z5850 u120 120),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3470,(R (R Z6648 u35 35) u99 99),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,Z6715,(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R Z4612 u120 120),(R (R Z7469 u35 35) u99 99),(R u84 Z905 84)⟩,⟨(R Z1656 u128 128),Z5441,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2521 57),(R (R Z5870 u120 120) u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z298,Z3782,(R (R Z6864 u35 35) u99 99),Z298⟩,⟨(R Z1097 u30 30),Z4932,Z7746,(R Z1097 u30 30)⟩,⟨Z1903,Z5557,Z1903,Z1903⟩,⟨(R Z2713 u120 120),Z6118,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u76 Z529 76),Z4224,(R (R Z7009 u35 35) u99 99),(R u76 Z529 76)⟩,⟨Z1290,Z5212,Z1290,Z1290⟩,⟨Z2058,(R Z5679 u127 127),Z2058,Z2058⟩,⟨(R u121 Z2955 121),Z6332,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4443,Z7263,(R u71 Z736 71)⟩,⟨Z1464,(R Z5337 u120 120),Z1464,Z1464⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5787 u120 120) u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z6506 u35 35) u99 99),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R (R Z6757 u35 35) u99 99),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),Z4654,Z7529,(R u84 Z952 84)⟩,⟨Z1723,Z5474,Z1723,Z1723⟩,⟨(R (R Z2581 u54 54) u58 58),Z5988,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z333 71),Z3830,Z6900,(R u71 Z333 71)⟩,⟨Z1124,(R Z4976 u120 120),(R (R Z7798 u35 35) u99 99),Z1124⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5581 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2803 126),Z6178,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4275,Z7068,(R u108 (R u76 Z587 76) 108)⟩,⟨Z1351,(R Z5246 u127 127),Z1351,Z1351⟩,⟨(R u57 Z2097 57),(R Z5701 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3020 57),(R (R Z6376 u35 35) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z4488,Z7308,(R (R Z784 u8 8) u12 12)⟩,⟨(R u126 Z1530 126),(R Z5379 u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2377 126),(R Z5810 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3355,Z6550,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3668,Z6780,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1009 84),(R Z4684 u120 120),Z7603,(R u84 Z1009 84)⟩,⟨Z1764,(R Z5496 u120 120),Z1764,Z1764⟩,⟨Z2631,Z6028,Z2631,Z2631⟩⟩,⟨⟨(R u65 Z415 65),Z3875,Z6936,(R u65 Z415 65)⟩,⟨Z1182,Z5023,Z7835,Z1182⟩,⟨Z1968,Z5623,Z1968,Z1968⟩,⟨(R Z2850 u23 23),Z6226,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨Z631,Z4344,(R (R Z7138 u35 35) u99 99),Z631⟩,⟨Z1390,Z5293,Z1390,Z1390⟩,⟨(R u108 Z2173 108),Z5738,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3071,(R (R Z6422 u35 35) u99 99),Z3071,Z3071⟩⟩,⟨⟨Z811,Z4527,(R (R Z7355 u35 35) u99 99),Z811⟩,⟨(R (R Z1574 u15 15) u23 23),Z5404,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2418,(R (R Z5836 u120 120) u127 127),Z2418,Z2418⟩,⟨Z3422,(R (R Z6602 u35 35) u99 99),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3718,Z6824,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1044 u23 23),(R Z4719 u127 127),(R (R Z7671 u35 35) u99 99),(R Z1044 u23 23)⟩,⟨(R u108 Z1862 108),Z5517,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2674,Z6066,Z2674,Z2674⟩⟩,⟨⟨(R u76 Z469 76),Z4095,(R (R Z6975 u35 35) u99 99),(R u76 Z469 76)⟩,⟨(R u57 Z1239 57),(R Z5051 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2012 71),(R Z5647 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2897,Z6276,Z2897,Z2897⟩⟩,⟨⟨Z680,Z4396,Z7209,Z680⟩,⟨(R u76 Z1426 76),(R (R Z5311 u120 120) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5769,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u126 Z3207 126),(R (R Z6466 u35 35) u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z881,Z4566,Z7406,Z881⟩,⟨Z1611,Z5423,Z1611,Z1611⟩,⟨(R u64 Z2462 64),(R Z5854 u120 120),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3498,Z6662,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,Z6680,(R u1 Z7 1)⟩,⟨(R Z888 u20 20),(R Z4580 u120 120),Z7444,(R Z888 u20 20)⟩,⟨(R u64 Z1616 64),Z5429,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u108 Z2487 108),(R Z5859 u127 127),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R Z269 u8 8),Z3737,(R (R Z6841 u35 35) u99 99),(R Z269 u8 8)⟩,⟨Z1067,(R (R Z4726 u120 120) u127 127),Z7696,Z1067⟩,⟨Z1883,Z5525,Z1883,Z1883⟩,⟨(R Z2689 u20 20),Z6080,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u76 Z480 76),Z4114,Z6992,(R u76 Z480 76)⟩,⟨(R u121 Z1265 121),(R Z5056 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2030,(R Z5652 u127 127),Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z6296,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z686,Z4408,Z7235,Z686⟩,⟨(R u76 Z1432 76),Z5318,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u108 Z2282 108),Z5774,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u64 Z3220 64),Z6482,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3569,Z6723,(R u65 Z28 65)⟩,⟨Z915,Z4623,(R (R Z7494 u35 35) u99 99),Z915⟩,⟨(R Z1680 u35 35),Z5447,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u121 Z2541 121),Z5960,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3789,Z6871,(R u71 Z321 71)⟩,⟨Z1103,Z4952,(R (R Z7753 u35 35) u99 99),Z1103⟩,⟨Z1914,(R Z5565 u127 127),Z1914,Z1914⟩,⟨(R (R Z2741 u54 54) u61 61),Z6134,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z575 76),Z4236,(R (R Z7020 u35 35) u99 99),(R u76 Z575 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5219 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2077 u120 120),Z5689,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2960 121),Z6352,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4460 u120 120),(R (R Z7272 u35 35) u99 99),(R u71 Z746 71)⟩,⟨Z1475,Z5345,Z1475,Z1475⟩,⟨Z2325,Z5796,Z2325,Z2325⟩,⟨Z3319,Z6522,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3608,Z6764,(R u1 Z44 1)⟩,⟨(R u84 Z998 84),(R Z4664 u120 120),(R (R Z7547 u35 35) u99 99),(R u84 Z998 84)⟩,⟨Z1743,Z5484,Z1743,Z1743⟩,⟨Z2589,Z5998,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z365 71),Z3840,Z6914,(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),Z4989,Z7809,(R u71 Z1158 71)⟩,⟨Z1952,(R Z5586 u127 127),Z1952,Z1952⟩,⟨(R u126 Z2818 126),Z6190,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4304 u120 120),(R (R Z7075 u35 35) u99 99),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1367,Z5270,Z1367,Z1367⟩,⟨(R u121 Z2121 121),(R (R Z5706 u120 120) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3031 57),Z6394,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z794,Z4499,(R (R Z7325 u35 35) u99 99),Z794⟩,⟨(R u126 Z1541 126),(R Z5387 u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2390 126),(R Z5816 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,Z6566,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z3679,Z6798,(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u84 Z1014 84),(R Z4692 u127 127),(R (R Z7616 u35 35) u99 99),(R u84 Z1014 84)⟩,⟨Z1837,Z5501,Z1837,Z1837⟩,⟨Z2661,Z6044,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z427 65),Z3931,Z6944,(R u65 Z427 65)⟩,⟨(R (R Z1206 u8 8) u23 23),Z5037,(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨Z1974,(R Z5631 u127 127),Z1974,Z1974⟩,⟨(R Z2874 u120 120),Z6240,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z649,Z4364,(R (R Z7155 u35 35) u99 99),Z649⟩,⟨Z1395,Z5299,Z1395,Z1395⟩,⟨(R (R Z2210 u35 35) u44 44),Z5748,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨(R u108 Z3117 108),Z6438,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u1 Z827 1),(R Z4542 u120 120),(R (R Z7363 u35 35) u99 99),(R u1 Z827 1)⟩,⟨Z1581,(R Z5409 u120 120),Z1581,Z1581⟩,⟨Z2431,(R Z5842 u127 127),Z2431,Z2431⟩,⟨Z3441,(R (R Z6630 u35 35) u99 99),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3530,Z6702,(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R Z4588 u127 127),Z7450,(R u84 Z894 84)⟩,⟨Z1634,Z5433,Z1634,Z1634⟩,⟨(R u108 Z2498 108),(R Z5863 u120 120),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z291,Z3754,(R (R Z6849 u35 35) u99 99),Z291⟩,⟨Z1074,(R Z4731 u127 127),Z7738,Z1074⟩,⟨Z1894,Z5544,Z1894,Z1894⟩,⟨Z2700,Z6098,Z2700,Z2700⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z4200,Z6996,(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u121 Z1274 121),Z5203,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2044,(R Z5669 u120 120),Z2044,Z2044⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6308,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z699,(R Z4420 u127 127),Z7249,Z699⟩,⟨(R u76 Z1436 76),Z5323,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5780 u120 120),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6490,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3581,Z6729,(R u65 Z32 65)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z4640 u120 120),Z7506,(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u65 Z1703 65),(R Z5461 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z5972,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3805,Z6881,(R u71 Z326 71)⟩,⟨Z1110,Z4957,Z7760,Z1110⟩,⟨Z1922,(R Z5569 u120 120),Z1922,Z1922⟩,⟨Z2755,Z6148,Z2755,Z2755⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4246,Z7054,(R u108 (R u76 Z579 76) 108)⟩,⟨Z1337,Z5227,Z1337,Z1337⟩,⟨(R Z2081 u120 120),Z5694,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2964 121),Z6360,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z754,(R Z4467 u127 127),Z7293,Z754⟩,⟨Z1485,Z5350,Z1485,Z1485⟩,⟨Z2336,Z5800,Z2336,Z2336⟩,⟨Z3325,Z6530,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,Z6770,(R u65 Z66 65)⟩,⟨(R u84 Z1002 84),(R Z4670 u127 127),Z7575,(R u84 Z1002 84)⟩,⟨Z1755,Z5489,Z1755,Z1755⟩,⟨Z2608,Z6008,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z369 71),Z3859,Z6922,(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R Z4999 u120 120),(R (R Z7822 u35 35) u99 99),(R u71 Z1167 71)⟩,⟨Z1957,(R Z5605 u120 120),Z1957,Z1957⟩,⟨Z2827,Z6200,Z2827,Z2827⟩⟩,⟨⟨Z609,(R Z4312 u127 127),Z7108,Z609⟩,⟨Z1375,Z5281,Z1375,Z1375⟩,⟨Z2131,(R Z5722 u120 120),Z2131,Z2131⟩,⟨(R u121 Z3046 121),Z6404,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z798,Z4507,Z7334,Z798⟩,⟨(R u126 Z1546 126),Z5395,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,Z5828,Z2401,Z2401⟩,⟨Z3384,Z6580,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3707,(R (R Z6811 u35 35) u99 99),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1018 84),Z4704,(R (R Z7645 u35 35) u99 99),(R u84 Z1018 84)⟩,⟨(R (R Z1843 u35 35) u44 44),(R Z5505 u127 127),(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,⟨(R Z2665 u99 99),Z6052,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z440,Z4056,Z6951,Z440⟩,⟨Z1210,Z5042,Z1210,Z1210⟩,⟨(R u7 Z1981 7),(R Z5637 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u64 Z2883 64),Z6252,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z653,Z4372,Z7176,Z653⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5304 u120 120),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u108 Z2221 108),Z5754,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6448,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4548,(R (R Z7377 u35 35) u99 99),(R u65 Z847 65)⟩,⟨Z1600,Z5413,Z1600,Z1600⟩,⟨(R Z2448 u127 127),(R Z5847 u120 120),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3456,(R (R Z6642 u35 35) u99 99),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,Z6710,(R u65 Z20 65)⟩,⟨(R u84 Z902 84),Z4598,(R (R Z7461 u35 35) u99 99),(R u84 Z902 84)⟩,⟨Z1649,Z5438,Z1649,Z1649⟩,⟨(R u57 Z2512 57),(R (R Z5867 u120 120) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z295,Z3776,Z6858,Z295⟩,⟨Z1079,Z4927,Z7742,Z1079⟩,⟨Z1899,Z5551,Z1899,Z1899⟩,⟨(R u84 Z2707 84),Z6108,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4215,Z7001,(R (R Z519 u3 3) u15 15)⟩,⟨(R u121 Z1280 121),(R Z5207 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2054 u8 8),Z5673,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u121 Z2952 121),(R (R Z6322 u35 35) u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z703,Z4436,Z7256,Z703⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5332,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2295,Z5784,Z2295,Z2295⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6498,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3586,Z6743,(R u1 Z36 1)⟩,⟨(R u84 Z947 84),Z4650,(R (R Z7524 u35 35) u99 99),(R u84 Z947 84)⟩,⟨Z1713,Z5469,Z1713,Z1713⟩,⟨Z2560,Z5982,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z330 71),Z3818,Z6891,(R u71 Z330 71)⟩,⟨Z1118,Z4966,(R (R Z7777 u35 35) u99 99),Z1118⟩,⟨Z1928,Z5577,Z1928,Z1928⟩,⟨Z2769,Z6168,Z2769,Z2769⟩⟩,⟨⟨(R u76 Z583 76),(R Z4252 u127 127),Z7060,(R u76 Z583 76)⟩,⟨Z1346,Z5243,Z1346,Z1346⟩,⟨(R u57 Z2089 57),Z5698,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6368,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),Z4475,Z7299,(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1497,Z5361,Z1497,Z1497⟩,⟨Z2345,(R Z5806 u127 127),Z2345,Z2345⟩,⟨Z3351,(R (R Z6542 u35 35) u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,Z6776,(R u65 Z70 65)⟩,⟨(R u84 Z1006 84),Z4676,Z7595,(R u84 Z1006 84)⟩,⟨Z1761,(R Z5493 u127 127),Z1761,Z1761⟩,⟨Z2613,Z6022,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z389 1),Z3864,Z6926,(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z5018 u120 120),(R (R Z7830 u35 35) u99 99),(R u71 Z1174 71)⟩,⟨Z1963,(R Z5616 u127 127),Z1963,Z1963⟩,⟨Z2836,Z6214,Z2836,Z2836⟩⟩,⟨⟨(R Z623 u15 15),Z4340,(R (R Z7130 u35 35) u99 99),(R Z623 u15 15)⟩,⟨Z1386,Z5288,Z1386,Z1386⟩,⟨(R (R Z2160 u44 44) u58 58),Z5733,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 Z3059 121),Z6414,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z803 76),Z4515,Z7342,(R u76 Z803 76)⟩,⟨Z1557,Z5401,Z1557,Z1557⟩,⟨Z2412,Z5833,Z2412,Z2412⟩,⟨Z3412,Z6596,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3713,Z6819,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1022 84),(R Z4712 u120 120),Z7651,(R u84 Z1022 84)⟩,⟨(R u108 Z1858 108),Z5512,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2669,Z6060,Z2669,Z2669⟩⟩,⟨⟨(R Z462 u12 12),Z4086,Z6972,(R Z462 u12 12)⟩,⟨(R u84 Z1225 84),(R Z5048 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1993 7),Z5643,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z2887 64),(R (R Z6266 u35 35) u99 99),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4383,(R (R Z7195 u35 35) u99 99),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1422 84),Z5308,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5765 u120 120),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u126 Z3204 126),Z6456,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z856 65),Z4562,Z7390,(R u65 Z856 65)⟩,⟨(R Z1604 u127 127),(R Z5417 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2452 u127 127),(R (R Z5851 u120 120) u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3471,(R (R Z6650 u35 35) u99 99),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,Z6716,(R u65 Z24 65)⟩,⟨(R u84 Z906 84),Z4614,(R (R Z7472 u35 35) u99 99),(R u84 Z906 84)⟩,⟨(R Z1657 u128 128),(R Z5442 u127 127),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2524 57),(R Z5871 u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23),Z3783,(R (R Z6866 u35 35) u99 99),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4934 u120 120),(R (R Z7748 u35 35) u99 99),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1905,Z5559,Z1905,Z1905⟩,⟨Z2719,Z6120,Z2719,Z2719⟩⟩,⟨⟨Z535,Z4226,Z7011,Z535⟩,⟨Z1302,Z5214,Z1302,Z1302⟩,⟨Z2061,Z5680,Z2061,Z2061⟩,⟨(R u121 Z2956 121),Z6340,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4452,(R (R Z7265 u35 35) u99 99),(R u71 Z739 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5341,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5788 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R (R Z6508 u35 35) u99 99),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,Z6758,(R u1 Z40 1)⟩,⟨Z958,Z4659,Z7530,Z958⟩,⟨Z1724,(R Z5478 u120 120),Z1724,Z1724⟩,⟨(R (R Z2582 u54 54) u58 58),Z5990,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),Z3833,Z6901,(R u71 Z361 71)⟩,⟨Z1125,(R Z4978 u127 127),(R (R Z7800 u35 35) u99 99),Z1125⟩,⟨(R (R Z1948 u46 46) u54 54),Z5582,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z6180,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4279,Z7069,(R u108 (R u76 Z588 76) 108)⟩,⟨Z1355,Z5251,Z1355,Z1355⟩,⟨(R u57 Z2099 57),(R Z5702 u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3021 57),Z6380,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z787,Z4491,(R (R Z7313 u35 35) u99 99),Z787⟩,⟨(R u126 Z1533 126),Z5380,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2380 126),(R Z5811 u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3357,Z6552,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3671,Z6785,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),Z4686,(R (R Z7605 u35 35) u99 99),(R u84 Z1010 84)⟩,⟨Z1818,Z5497,Z1818,Z1818⟩,⟨(R Z2634 u35 35),Z6032,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u65 Z418 65),Z3880,Z6937,(R u65 Z418 65)⟩,⟨Z1197,(R Z5026 u120 120),Z7841,Z1197⟩,⟨Z1969,Z5625,Z1969,Z1969⟩,⟨Z2863,Z6228,Z2863,Z2863⟩⟩,⟨⟨Z632,Z4352,(R (R Z7145 u35 35) u99 99),Z632⟩,⟨Z1391,Z5294,Z1391,Z1391⟩,⟨(R u108 Z2177 108),(R Z5740 u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u64 Z3089 64),(R (R Z6424 u35 35) u99 99),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4528,Z7357,(R u1 Z814 1)⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z5405 u120 120),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨(R Z2423 u15 15),(R Z5837 u127 127),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3424,(R (R Z6604 u35 35) u99 99),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3719,Z6827,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1046 u23 23),(R Z4720 u127 127),(R (R Z7672 u35 35) u99 99),(R Z1046 u23 23)⟩,⟨(R Z1867 u99 99),(R Z5518 u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2677,Z6068,Z2677,Z2677⟩⟩,⟨⟨Z473,Z4096,Z6976,Z473⟩,⟨(R u57 Z1242 57),Z5052,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2013 71),Z5648,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u64 Z2898 64),Z6284,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z681,Z4399,Z7212,Z681⟩,⟨Z1427,(R Z5312 u127 127),Z1427,Z1427⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5770,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u126 Z3208 126),(R (R Z6468 u35 35) u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z882,Z4572,Z7411,Z882⟩,⟨Z1612,Z5424,Z1612,Z1612⟩,⟨Z2463,Z5855,Z2463,Z2463⟩,⟨Z3500,Z6664,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3519,Z6682,(R u1 Z12 1)⟩,⟨(R Z890 u20 20),Z4583,Z7445,(R Z890 u20 20)⟩,⟨Z1623,(R Z5430 u127 127),Z1623,Z1623⟩,⟨Z2489,(R Z5860 u120 120),Z2489,Z2489⟩⟩,⟨⟨(R Z270 u8 8),Z3738,Z6842,(R Z270 u8 8)⟩,⟨Z1070,(R (R Z4727 u120 120) u127 127),(R (R Z7698 u35 35) u99 99),Z1070⟩,⟨Z1885,(R Z5531 u127 127),Z1885,Z1885⟩,⟨(R Z2691 u20 20),Z6090,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z491,Z4116,Z6993,Z491⟩,⟨(R u121 Z1268 121),Z5193,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2036,(R Z5660 u120 120),Z2036,Z2036⟩,⟨(R u57 Z2945 57),Z6298,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z689,(R Z4411 u120 120),Z7238,Z689⟩,⟨Z1433,Z5319,Z1433,Z1433⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z5776 u120 120),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u64 Z3221 64),Z6484,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3570,(R (R Z6724 u35 35) u99 99),(R u65 Z29 65)⟩,⟨Z917,Z4624,Z7498,Z917⟩,⟨(R u65 Z1692 65),Z5452,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z5962,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3800,Z6872,(R u71 Z322 71)⟩,⟨Z1105,Z4953,Z7754,Z1105⟩,⟨Z1919,Z5566,Z1919,Z1919⟩,⟨(R (R Z2743 u54 54) u61 61),Z6136,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4239,Z7026,(R u108 (R u76 Z576 76) 108)⟩,⟨Z1322,Z5220,Z1322,Z1322⟩,⟨Z2078,(R Z5690 u120 120),Z2078,Z2078⟩,⟨(R u121 Z2961 121),Z6354,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4462,(R (R Z7273 u35 35) u99 99),(R u71 Z748 71)⟩,⟨Z1476,Z5347,Z1476,Z1476⟩,⟨Z2330,Z5797,Z2330,Z2330⟩,⟨Z3320,Z6524,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3609,Z6767,(R u65 Z62 65)⟩,⟨(R u84 Z999 84),Z4666,(R (R Z7550 u35 35) u99 99),(R u84 Z999 84)⟩,⟨Z1744,Z5486,Z1744,Z1744⟩,⟨Z2598,(R (R Z6002 u35 35) u99 99),Z2598,Z2598⟩⟩,⟨⟨(R u71 Z366 71),Z3841,Z6918,(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R Z4990 u127 127),Z7815,(R u71 Z1161 71)⟩,⟨Z1953,(R Z5595 u120 120),Z1953,Z1953⟩,⟨(R Z2821 u120 120),Z6192,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u76 Z593 76),Z4308,Z7081,(R u76 Z593 76)⟩,⟨Z1368,(R Z5274 u120 120),Z1368,Z1368⟩,⟨(R u121 Z2125 121),(R Z5707 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),Z6396,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z795 76),(R Z4502 u120 120),Z7329,(R u76 Z795 76)⟩,⟨(R u126 Z1542 126),Z5388,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2391 126),Z5817,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3376,Z6568,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),Z3689,(R (R Z6799 u35 35) u99 99),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1015 84),Z4696,Z7633,(R u84 Z1015 84)⟩,⟨(R (R Z1839 u35 35) u44 44),(R Z5502 u127 127),(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R Z2662 u99 99),Z6046,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u65 Z430 65),Z3947,Z6946,(R u65 Z430 65)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5039 u120 120),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨Z1975,Z5634,Z1975,Z1975⟩,⟨(R (R Z2875 u120 120) u127 127),Z6244,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z650,(R Z4366 u127 127),(R (R Z7156 u35 35) u99 99),Z650⟩,⟨Z1398,(R Z5300 u120 120),Z1398,Z1398⟩,⟨(R Z2212 u44 44),(R Z5750 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3119 u128 128),Z6440,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4543 u120 120),(R (R Z7370 u35 35) u99 99),(R u65 Z840 65)⟩,⟨Z1582,Z5410,Z1582,Z1582⟩,⟨Z2432,Z5843,Z2432,Z2432⟩,⟨Z3443,(R (R Z6632 u35 35) u99 99),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3531,Z6704,(R u1 Z17 1)⟩,⟨Z897,Z4594,Z7451,Z897⟩,⟨Z1637,Z5434,Z1637,Z1637⟩,⟨(R Z2504 u128 128),Z5864,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z292,Z3756,Z6855,Z292⟩,⟨Z1075,(R Z4732 u127 127),Z7739,Z1075⟩,⟨Z1895,Z5547,Z1895,Z1895⟩,⟨(R u84 Z2701 84),Z6100,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z4204,Z6998,(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u121 Z1276 121),Z5204,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2047,Z5670,Z2047,Z2047⟩,⟨(R u121 Z2949 121),Z6312,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z700,Z4422,(R (R Z7250 u35 35) u99 99),Z700⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5324 u120 120),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5781,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6492,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3582,Z6736,(R u65 Z33 65)⟩,⟨(R (R Z943 u3 3) u23 23),Z4644,Z7509,(R (R Z943 u3 3) u23 23)⟩,⟨(R u65 Z1704 65),Z5462,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),Z5974,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3806,Z6883,(R u71 Z327 71)⟩,⟨Z1114,Z4961,Z7762,Z1114⟩,⟨Z1923,Z5570,Z1923,Z1923⟩,⟨Z2761,Z6152,Z2761,Z2761⟩⟩,⟨⟨(R u76 Z580 76),Z4247,Z7055,(R u76 Z580 76)⟩,⟨Z1339,Z5231,Z1339,Z1339⟩,⟨(R Z2082 u120 120),(R Z5695 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6362,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z758,(R Z4468 u127 127),Z7294,Z758⟩,⟨Z1487,(R Z5351 u127 127),Z1487,Z1487⟩,⟨Z2339,(R Z5801 u127 127),Z2339,Z2339⟩,⟨Z3326,Z6532,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,Z6771,(R u65 Z67 65)⟩,⟨(R u84 Z1003 84),(R Z4671 u127 127),Z7578,(R u84 Z1003 84)⟩,⟨Z1757,Z5490,Z1757,Z1757⟩,⟨Z2610,Z6010,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z370 71),Z3861,Z6923,(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),Z5000,(R (R Z7824 u35 35) u99 99),(R u71 Z1169 71)⟩,⟨Z1960,Z5606,Z1960,Z1960⟩,⟨Z2828,(R (R Z6206 u35 35) u99 99),Z2828,Z2828⟩⟩,⟨⟨Z618,Z4316,(R (R Z7111 u35 35) u99 99),Z618⟩,⟨Z1378,(R Z5282 u120 120),Z1378,Z1378⟩,⟨Z2136,Z5723,Z2136,Z2136⟩,⟨(R u121 Z3047 121),Z6406,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z799,Z4508,(R (R Z7336 u35 35) u99 99),Z799⟩,⟨Z1547,Z5398,Z1547,Z1547⟩,⟨Z2402,(R Z5829 u120 120),Z2402,Z2402⟩,⟨Z3385,Z6584,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3708,Z6812,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1019 84),(R Z4707 u127 127),Z7647,(R u84 Z1019 84)⟩,⟨(R Z1844 u44 44),(R Z5506 u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2666,Z6054,Z2666,Z2666⟩⟩,⟨⟨Z459,Z4072,(R (R Z6952 u35 35) u99 99),Z459⟩,⟨(R u84 Z1213 84),(R Z5044 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1986 7),Z5639,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2884,Z6256,Z2884,Z2884⟩⟩,⟨⟨Z654,Z4375,Z7178,Z654⟩,⟨(R (R Z1419 u12 12) u20 20),Z5305,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u108 Z2222 108),(R Z5758 u120 120),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 Z3197 126),Z6450,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4551 u127 127),(R (R Z7378 u35 35) u99 99),(R u65 Z849 65)⟩,⟨(R Z1601 u127 127),(R Z5414 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2449,Z5848,Z2449,Z2449⟩,⟨Z3458,(R (R Z6644 u35 35) u99 99),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z6712,(R u65 Z21 65)⟩,⟨(R u84 Z903 84),Z4599,Z7463,(R u84 Z903 84)⟩,⟨(R Z1654 u128 128),Z5439,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2515 57),(R Z5868 u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z296,Z3778,Z6860,Z296⟩,⟨Z1082,Z4928,Z7743,Z1082⟩,⟨Z1900,Z5552,Z1900,Z1900⟩,⟨(R u84 Z2708 84),Z6112,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u76 Z522 76),Z4216,(R (R Z7002 u35 35) u99 99),(R u76 Z522 76)⟩,⟨Z1282,Z5208,Z1282,Z1282⟩,⟨(R Z2055 u8 8),(R Z5677 u120 120),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u121 Z2953 121),(R (R Z6324 u35 35) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z704,Z4440,(R (R Z7258 u35 35) u99 99),Z704⟩,⟨Z1447,Z5333,Z1447,Z1447⟩,⟨Z2310,(R Z5785 u127 127),Z2310,Z2310⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6500,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3587,Z6749,(R u1 Z37 1)⟩,⟨(R u84 Z948 84),Z4651,Z7525,(R u84 Z948 84)⟩,⟨Z1714,(R Z5470 u120 120),Z1714,Z1714⟩,⟨Z2563,Z5984,Z2563,Z2563⟩⟩,⟨⟨(R u71 Z331 71),Z3823,Z6892,(R u71 Z331 71)⟩,⟨Z1119,Z4968,(R (R Z7779 u35 35) u99 99),Z1119⟩,⟨Z1931,(R Z5578 u120 120),Z1931,Z1931⟩,⟨Z2770,Z6172,Z2770,Z2770⟩⟩,⟨⟨(R u76 Z584 76),Z4260,(R (R Z7061 u35 35) u99 99),(R u76 Z584 76)⟩,⟨Z1347,(R Z5244 u120 120),Z1347,Z1347⟩,⟨(R u57 Z2091 57),(R Z5699 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3018,Z6370,Z3018,Z3018⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),Z4486,(R (R Z7300 u35 35) u99 99),(R (R Z782 u8 8) u15 15)⟩,⟨Z1498,(R Z5370 u120 120),Z1498,Z1498⟩,⟨Z2346,(R Z5808 u120 120),Z2346,Z2346⟩,⟨Z3352,(R (R Z6544 u35 35) u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,Z6777,(R u65 Z71 65)⟩,⟨(R u84 Z1007 84),(R Z4682 u120 120),Z7596,(R u84 Z1007 84)⟩,⟨Z1762,Z5494,Z1762,Z1762⟩,⟨Z2620,Z6024,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z392 1),Z3866,Z6932,(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R Z5020 u127 127),(R (R Z7831 u35 35) u99 99),(R u71 Z1175 71)⟩,⟨Z1965,Z5618,Z1965,Z1965⟩,⟨Z2837,Z6216,Z2837,Z2837⟩⟩,⟨⟨(R Z625 u15 15),Z4342,Z7132,(R Z625 u15 15)⟩,⟨Z1388,Z5290,Z1388,Z1388⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5735 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z6416,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z804,Z4519,Z7353,Z804⟩,⟨Z1560,(R Z5402 u127 127),Z1560,Z1560⟩,⟨Z2413,(R Z5834 u127 127),Z2413,Z2413⟩,⟨Z3413,Z6598,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3715,(R (R Z6822 u35 35) u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,Z4715,Z7659,Z1023⟩,⟨(R u108 Z1859 108),Z5513,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2671,Z6062,Z2671,Z2671⟩⟩,⟨⟨(R Z464 u12 12),Z4087,Z6973,(R Z464 u12 12)⟩,⟨(R Z1232 u120 120),Z5049,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1997 7),(R Z5644 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2888,(R (R Z6268 u35 35) u99 99),Z2888,Z2888⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4387,Z7203,(R (R Z677 u30 30) u46 46)⟩,⟨Z1424,(R Z5309 u127 127),Z1424,Z1424⟩,⟨(R u108 Z2274 108),Z5766,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3205 126),Z6460,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z859,Z4563,Z7398,Z859⟩,⟨(R Z1605 u127 127),Z5418,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2453 u127 127),(R Z5852 u127 127),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3472,(R (R Z6652 u35 35) u99 99),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,Z6717,(R u65 Z25 65)⟩,⟨Z908,Z4615,Z7474,Z908⟩,⟨(R Z1658 u128 128),Z5444,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2525 57),(R (R Z5872 u120 120) u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3784,(R (R Z6867 u35 35) u99 99),(R u71 Z318 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4936 u127 127),(R (R Z7749 u35 35) u99 99),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1908,Z5562,Z1908,Z1908⟩,⟨Z2731,Z6124,Z2731,Z2731⟩⟩,⟨⟨Z545,Z4227,Z7014,Z545⟩,⟨(R (R Z1310 u30 30) u58 58),Z5215,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2067,(R Z5686 u127 127),Z2067,Z2067⟩,⟨(R u121 Z2957 121),Z6342,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4455,Z7266,(R u71 Z740 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5342,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5789,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6512,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,Z6759,(R u1 Z41 1)⟩,⟨Z961,Z4660,Z7533,Z961⟩,⟨Z1726,Z5479,Z1726,Z1726⟩,⟨(R Z2584 u58 58),Z5992,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z362 71),Z3835,Z6903,(R u71 Z362 71)⟩,⟨Z1126,Z4983,(R (R Z7801 u35 35) u99 99),Z1126⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5583 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z6182,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z589 76),Z4291,Z7072,(R u76 Z589 76)⟩,⟨Z1358,(R Z5255 u120 120),Z1358,Z1358⟩,⟨(R u121 Z2115 121),Z5703,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z6382,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z788,Z4492,Z7314,Z788⟩,⟨(R u126 Z1535 126),(R Z5381 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2382 126),Z5812,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3359,Z6558,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3674,(R (R Z6786 u35 35) u99 99),Z141⟩,⟨(R u84 Z1011 84),Z4687,(R (R Z7612 u35 35) u99 99),(R u84 Z1011 84)⟩,⟨Z1830,(R Z5498 u127 127),Z1830,Z1830⟩,⟨Z2635,Z6036,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z421 65),Z3881,Z6938,(R u65 Z421 65)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5027,Z7846,(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z1971,Z5628,Z1971,Z1971⟩,⟨Z2864,Z6230,Z2864,Z2864⟩⟩,⟨⟨Z635,(R Z4358 u120 120),Z7147,Z635⟩,⟨Z1392,(R Z5295 u120 120),Z1392,Z1392⟩,⟨Z2187,Z5741,Z2187,Z2187⟩,⟨(R (R Z3095 u44 44) u58 58),Z6428,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u1 Z817 1),Z4531,Z7359,(R u1 Z817 1)⟩,⟨(R (R Z1578 u15 15) u23 23),Z5406,(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R Z2425 u15 15),Z5838,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3425,Z6610,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z247,Z3722,Z6829,Z247⟩,⟨(R Z1049 u23 23),(R Z4722 u120 120),Z7688,(R Z1049 u23 23)⟩,⟨Z1871,Z5519,Z1871,Z1871⟩,⟨Z2678,Z6070,Z2678,Z2678⟩⟩,⟨⟨(R u76 Z477 76),Z4099,Z6979,(R u76 Z477 76)⟩,⟨(R u57 Z1248 57),(R Z5053 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2018 71),(R Z5649 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2901 u54 54),Z6288,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨Z683,Z4400,Z7214,Z683⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5315,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u108 Z2279 108),(R Z5771 u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3209 126),Z6472,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z884,Z4575,(R (R Z7416 u35 35) u99 99),Z884⟩,⟨(R u64 Z1613 64),Z5426,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u64 Z2474 64),(R Z5856 u127 127),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3501,Z6668,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37416 ok37416)
