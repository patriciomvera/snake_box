import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s40911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 7305793441184017317910) (lf 57349)) (node (lf 88859811120685952419553286) (lf 1035953267949748324) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14161600707) (lf 9150566939844758159404) (lf 14161600707) (lf 14161600707)) (node (lf 14967038159) (lf 6789068426640514777096) (lf 14967038159) (lf 14967038159))) (node (node (lf 42334217805837) (lf 3457357) (lf 107757508788256) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 117659824472116) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933703852041) (lf 7379562422871689527354) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454243913) (lf 7305703361494888349704) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12013723795) (lf 3219847) (lf 8781478932684030279718) (lf 12013723795)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 9150566962934502342742) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 747674506507845644) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120956816408724) (lf 94566456066059) (lf 999906876395864132) (lf 120956816408724)) (node (lf 136351858475188) (lf 100064014286888) (lf 136351858475188) (lf 136351858475188)) (node (lf 135804116066455) (lf 1103483074781839396) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523735135) (lf 81369229426708) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1335431) (lf 3506477) (lf 765696601867157530) (lf 1335431)) (node (lf 31338833174537) (lf 136348771008632) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840311491) (lf 8855301945472603127860) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 8191029983444245594120) (lf 15369789603) (lf 15369789603))) (node (node (lf 253963) (lf 3490135) (lf 7305658340891777351716) (lf 253963)) (node (lf 16040468655) (lf 131953610063926) (lf 16040468655) (lf 16040468655)) (node (lf 99739700883462732043010058) (lf 9150539929242110165056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751488355205487591464) (lf 7969876220142187741192) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 116560313360530) (lf 13422878792) (lf 972868785957175334) (lf 116560313360530)) (node (lf 34638441930791) (lf 16644030584) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134467) (lf 1103463281693196296) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 6494001588452941152268) (lf 2023669) (lf 2023669))) (node (node (lf 12819095707) (lf 1116992771199516683) (lf 1071975465952804952) (lf 12819095707)) (node (lf 102816283967642) (lf 1035937872303685672) (lf 102816283967642) (lf 102816283967642)) (node (lf 136903762043093) (lf 1103483075587145776) (lf 136903762043093) (lf 136903762043093)) (node (lf 3514795) (lf 7231916391796985692180) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 7305658335394219212826) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 11543085096) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98531217821735768226848774) (lf 9150666023434607001652) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099008066820260036) (lf 74773770272776) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1433735) (lf 3318163) (lf 7305766427282834440228) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 119859653066816) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1495239061920104460) (lf 9150503904843137646664) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1941733) (lf 5682263784414951669772) (lf 1941733) (lf 1941733))) (node (node (lf 963870386419851398) (lf 1106046) (lf 891809490222497840) (lf 963870386419851398)) (node (lf 105015642841255) (lf 8855301932278463594524) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510599237829) (lf 1103489670241091596) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523817079) (lf 7453340366678639755276) (lf 8523817079) (lf 8523817079))) (node (node (lf 11476967587) (lf 1035933476472012864) (lf 11476967587) (lf 11476967587)) (node (lf 106115691405471) (lf 125352782102568) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610379350171) (lf 134703328591940) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244303) (lf 891794095449096212) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205152083120300038) (lf 3342661) (lf 972862188887408666) (lf 9740205152083120300038)) (node (lf 1351106279510458404) (lf 102266124582956) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933166964805) (lf 9150503894947532996662) (lf 48933166964805) (lf 48933166964805)) (node (lf 127008828350631) (lf 7010510420318724866056) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436219409) (lf 3260783) (lf 6789167522324991524902) (lf 5436219409)) (node (lf 1080969475564863632) (lf 117661435084876) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5436465227) (lf 1026932873683042380) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291503) (lf 5682272791614206427148) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 120409073901723) (lf 109960491499560) (lf 999900279326097464) (lf 120409073901723)) (node (lf 66524279136309) (lf 1026915279751708712) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511405016791359471638) (lf 1103503964429336596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1117028512710705334) (lf 675621314945531924) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 88255274378863047984037892) (lf 1035937874518523976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362477601) (lf 819749698637578284) (lf 4362477601) (lf 4362477601)) (node (lf 1810637) (lf 6272523563778688778248) (lf 1810637) (lf 1810637)) (node (lf 3195163) (lf 6272631657866327261206) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548869) (lf 3326247) (lf 891795194960723990) (lf 548869)) (node (lf 819750800901554310) (lf 1117018061242564708) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8338874188302428700867) (lf 1026915281496997932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1004422578034032798) (lf 666607517010395144) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 81000834017453136398098442) (lf 3211601) (lf 909835981346619424) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 131953475846196) (lf 3288719399) (lf 3288719399)) (node (lf 99135754527523827993837576) (lf 900822188511789114) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 57731273269289) (lf 7231952413996934955016) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7748434236364146507923) (lf 10470088732) (lf 855775195645329446) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 125358956118106) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12396716465226540187664) (lf 1026940570264436826) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507192107185) (lf 855760899175350284) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302559) (lf 864790093830291508) (lf 972886377069412422) (lf 1302559)) (node (lf 34638576050203) (lf 918839882200645672) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076770979996205891734) (lf 1103492970386636836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040505) (lf 6789140490831622602772) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1597579) (lf 3244337) (lf 84667764310042) (lf 1597579)) (node (lf 57727649128485) (lf 100066027552796) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377247941) (lf 9150503893848021368884) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859779) (lf 6125012661583527231496) (lf 1859779) (lf 1859779))) (node (node (lf 647199) (lf 3277145) (lf 8781397866791225835556) (lf 647199)) (node (lf 12819226791) (lf 109963645616186) (lf 12819226791) (lf 12819226791)) (node (lf 120410416455883) (lf 8486484164185122619456) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906660523) (lf 7969885227341442498568) (lf 15906660523) (lf 15906660523))) (node (node (lf 10256632915856606773254) (lf 14227767307) (lf 792726999885283370) (lf 10256632915856606773254)) (node (lf 65424633159703) (lf 1026906483658653724) (lf 65424633159703) (lf 65424633159703)) (node (lf 8043744303020015894674) (lf 1103483072902791176) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 7010528436916257636364) (lf 2023651) (lf 2023651))) (node (node (lf 14966841503) (lf 981886982677020730) (lf 14966841503) (lf 14966841503)) (node (lf 69823350956091) (lf 954875276826345512) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368585) (lf 134701986414640) (lf 14564368585) (lf 14564368585)) (node (lf 3227913) (lf 7010591491709087449108) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 3506491) (lf 7453250302382673575962) (lf 188423)) (node (lf 11745468587) (lf 13422362664) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 7822257256844736544822) (lf 127008023060679) (lf 127008023060679)) (node (lf 1099008066820014244) (lf 6789140484234552836104) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1695919) (lf 3391845) (lf 7305793448880598712356) (lf 1695919)) (node (lf 106114751783085) (lf 136352327729216) (lf 106114751783085) (lf 106114751783085)) (node (lf 112713566560397) (lf 8486529204579442917448) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 6272559594774731063308) (lf 16175177933) (lf 16175177933))) (node (node (lf 50031738740763) (lf 819740903416971292) (lf 7969849224932702535736) (lf 50031738740763)) (node (lf 135802505322663) (lf 900805695837372444) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406084) (lf 134699570495500) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800679) (lf 7969876222341210996748) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013854883) (lf 105562176995392) (lf 12013854883) (lf 12013854883)) (node (lf 105015911309471) (lf 1117024657037197352) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245001371) (lf 134703731048522) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 81370840432660) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13422952585) (lf 3260743) (lf 91264834125856) (lf 13422952585)) (node (lf 97318390292645) (lf 119858310889516) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874311) (lf 8043744286519220420662) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805189808295) (lf 7969741112153366380552) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 96766755176584) (lf 3482023) (lf 765703203097755686) (lf 96766755176584)) (node (lf 3557187619) (lf 131955086458956) (lf 3557187619) (lf 3557187619)) (node (lf 5302214727) (lf 1080976069211586636) (lf 5302214727) (lf 5302214727)) (node (lf 13503584176538181550126) (lf 675616915288408076) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 8043618172539944263818) (lf 125353654517800) (lf 891817185193279550) (lf 8043618172539944263818)) (node (lf 35737953542185) (lf 819754091852234792) (lf 35737953542185) (lf 35737953542185)) (node (lf 122610110881991) (lf 134700241584150) (lf 122610110881991) (lf 122610110881991)) (node (lf 66527500640313) (lf 6789095454835348815892) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 125906229502117) (lf 1117002668079775816) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953567408) (lf 9150449846254446313516) (lf 12953567408) (lf 12953567408)) (node (lf 14832738461) (lf 7231754255613330292744) (lf 14832738461) (lf 14832738461)) (node (lf 3326235) (lf 7010510428015306260502) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 286731) (lf 3162411) (lf 909809595080851478) (lf 286731)) (node (lf 8486322024707295297670) (lf 126453166358630) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042054213) (lf 1116987274044571692) (lf 55531042054213) (lf 55531042054213)) (node (lf 1818844) (lf 5682272789415183171592) (lf 1818844) (lf 1818844))) (node (node (lf 112711552966797) (lf 3342673) (lf 111057654333472) (lf 112711552966797)) (node (lf 4228243499) (lf 105565330604086) (lf 4228243499) (lf 4228243499)) (node (lf 119310502109321) (lf 1116994970625966138) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500738633) (lf 7231979435594699227144) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10182981046450943836164) (lf 1138728) (lf 8191237165519779430438) (lf 10182981046450943836164)) (node (lf 99517816152213) (lf 131956697071716) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107603027) (lf 9150621013826612281444) (lf 6107603027) (lf 6107603027)) (node (lf 16175186096) (lf 76972793528332) (lf 16175186096) (lf 16175186096))) (node (node (lf 6375612447) (lf 98965375664180) (lf 999907975907491910) (lf 6375612447)) (node (lf 11584834533905444192282) (lf 1035933474257109032) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 48934106603593) (lf 134701181108260) (lf 48934106603593) (lf 48934106603593)) (node (lf 991297) (lf 8191093040436098662420) (lf 991297) (lf 991297)))) (node (node (node (lf 873787397950750854) (lf 3375413) (lf 6272631660065350516762) (lf 873787397950750854)) (node (lf 31339370061833) (lf 116558702215196) (lf 31339370061833) (lf 31339370061833)) (node (lf 1026937276964839618) (lf 963869284760207412) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1603338648727339076) (lf 7305604282303086018568) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1187975) (lf 3440987) (lf 6789194542823244169252) (lf 1187975)) (node (lf 35737416622125) (lf 126456320278586) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698537163) (lf 8486529200181396406336) (lf 14698537163) (lf 14698537163)) (node (lf 16040681643) (lf 909801898499457032) (lf 16040681643) (lf 16040681643))) (node (node (lf 84023517546408279781031942) (lf 15301640203) (lf 972870984980430890) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 8412490002516081475612) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531272257522516036) (lf 134699302060040) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1859763) (lf 7231916387398939181068) (lf 1859763) (lf 1859763))) (node (node (lf 10625612834976808796176) (lf 1116994970222805003) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 34638576148527) (lf 1026937269984591912) (lf 34638576148527) (lf 34638576148527)) (node (lf 1117012018962530504) (lf 1103492971728814136) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3178765) (lf 828743702276407316) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1237127) (lf 3309887) (lf 8191210137324945391642) (lf 1237127)) (node (lf 12550758563) (lf 14630469672) (lf 12550758563) (lf 12550758563)) (node (lf 127008023109831) (lf 8043645207327418089526) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273252903) (lf 7453223270889304653832) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731789) (lf 3539301) (lf 891802891542118436) (lf 2214731789)) (node (lf 132504104607917) (lf 117661166649416) (lf 132504104607917) (lf 132504104607917)) (node (lf 130305886822541) (lf 1035937873914544200) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 7231790286609372577804) (lf 15906480301) (lf 15906480301))) (node (node (lf 85232590957989897410068490) (lf 94567328481320) (lf 882806689014251576) (lf 85232590957989897410068490)) (node (lf 9076653869361651925158) (lf 9150548916650155622428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834291348) (lf 1103472078591655956) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798647) (lf 8781559983183671934988) (lf 7986798647) (lf 7986798647))) (node (node (lf 8338730055520019054755) (lf 954873081225707592) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 864796144299262110) (lf 7084360466799689891884) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 999920078253801626) (lf 134704670769240) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326229) (lf 6051225692985136201750) (lf 3326229) (lf 3326229)))) (node (node (node (lf 352267) (lf 3457353) (lf 96762392346656) (lf 352267)) (node (lf 130303739125925) (lf 136350985551916) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 9150566945342316298294) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108012517094375590) (lf 6494019600652427411464) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3422724115) (lf 3539315) (lf 7010591501604692099110) (lf 3422724115)) (node (lf 12148170915) (lf 119860995244116) (lf 12148170915) (lf 12148170915)) (node (lf 7449731143) (lf 9150566961834990714964) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058063) (lf 6272586616372495335436) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 18143888236565) (lf 131950724382760) (lf 999903577860980798) (lf 18143888236565)) (node (lf 11511056563710617616424) (lf 1026919677798285352) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 119311441649815) (lf 134700510019610) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905708437688) (lf 693635711844433940) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1026919682631049378) (lf 1080976068271767563) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4765294659) (lf 8412634126500250615852) (lf 4765294659) (lf 4765294659)) (node (lf 12913288357382577635406) (lf 8190984947447971807240) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3178785) (lf 7305703369191469744150) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548899) (lf 3375405) (lf 999881587628425238) (lf 548899)) (node (lf 57727112241189) (lf 131949851967499) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943860034904068) (lf 8855256909476329340980) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6913040483) (lf 7231799291609604079624) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046286980976582794) (lf 3473749) (lf 130849266532384) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 117659958689846) (lf 7449600047) (lf 7449600047)) (node (lf 972888033719779464) (lf 900825487046672448) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66528037642281) (lf 855758702970912776) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117110136283283) (lf 12214951990) (lf 8191246172719034187814) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 136354877866086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698586323) (lf 1117018060370149476) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 7010501415318493364236) (lf 811091) (lf 811091))) (node (node (lf 4228112407) (lf 981884783653765174) (lf 972888577166475338) (lf 4228112407)) (node (lf 102816351084699) (lf 918844280247222312) (lf 102816351084699) (lf 102816351084699)) (node (lf 1549287205854937160) (lf 134701315129382) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3252619) (lf 6789149498030877360148) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 3506485) (lf 738675008263716890) (lf 4630585349)) (node (lf 89464347826477860678582308) (lf 126454307012636) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 56630687948871) (lf 8855464075059188760628) (lf 56630687948871) (lf 56630687948871)) (node (lf 1603338648727093284) (lf 747672307484590088) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1302667) (lf 3211615) (lf 7969786163542802956324) (lf 1302667)) (node (lf 62125695672361) (lf 109964048269376) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535388921925) (lf 9150666030031676768320) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857723052202) (lf 972852293282758664) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 118209782210711) (lf 15436177510) (lf 855780693203468336) (lf 118209782210711)) (node (lf 135802505339063) (lf 837755301054070812) (lf 135802505339063) (lf 135802505339063)) (node (lf 1531272257522401300) (lf 1103472078054785036) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007269) (lf 8781442889593360089100) (lf 2007269) (lf 2007269))) (node (node (lf 2617548835) (lf 918839882200645643) (lf 2617548835) (lf 2617548835)) (node (lf 96114251527134608588390430) (lf 1117012562409111592) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1558297154224209946) (lf 134702925938750) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293453) (lf 7305793440084505690132) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40134926016521) (lf 3178821) (lf 882790196339834906) (lf 40134926016521)) (node (lf 26941055131661) (lf 16643981352) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486466157489772093574) (lf 7527172402059630149686) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 8781388844198808289288) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473609) (lf 3539303) (lf 999889283538616356) (lf 3288473609)) (node (lf 1080969475564880044) (lf 131954818023496) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1062970472097464460) (lf 954875279644983372) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856897071) (lf 7969660049559096819724) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 102814874558611) (lf 102263909990440) (lf 8781541992974418231352) (lf 102814874558611)) (node (lf 9076653868811560468630) (lf 1116978477951549468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 1103486372243030036) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 1071933684510949388) (lf 16712130743) (lf 16712130743))) (node (node (lf 55528357437477) (lf 981894678989979720) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738356228145) (lf 810742499382820908) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832853205) (lf 5534653800828964536328) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 693636812966674454) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1400971) (lf 3260747) (lf 104458973855776) (lf 1400971)) (node (lf 130303739076749) (lf 105565196386356) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745221) (lf 1035927978309894198) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755045) (lf 7453250292487068925960) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403094675) (lf 3473785) (lf 828753596270444582) (lf 10403094675)) (node (lf 12282388627) (lf 136353669906516) (lf 12282388627) (lf 12282388627)) (node (lf 16040714443) (lf 1080980467258097748) (lf 16040714443) (lf 16040714443)) (node (lf 1080995317645164718) (lf 7305604284502109274124) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1279038238836817932) (lf 9329164328) (lf 891820485338775620) (lf 1279038238836817932)) (node (lf 136902151184567) (lf 837769590141796392) (lf 136902151184567) (lf 136902151184567)) (node (lf 118211661586583) (lf 16442523680) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007277) (lf 828743699054985236) (lf 2007277) (lf 2007277))) (node (node (lf 56628540153895) (lf 981902375839809622) (lf 56628540153895) (lf 56628540153895)) (node (lf 13624713411) (lf 8412670155297269645356) (lf 13624713411) (lf 13624713411)) (node (lf 105785658223678075989245982) (lf 666607513789169672) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326241) (lf 7305766419586253045782) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 7453367393773962166294) (lf 90117)) (node (lf 88859811120685952352403462) (lf 1080989262411497483) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15235342531) (lf 981879285223211052) (lf 15235342531) (lf 15235342531)) (node (lf 14967038111) (lf 7231790284410349322248) (lf 14967038111) (lf 14967038111))) (node (node (lf 80999653353768227677749252) (lf 3490125) (lf 972885277557686304) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 119858847760436) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 57729796874249) (lf 7822284280641524072506) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243881) (lf 7969786148149640167432) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14161207443) (lf 3416479) (lf 7305766428382346068006) (lf 14161207443)) (node (lf 1387139475112869924) (lf 131955757547606) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12396576851988690042896) (lf 1026938371241181270) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7584161873) (lf 765688905285763084) (lf 7584161873) (lf 7584161873))) (node (node (lf 120956816408716) (lf 94567329153068) (lf 909835981749305414) (lf 120956816408716)) (node (lf 136352328261814) (lf 864793387331960872) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798002144061571270) (lf 1103486373316771876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523735103) (lf 81370840039444) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1597575) (lf 3522861) (lf 828746997589868570) (lf 1597575)) (node (lf 57728185999399) (lf 10469310492) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377182403) (lf 9150449850652492824628) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892579) (lf 675614717875765256) (lf 1892579) (lf 1892579))) (node (node (lf 385035) (lf 3178841) (lf 7969741127546529169444) (lf 385035)) (node (lf 11745452199) (lf 136351656640566) (lf 11745452199) (lf 11745452199)) (node (lf 12175202411205714526218) (lf 954868682575216704) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040960227) (lf 8191237149027105013768) (lf 16040960227) (lf 16040960227))) (node (node (lf 954862087519248530) (lf 13422911560) (lf 1071947978162110502) (lf 954862087519248530)) (node (lf 34638441930775) (lf 774704900767809564) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134419) (lf 1103472077786349576) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 6789149493632830849036) (lf 2007267) (lf 2007267))) (node (node (lf 14966579355) (lf 864793392365174842) (lf 14966579355) (lf 14966579355)) (node (lf 855786745484361882) (lf 1080973869248479272) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564384969) (lf 1103489672657010736) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 7453277320681902964756) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3277113) (lf 7453232287984164061210) (lf 4630814725)) (node (lf 10994466657705893576714) (lf 12080021544) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 98531217821735768159698950) (lf 1080962875072053300) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008066820260004) (lf 6125057697579801018376) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1695879) (lf 3342687) (lf 7453340379872779288612) (lf 1695879)) (node (lf 91882494582086001678942224) (lf 125357211287616) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1495237412451287052) (lf 918844283602698312) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1941709) (lf 666609712812425228) (lf 1941709) (lf 1941709))) (node (node (lf 7896026205551422750854) (lf 1032203) (lf 96764003221552) (lf 7896026205551422750854)) (node (lf 105015642841239) (lf 9150449837458353291292) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510599237781) (lf 1103492968776024076) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147495) (lf 855760900383555596) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013838499) (lf 1035933476740448320) (lf 12013838499) (lf 12013838499)) (node (lf 106115691372719) (lf 1080990361923141672) (lf 106115691372719) (lf 106115691372719)) (node (lf 121510733373595) (lf 134703462613062) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260687) (lf 7969885233938512265236) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9664798854) (lf 3162439) (lf 765702099425329184) (lf 9664798854)) (node (lf 11068262641749675245580) (lf 109962706092076) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 57729259987013) (lf 918834387998048310) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941383) (lf 7231871349203642138632) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9731940489) (lf 3285391) (lf 7010528451209908797478) (lf 9731940489)) (node (lf 1466419) (lf 119860458373196) (lf 1466419) (lf 1466419)) (node (lf 5436465223) (lf 8855473095452583051340) (lf 5436465223) (lf 5436465223)) (node (lf 13503521126143398363182) (lf 6124994649384040972300) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 120409073868947) (lf 112159514787880) (lf 7305793463174249873470) (lf 120409073868947)) (node (lf 35737953558569) (lf 1080958476085461032) (lf 35737953558569) (lf 35737953558569)) (node (lf 122610110882003) (lf 134700107366420) (lf 122610110882003) (lf 122610110882003)) (node (lf 2039929) (lf 6051225691885624573972) (lf 2039929) (lf 2039929))) (node (node (lf 99517413499043) (lf 1080973869248479243) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115691389105) (lf 837764097147093036) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810589) (lf 6493884492663606050824) (lf 1810589) (lf 1810589)) (node (lf 3244315) (lf 6493992586751244533782) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155655) (lf 3408169) (lf 8191246163922941165590) (lf 155655)) (node (lf 1035923583015338118) (lf 125352782102539) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613893) (lf 1035922480751755308) (lf 1613893) (lf 1613893)) (node (lf 14967087321) (lf 7969660047360073564168) (lf 14967087321) (lf 14967087321))) (node (node (lf 95118293082253) (lf 3244369) (lf 108857020432416) (lf 95118293082253)) (node (lf 4228259887) (lf 136351522422836) (lf 4228259887) (lf 4228259887)) (node (lf 119310502125765) (lf 8486421110491804434490) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642341) (lf 7305739390291907379208) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1220629) (lf 10469212171) (lf 7305793449980110340134) (lf 1220629)) (node (lf 1387139475112755220) (lf 131956025983066) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12396716465226405969936) (lf 9150666044325327929434) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175186156) (lf 891789696731185164) (lf 16175186156) (lf 16175186156))) (node (node (lf 2214846491) (lf 1080962874132037643) (lf 999907975236288582) (lf 2214846491)) (node (lf 1414164371814629402) (lf 954868679756480552) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9076798002144061472918) (lf 134701180911652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040497) (lf 7010501419716539875348) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1335443) (lf 3260721) (lf 999883785980084250) (lf 1335443)) (node (lf 31338833158153) (lf 105563585773596) (lf 31338833158153) (lf 31338833158153)) (node (lf 954875284611965122) (lf 918833288486420532) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1859747) (lf 6272586614173472079880) (lf 1859747) (lf 1859747))) (node (node (lf 647215) (lf 3342681) (lf 6494019616045590200356) (lf 647215)) (node (lf 16040452263) (lf 116560715481146) (lf 16040452263) (lf 16040452263)) (node (lf 13893214411) (lf 8855419045659984740416) (lf 13893214411) (lf 13893214411)) (node (lf 15906463915) (lf 8191246156226359771144) (lf 15906463915) (lf 15906463915))) (node (node (lf 10256777031044682629126) (lf 14228217940) (lf 891806190077001770) (lf 10256777031044682629126)) (node (lf 93696104730989123407855654) (lf 1080949679992406044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 1103489669972656136) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 7453250294686092181516) (lf 2023635) (lf 2023635))) (node (node (lf 999903581552459926) (lf 1026922978950807610) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356211759) (lf 1026932871938015272) (lf 35738356211759) (lf 35738356211759)) (node (lf 16711885013) (lf 1103486374658949176) (lf 16711885013) (lf 16711885013)) (node (lf 3260681) (lf 7231952420594004721684) (lf 3260681) (lf 3260681)))) (node (node (node (lf 319495) (lf 3162431) (lf 765696606027989018) (lf 319495)) (node (lf 11611234467) (lf 13690830888) (lf 11611234467) (lf 11611234467)) (node (lf 118211393151171) (lf 9150422830154240180278) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892455) (lf 7010501413119470108680) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574581133446) (lf 3424613) (lf 882795692287361060) (lf 7600842271574581133446)) (node (lf 132503030849709) (lf 12885934144) (lf 132503030849709) (lf 132503030849709)) (node (lf 121509793849485) (lf 8855464086054305038408) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177901) (lf 6493920523659648335884) (lf 16175177901) (lf 16175177901))) (node (node (lf 85231410240267290920763402) (lf 900805696709787676) (lf 855785091249979448) (lf 85231410240267290920763402)) (node (lf 135802505322647) (lf 8855355975473992138780) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003002018649834406036) (lf 1103464382010146836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800663) (lf 882782499758440460) (lf 8523800663) (lf 8523800663))) (node (node (lf 15235080355) (lf 105561572507659) (lf 15235080355) (lf 15235080355)) (node (lf 7084410014100092207262) (lf 131949851967528) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 120410684874907) (lf 134703731245130) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 1071938082557263892) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1138699) (lf 3293511) (lf 91266444738592) (lf 1138699)) (node (lf 97318390292621) (lf 125355869110316) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453641) (lf 8486466144289054965814) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846534) (lf 8191102041038283653128) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1204243) (lf 3359091) (lf 6789194543922755797030) (lf 1204243)) (node (lf 3959873587) (lf 136353133035596) (lf 3959873587) (lf 3959873587)) (node (lf 6375989323) (lf 1117004866230616140) (lf 6375989323) (lf 6375989323)) (node (lf 16175194343) (lf 675616916899020812) (lf 16175194343) (lf 16175194343))) (node (node (lf 8043618171440365453450) (lf 126453166161960) (lf 891817186803892286) (lf 8043618171440365453450)) (node (lf 66524816023605) (lf 864790088797028392) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804653084887) (lf 1103472078994309146) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543862660726840) (lf 7010456383720266088468) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 98967590576290) (lf 109960223506504) (lf 98967590576290) (lf 98967590576290)) (node (lf 106115624272048) (lf 864785694911365164) (lf 106115624272048) (lf 106115624272048)) (node (lf 1826911) (lf 7305541231908302716936) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 7305658333195195957270) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548875) (lf 3195179) (lf 82470352060438) (lf 548875)) (node (lf 26940786663461) (lf 1117024657037197323) (lf 26940786663461) (lf 26940786663461)) (node (lf 55531042086981) (lf 7084369478396991160372) (lf 55531042086981) (lf 55531042086981)) (node (lf 1818840) (lf 6124994647185017716744) (lf 1818840) (lf 1818840))) (node (node (lf 774704907479523466) (lf 3375445) (lf 6979977248) (lf 774704907479523466)) (node (lf 7449468971) (lf 109963377180726) (lf 7449468971) (lf 7449468971)) (node (lf 118760746303684) (lf 7822320312737077985344) (lf 118760746303684) (lf 118760746303684)) (node (lf 66527500738601) (lf 7305766411889671651336) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10182981059645553156100) (lf 12080701492) (lf 882796793409601574) (lf 10182981059645553156100)) (node (lf 101716973625493) (lf 136354743648356) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 1035953267077333092) (lf 6107619411) (lf 6107619411)) (node (lf 16175169712) (lf 6125057699778824273932) (lf 16175169712) (lf 16175169712))) (node (node (lf 2080595991) (lf 837769595577647158) (lf 1071965570348154950) (lf 2080595991)) (node (lf 105015911276715) (lf 1080969471201902632) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426882133) (lf 1103475378334548006) (lf 66526426882133) (lf 66526426882133)) (node (lf 925761) (lf 738671709728833556) (lf 925761) (lf 925761)))) (node (node (node (lf 872488965) (lf 3391797) (lf 6493992588950267789338) (lf 872488965)) (node (lf 57728186064937) (lf 117658213859356) (lf 57728186064937) (lf 57728186064937)) (node (lf 1026937276964864197) (lf 8412697181293080428596) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1603338648727339044) (lf 7453178234893030866952) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1302673) (lf 3490139) (lf 7010555471708161441828) (lf 1302673)) (node (lf 35737416622121) (lf 131953878499386) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698504387) (lf 8855464081656258527296) (lf 14698504387) (lf 14698504387)) (node (lf 15235375275) (lf 972852292208951304) (lf 15235375275) (lf 15235375275))) (node (node (lf 100615985488019) (lf 15301959780) (lf 7010591507102250238000) (lf 100615985488019)) (node (lf 101717107957911) (lf 774704906270769180) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531272257522515988) (lf 1103463281961631756) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1728691) (lf 7453277316283856453644) (lf 1728691) (lf 1728691))) (node (node (lf 1297071879269629968) (lf 102263037575179) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 69823216705591) (lf 116556688949288) (lf 69823216705591) (lf 69823216705591)) (node (lf 1794139) (lf 134702523088952) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 7231979442191768993812) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3326271) (lf 855768598575562778) (lf 1368199)) (node (lf 6862972516324592599178) (lf 15301640232) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7896134315035445444742) (lf 8855301946572114755638) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029808365639) (lf 7969732104954111623176) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 3288473613) (lf 3359079) (lf 8191246171619522560036) (lf 3288473613)) (node (lf 132503030833297) (lf 119860189937736) (lf 132503030833297) (lf 132503030833297)) (node (lf 1062970472097464516) (lf 9150666034429723279432) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 7305577262904345001996) (lf 1957999) (lf 1957999))) (node (node (lf 87421711769747) (lf 100064618266664) (lf 891813886658396216) (lf 87421711769747)) (node (lf 9076653869361651925142) (lf 9150566931048665137180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1103475377126588436) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 76972793921548) (lf 7986667575) (lf 7986667575))) (node (node (lf 1351717) (lf 954873077803057163) (lf 1351717) (lf 1351717)) (node (lf 864796144030826654) (lf 8043591158634331406380) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 990912328639266970) (lf 134705073422430) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162391) (lf 6125012669280108625942) (lf 3162391) (lf 3162391)))) (node (node (node (lf 614411) (lf 3162443) (lf 96764002959392) (lf 614411)) (node (lf 97318390243469) (lf 11543756844) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933703852101) (lf 8855464076158700388406) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365720617126) (lf 7010528434717234380808) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5570207763) (lf 3252619) (lf 7231952430489609371686) (lf 5570207763)) (node (lf 12148170899) (lf 125358553464916) (lf 12148170899) (lf 12148170899)) (node (lf 7449862223) (lf 1026937271729553492) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058031) (lf 6493947545257412608012) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143888236557) (lf 136347495235595) (lf 891820483728162884) (lf 18143888236557)) (node (lf 11511308769138242404392) (lf 1080962874132037672) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 135804250415255) (lf 134701180551200) (lf 135804250415255) (lf 135804250415255)) (node (lf 1121531563521802424) (lf 738671705165398036) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 125356406571173) (lf 1117004865827602443) (lf 125356406571173) (lf 125356406571173)) (node (lf 5033730115) (lf 8855355984270085161004) (lf 5033730115) (lf 5033730115)) (node (lf 12913148743045081579550) (lf 630578721601978376) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211553) (lf 792716004769005590) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 1071939182069088278) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 131950724497520) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111478853827) (lf 819754096684089396) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504023779) (lf 7305586267904576503816) (lf 15504023779) (lf 15504023779))) (node (node (lf 918828892453707914) (lf 3490133) (lf 6272640672762163413028) (lf 918828892453707914)) (node (lf 11879702699) (lf 119858981978166) (lf 11879702699) (lf 11879702699)) (node (lf 118760746303624) (lf 9150503900445091135552) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129453998121) (lf 7305793433487435923464) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117110136348821) (lf 12483387450) (lf 891803992664358950) (lf 117110136348821)) (node (lf 1098977826827436180) (lf 15436071014) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14295916739) (lf 9150666050922397696102) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 7231862344203410636812) (lf 811059) (lf 811059))) (node (node (lf 6375596055) (lf 1026920779659116598) (lf 118754235842640) (lf 6375596055)) (node (lf 104466155454634) (lf 954873077803057192) (lf 104466155454634) (lf 104466155454634)) (node (lf 1549304248486510664) (lf 134701315325990) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3260675) (lf 7305658332095684329492) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3522869) (lf 6272640667264605274138) (lf 1409392645)) (node (lf 89464347826474012186542088) (lf 131951865233436) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 98530627489893313900199942) (lf 9150611980239078457396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497681061) (lf 765686706262507528) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1433739) (lf 3244383) (lf 792723701350400036) (lf 1433739)) (node (lf 62126769446957) (lf 112163071557696) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388921869) (lf 1080969472141819968) (lf 44535388921869) (lf 44535388921869)) (node (lf 129757540335786) (lf 999873891047030792) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 819742003734659206) (lf 16107233392) (lf 7969876242132420296752) (lf 819742003734659206)) (node (lf 101717107859607) (lf 7379562406379015110684) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307530437) (lf 1103473177566429196) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007253) (lf 7010591487311040937996) (lf 2007253) (lf 2007253))) (node (node (lf 2885984291) (lf 963875882433953856) (lf 2885984291) (lf 2885984291)) (node (lf 96114251522628260181950494) (lf 1035953265466703912) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1558295504352788506) (lf 1103490773510832196) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326221) (lf 882786896194338836) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740061023700435124228) (lf 3195205) (lf 891797393983979546) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 1032232) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466157489704943750) (lf 9150485880549023481910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214755541699262988326) (lf 6272640657369000624136) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5435957257) (lf 3228009) (lf 90166933454884) (lf 5435957257)) (node (lf 1080961229026328720) (lf 136352864600136) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8707854107422429315212) (lf 963882478899740748) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574799) (lf 8191020978444014092300) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 120407060603027) (lf 105562444922920) (lf 972878680488017976) (lf 120407060603027)) (node (lf 1515577) (lf 819749693805658152) (lf 1515577) (lf 1515577)) (node (lf 52232641372183) (lf 1103489670777962516) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 5682272796012252938260) (lf 16577781975) (lf 16577781975))) (node (node (lf 55528894308389) (lf 981894679258415176) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356228129) (lf 7379517379178834346028) (lf 35738356228129) (lf 35738356228129)) (node (lf 14832853197) (lf 5682227753418909384712) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 855766396733489174) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1663115) (lf 3293515) (lf 104460584468512) (lf 1663115)) (node (lf 792728653582860428) (lf 109963242962996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933166948361) (lf 9150666024534118629430) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498697) (lf 8191120055436793167880) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12013707411) (lf 3506553) (lf 7969822193439333613606) (lf 12013707411)) (node (lf 12550824099) (lf 14228111444) (lf 12550824099) (lf 12550824099)) (node (lf 14966972615) (lf 1117009264277127252) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 7453178237092054122508) (lf 1974385) (lf 1974385))) (node (node (lf 86322065875085) (lf 918828887084204043) (lf 972885277557784644) (lf 86322065875085)) (node (lf 136902151184565) (lf 864791188308672552) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804653068487) (lf 1103473179177041956) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007261) (lf 855765297221861396) (lf 2007261) (lf 2007261))) (node (node (lf 56628540203047) (lf 1117010364392734806) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161584323) (lf 8855392013067104190508) (lf 14161584323) (lf 14161584323)) (node (lf 14967070935) (lf 6051198663690790535176) (lf 14967070935) (lf 14967070935)) (node (lf 3195173) (lf 855766397941694486) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 882787995705966614) (lf 155653)) (node (lf 127005875298467) (lf 1080989264223535204) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161633475) (lf 8855464070661142249516) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099727) (lf 7305577260705321746440) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 81000833945388945089052676) (lf 3539277) (lf 999906875724562464) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 125356405981236) (lf 1433647) (lf 1433647)) (node (lf 57730333745161) (lf 9150449853951027707962) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755017) (lf 792708308187611144) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12013756563) (lf 3383707) (lf 7453340380972290916390) (lf 12013756563)) (node (lf 1387139475112869908) (lf 136353804124246) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 101553901283135817486237712) (lf 8855464095949909688410) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 792710503452639244) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 990878240020267148) (lf 819754097288069172) (lf 8191264204709729747014) (lf 990878240020267148)) (node (lf 136352328261812) (lf 102263037575208) (lf 136352328261812) (lf 136352328261812)) (node (lf 8191327264458147414166) (lf 1103489671851704356) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523604031) (lf 6125057704176870785044) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1204363) (lf 3178801) (lf 855768595756744730) (lf 1204363)) (node (lf 57727112241161) (lf 94568469331996) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 864790092957876276) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007363) (lf 693629111553441800) (lf 15504007363) (lf 15504007363))) (node (node (lf 647179) (lf 3211609) (lf 8191102056431446442020) (lf 647179)) (node (lf 12819226795) (lf 12214845494) (lf 12819226795) (lf 12819226795)) (node (lf 12175256455500821782538) (lf 8043744292016778559552) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040960203) (lf 882780300735184904) (lf 16040960203) (lf 16040960203))) (node (node (lf 116560313417877) (lf 13691314252) (lf 7010555475006696325162) (lf 116560313417877)) (node (lf 31339772698647) (lf 810733698323644444) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569923) (lf 1103473177297993736) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 7231871351402665394188) (lf 2007251) (lf 2007251))) (node (node (lf 12819095703) (lf 900822189384204346) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 1117002666804314152) (lf 1564735) (lf 1564735)) (node (lf 16711885015) (lf 134701986218032) (lf 16711885015) (lf 16711885015)) (node (lf 3178761) (lf 792714903646765076) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3359035) (lf 8191102050933888303130) (lf 1105927)) (node (lf 10994520702000933650442) (lf 12214255656) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 127007083520195) (lf 1116991672091082804) (lf 127007083520195) (lf 127007083520195)) (node (lf 1099004218327990436) (lf 6272631650169745866760) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1433759) (lf 3514795) (lf 8191210142822503530532) (lf 1433759)) (node (lf 91882494649641645491191824) (lf 126456722931776) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1495239061920055308) (lf 954873080621727816) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1941677) (lf 6051198665889813790732) (lf 1941677) (lf 1941677))) (node (node (lf 1269787) (lf 1138814) (lf 972874283515314224) (lf 1269787)) (node (lf 100617327796375) (lf 864776898818342940) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307415701) (lf 134699570298892) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 855760901994168332) (lf 8121147479) (lf 8121147479))) (node (node (lf 15235063971) (lf 1116998269764829248) (lf 15235063971) (lf 15235063971)) (node (lf 106115691372703) (lf 1117019159478976552) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245066955) (lf 1103500669249847366) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 891794097059708948) (lf 3293455) (lf 3293455)))) (node (node (node (lf 109960827576454) (lf 3211591) (lf 792724797103849504) (lf 109960827576454)) (node (lf 1351104630041640972) (lf 116559775957036) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 40136939708425) (lf 9150539923744552026166) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941351) (lf 7305658325498614562824) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879456909) (lf 3309935) (lf 7453250308979743342630) (lf 11879456909)) (node (lf 3691421747) (lf 125358016593996) (lf 3691421747) (lf 3691421747)) (node (lf 6376005711) (lf 1035940072937799756) (lf 6376005711) (lf 6376005711)) (node (lf 13503584177088541343790) (lf 7231799293808627335180) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 6862900449933387776138) (lf 117656804573224) (lf 882809985938522174) (lf 6862900449933387776138)) (node (lf 66524816023607) (lf 1116987273641295912) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441748167) (lf 1103512760522489876) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121032793) (lf 6125012668180596998164) (lf 8121032793) (lf 8121032793))) (node (node (lf 125905692565667) (lf 1117002667811340360) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115624272048) (lf 8043645201829859950636) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832804045) (lf 6789032397843495747592) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 8191093041535610290198) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548871) (lf 3457321) (lf 891795196571336726) (lf 548871)) (node (lf 1035927981061849222) (lf 125353654730852) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 9150666019036560490540) (lf 46734412161093) (lf 46734412161093)) (node (lf 14899970264) (lf 8191020976244990836744) (lf 14899970264) (lf 14899970264))) (node (node (lf 112710479126669) (lf 3260753) (lf 108858631045152) (lf 112710479126669)) (node (lf 7449485359) (lf 12080627764) (lf 7449485359) (lf 7449485359)) (node (lf 110514274869385) (lf 954865384040333370) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454227529) (lf 828737103596027912) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46732801187861) (lf 10470121500) (lf 882796791798988838) (lf 46732801187861)) (node (lf 101716973740197) (lf 136354072559706) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1117012562812010586) (lf 1728595) (lf 1728595)) (node (lf 132507124990128) (lf 909804095509102604) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2214846487) (lf 1116991671687872523) (lf 108858631127110) (lf 2214846487)) (node (lf 1414164371814563866) (lf 981890277923356712) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9076798001593970114710) (lf 1103500666968145956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040449) (lf 7231862348601457147924) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1597587) (lf 3309873) (lf 84669374922778) (lf 1597587)) (node (lf 57728185999397) (lf 109961632350236) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026932878649893058) (lf 8412670159695316156468) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 6789095448238279049224) (lf 1876069) (lf 1876069))) (node (node (lf 81605370723245044590002182) (lf 3359067) (lf 7010528450110397169700) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 117660227125306) (lf 16040583343) (lf 16040583343)) (node (lf 13758980291) (lf 9150566950839874437184) (lf 13758980291) (lf 13758980291)) (node (lf 16040878283) (lf 891787499989942280) (lf 16040878283) (lf 16040878283))) (node (node (lf 10256777044238822162438) (lf 14362402902) (lf 891806191687614506) (lf 10256777044238822162438)) (node (lf 93696104703966975552176150) (lf 1116978477548240924) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 46734814781461) (lf 1103490769484300296) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 765688909446594572) (lf 2023603) (lf 2023603))) (node (node (lf 10625612834976808796176) (lf 1035930178205564986) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823350956087) (lf 1117004865827602472) (lf 69823350956087) (lf 69823350956087)) (node (lf 136903762026697) (lf 1103489673193881656) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293449) (lf 7305739396888977145876) (lf 3293449) (lf 3293449)))) (node (node (node (lf 581639) (lf 3244351) (lf 792718203792261146) (lf 581639)) (node (lf 12550774955) (lf 14227767336) (lf 12550774955) (lf 12550774955)) (node (lf 127007486173379) (lf 7379562420672666271798) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029942616135) (lf 7231862342004387381256) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187857) (lf 3457381) (lf 7969876235535350530084) (lf 1187857)) (node (lf 132504104607919) (lf 112163608428616) (lf 132504104607919) (lf 132504104607919)) (node (lf 130305886871693) (lf 9150611991234194735176) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 6789068428839538032652) (lf 15906676941) (lf 15906676941))) (node (node (lf 85232590831888008332066826) (lf 1035913685531148316) (lf 7305793459875714990136) (lf 85232590831888008332066826)) (node (lf 135801968320663) (lf 954848891365916700) (lf 135801968320663) (lf 135801968320663)) (node (lf 9002984002601856041108) (lf 1103466581033435156) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800631) (lf 891789697402585100) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013887651) (lf 918844284206678088) (lf 12013887651) (lf 12013887651)) (node (lf 864796144299327662) (lf 136347898544168) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 999920078253867210) (lf 16442523728) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227925) (lf 972858890352525332) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106507) (lf 3342663) (lf 93463857414176) (lf 106507)) (node (lf 130304007577771) (lf 126455380754476) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745223) (lf 9150548930943806783542) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720846502) (lf 747672311913824264) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1543675923) (lf 3391859) (lf 7969786164642314584102) (lf 1543675923)) (node (lf 12282405043) (lf 13691240524) (lf 12282405043) (lf 12282405043)) (node (lf 7449731147) (lf 8043744303011894837332) (lf 7449731147) (lf 7449731147)) (node (lf 16175194319) (lf 6051225687487578062860) (lf 16175194319) (lf 16175194319))) (node (node (lf 8043618172539877081226) (lf 131948911853575) (lf 104460584615998) (lf 8043618172539877081226)) (node (lf 66524279119913) (lf 918833285130780712) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610110881943) (lf 1103483074110750746) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905775325369) (lf 7305604288900155785236) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 125355869642914) (lf 1026932874287022156) (lf 125355869642914) (lf 125355869642914)) (node (lf 12953518256) (lf 8486403088396713525292) (lf 12953518256) (lf 12953518256)) (node (lf 69825364451415) (lf 7453115184498247565320) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490077) (lf 747680008495218710) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3244331) (lf 1071939182068891670) (lf 286739)) (node (lf 31338833174565) (lf 1117024658312331376) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926090784102505085681668) (lf 7527091336166825705524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1802456) (lf 6272568599774962565128) (lf 1802456) (lf 1802456))) (node (node (lf 918820095555379338) (lf 3391829) (lf 130849266335776) (lf 918820095555379338)) (node (lf 4228243495) (lf 112162400469046) (lf 4228243495) (lf 4228243495)) (node (lf 972888033719779464) (lf 8043681241621995257920) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 57731139051561) (lf 7453340364479616499720) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 99516339626131) (lf 12080734260) (lf 891803991053746214) (lf 99516339626131)) (node (lf 1098979476296319140) (lf 15301853284) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5839151123) (lf 9150666049822886068324) (lf 5839151123) (lf 5839151123)) (node (lf 974947) (lf 6272631652368769122316) (lf 974947) (lf 974947))) (node (node (lf 4228112411) (lf 864791193073483830) (lf 999910174259544138) (lf 4228112411)) (node (lf 105015911276699) (lf 1116998268757737512) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882121) (lf 1103478676869480486) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162371) (lf 8781388850795878055956) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 7010501423015074758682) (lf 1409359877)) (node (lf 57727649128457) (lf 119857237147676) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 8486484157588052852788) (lf 1630279) (lf 1630279)) (node (lf 13134550210374361710628) (lf 693629114774667272) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1433745) (lf 3539291) (lf 7305703376888051138596) (lf 1433745)) (node (lf 62126769446959) (lf 136351925076026) (lf 62126769446959) (lf 62126769446959)) (node (lf 8043708269824413548682) (lf 1026926276613275712) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857723248842) (lf 999873890375827464) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 118208171532435) (lf 15436144742) (lf 828759095439196208) (lf 118208171532435)) (node (lf 105015777091751) (lf 8412526031313100505116) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544182333624451366932) (lf 1103466580496564236) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1108019663920054450) (lf 792710505600253964) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1297071879269613584) (lf 102263910547514) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 96111964126363120197550110) (lf 1026938369496236072) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909840411) (lf 1103503966845255736) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 855765298430066708) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630343) (lf 3350935) (lf 7305793443383040573466) (lf 1630343)) (node (lf 1417261) (lf 15435874344) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 9150449851752004452406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 8191093033839028895752) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957261) (lf 3408231) (lf 891802893152731172) (lf 5435957261)) (node (lf 132504104607889) (lf 125357748158536) (lf 132504104607889) (lf 132504104607889)) (node (lf 990904631520952460) (lf 1080973870188331080) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826572574823) (lf 7453151215494289850380) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 102815008792731) (lf 100059182333963) (lf 8191246182614638837816) (lf 102815008792731)) (node (lf 9076626847213796245654) (lf 1026906485403975708) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232775721031) (lf 1103478675661520916) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130791) (lf 1071933684510752780) (lf 16712130791) (lf 16712130791))) (node (node (lf 55528894275619) (lf 963880277192015879) (lf 55528894275619) (lf 55528894275619)) (node (lf 860289795624386718) (lf 8855247897879028072492) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 999919527894007962) (lf 134706147213416) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211543) (lf 7010456384819777716246) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155211) (lf 3195211) (lf 101162049536032) (lf 1155211)) (node (lf 130304007577765) (lf 100067638165556) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874309) (lf 1026920779055136822) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870067985174806694) (lf 7231889363602151653384) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812127763) (lf 3408249) (lf 7305739406784581795878) (lf 1812127763)) (node (lf 12550856883) (lf 126458065109076) (lf 12550856883) (lf 12550856883)) (node (lf 13893198023) (lf 1035944470984310868) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 6789095450437302304780) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944730714125) (lf 136348770959400) (lf 7969885260326791331908) (lf 15944730714125)) (node (lf 106115288719541) (lf 1116991671687872552) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976631495) (lf 134702522892320) (lf 122609976631495) (lf 122609976631495)) (node (lf 1121531563521802424) (lf 747678904554356756) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1368103) (lf 1080980466318344203) (lf 1368103) (lf 1368103)) (node (lf 5033746499) (lf 9150503889449974857772) (lf 5033746499) (lf 5033746499)) (node (lf 12913288357382577569822) (lf 5534689829625983565832) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244321) (lf 7305739397988488773654) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138823) (lf 3440941) (lf 738675003700281370) (lf 1138823)) (node (lf 26940786663433) (lf 136348502573176) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907571876035) (lf 837768495193604148) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876195) (lf 7453160220494521352200) (lf 1876195) (lf 1876195))) (node (node (lf 385041) (lf 3539285) (lf 6494001601647080685604) (lf 385041)) (node (lf 11879702695) (lf 125356540198966) (lf 11879702695) (lf 11879702695)) (node (lf 118760746287240) (lf 918839885556187200) (lf 118760746287240) (lf 118760746287240)) (node (lf 66527500509225) (lf 7453367386077380771848) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 98966516703378) (lf 12885426183) (lf 972868784883367974) (lf 98966516703378)) (node (lf 1098979476296204436) (lf 136355548954736) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14295916691) (lf 1080990362862747750) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 7969732107153134878732) (lf 679987) (lf 679987))) (node (node (lf 6375858207) (lf 1026920779927552054) (lf 122052770775120) (lf 6375858207)) (node (lf 104466155454618) (lf 963880277192015912) (lf 104466155454618) (lf 104466155454618)) (node (lf 1549304248486494280) (lf 1103478677137915946) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3318163) (lf 747678908983590932) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 6789149501329412243482) (lf 2483134469)) (node (lf 89464347826477860678582280) (lf 136349911810076) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 98531217785703672605851654) (lf 1026919679543509044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909316706469) (lf 792708304429383688) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695883) (lf 3277151) (lf 7305739405685070168100) (lf 1695883)) (node (lf 62126769446953) (lf 116561118134336) (lf 62126769446953) (lf 62126769446953)) (node (lf 42336231399437) (lf 1116998269160849472) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857051963562) (lf 1071931485487693832) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 963857191810515078) (lf 16644104312) (lf 882802290967740464) (lf 963857191810515078)) (node (lf 135802102669479) (lf 7527136358968959959068) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530389) (lf 1103475376589717516) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007221) (lf 828739304229896204) (lf 2007221) (lf 2007221))) (node (node (lf 2886000675) (lf 981890281211904064) (lf 2886000675) (lf 2886000675)) (node (lf 106115691405495) (lf 1080989262411497512) (lf 106115691405495) (lf 106115691405495)) (node (lf 12765570287405265141786) (lf 134703328395332) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162383) (lf 7969876226739257507860) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205138888510980100) (lf 3227973) (lf 891797395594592282) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 98967589650476) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 900819989488533558) (lf 1646665) (lf 1646665)) (node (lf 131407143526599) (lf 6494001586253917896712) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288604689) (lf 3309929) (lf 972867686445547556) (lf 3288604689)) (node (lf 8855301943827497320592) (lf 13422805064) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1062970472097415308) (lf 9150566957436944203852) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826572574767) (lf 666609717644263436) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 120409073885339) (lf 109960223064104) (lf 101162049732664) (lf 120409073885339)) (node (lf 35737953558581) (lf 864785690750451752) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151174) (lf 1103492969312894996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 7305586274501646270484) (lf 16577781943) (lf 16577781943))) (node (node (lf 55528894341157) (lf 1026930675263766600) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356162593) (lf 8412535047308448284716) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853149) (lf 630578716770140168) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 999881586956828694) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1155085) (lf 3342667) (lf 891820483057057824) (lf 1155085)) (node (lf 1062946280693907620) (lf 112162266251316) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 57729259970569) (lf 1080963974583681078) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498665) (lf 6789194527430081380360) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14161191059) (lf 3539321) (lf 8191183122324250886182) (lf 14161191059)) (node (lf 12550824083) (lf 119861129461846) (lf 12550824083) (lf 12550824083)) (node (lf 16040714439) (lf 8412697199984778100822) (lf 16040714439) (lf 16040714439)) (node (lf 62129856913489) (lf 693631313797922828) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 121506572230805) (lf 1080958476085461003) (lf 107759119499332) (lf 121506572230805)) (node (lf 105565532897460) (lf 918834384642424872) (lf 105565532897460) (lf 105565532897460)) (node (lf 122609976533143) (lf 1103475378200330276) (lf 122609976533143) (lf 122609976533143)) (node (lf 1941725) (lf 891794094777696276) (lf 1941725) (lf 1941725))) (node (node (lf 88858040197222780681601030) (lf 1080983764853276683) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15235326147) (lf 954857687458938924) (lf 15235326147) (lf 15235326147)) (node (lf 14967070927) (lf 6124985639985762959368) (lf 14967070927) (lf 14967070927)) (node (lf 3309861) (lf 8191210135125922136086) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 882787997316579350) (lf 286725)) (node (lf 127005875364007) (lf 1117018059967332363) (lf 127005875364007) (lf 127005875364007)) (node (lf 15235375299) (lf 9150611975841031946284) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099679) (lf 7453151213295266594824) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 81000834017446539126980612) (lf 3178833) (lf 107759119400992) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 126455917625396) (lf 3288719403) (lf 3288719403)) (node (lf 99135754527527676485877828) (lf 864793391492759610) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500754985) (lf 7010591485112017682440) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161240211) (lf 105562444922887) (lf 8191210143922015158310) (lf 14161240211)) (node (lf 11363446580124630417428) (lf 14362329174) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12396716465226540220432) (lf 9150612001129799385178) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7583965233) (lf 828739301008474124) (lf 7583965233) (lf 7583965233))) (node (node (lf 120956816359564) (lf 837768496066019380) (lf 909835983359918150) (lf 120956816359564)) (node (lf 1531963) (lf 900825483422728232) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 1103490771363348516) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826438225983) (lf 6493992585651732906004) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1335435) (lf 3211569) (lf 891797393312579610) (lf 1335435)) (node (lf 26940786647049) (lf 98966515908636) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907840344261) (lf 8486421107193269551156) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007331) (lf 6051225685288554807304) (lf 15504007331) (lf 15504007331))) (node (node (lf 385055) (lf 3227993) (lf 747687705076613156) (lf 385055)) (node (lf 16040452267) (lf 105565599039546) (lf 16040452267) (lf 16040452267)) (node (lf 12175256455500754599946) (lf 8412697187890150195264) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040960171) (lf 891787498379329544) (lf 16040960171) (lf 16040960171))) (node (node (lf 1237015) (lf 14228185172) (lf 7305703380186586021930) (lf 1237015)) (node (lf 34638307581975) (lf 864776894657396764) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569875) (lf 1103478674856214536) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 747674510937079820) (lf 2007219) (lf 2007219))) (node (node (lf 14966579351) (lf 954865384912748602) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244535) (lf 109959619084328) (lf 35738356244535) (lf 35738356244535)) (node (lf 136903762043081) (lf 1103500667773452336) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211529) (lf 792714905257377812) (lf 3211529) (lf 3211529)))) (node (node (node (lf 73735) (lf 3391803) (lf 6789167515727921758234) (lf 73735)) (node (lf 102816082665643) (lf 12885426216) (lf 102816082665643) (lf 102816082665643)) (node (lf 127007486189767) (lf 7379535399074901999670) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074083391570215076) (lf 6493992579054663139336) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695903) (lf 3375461) (lf 855774096133701668) (lf 1695903)) (node (lf 91882494649641645491159056) (lf 131954281152576) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121509793849541) (lf 981894678385999944) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177957) (lf 6124985642184786214924) (lf 16175177957) (lf 16175177957))) (node (node (lf 50031738724379) (lf 85771235426332) (lf 7305766438277950718008) (lf 50031738724379)) (node (lf 105015642742935) (lf 9150485866255372320796) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330671253) (lf 1103503963892465676) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 882782498147827724) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476983971) (lf 1116998270033264704) (lf 11476983971) (lf 11476983971)) (node (lf 105015911309487) (lf 126452293746728) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245066907) (lf 134703462809670) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 909808493958610964) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13422895238) (lf 3227975) (lf 828753594659684384) (lf 13422895238)) (node (lf 1351106279510409228) (lf 117659287601196) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933703852103) (lf 954863185017077814) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143297191) (lf 747672310303211528) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456905) (lf 3342703) (lf 8191120071929467584550) (lf 11879456905)) (node (lf 3959857203) (lf 126457528238156) (lf 3959857203) (lf 3959857203)) (node (lf 7449747535) (lf 9150666036628746534988) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332299202606) (lf 7453160222693544607756) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 8043492070650799079562) (lf 119856096297000) (lf 882809987549134910) (lf 8043492070650799079562)) (node (lf 66524279136297) (lf 94566456066088) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441748119) (lf 1103483073842315286) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121032761) (lf 6272586620770541846548) (lf 8121032761) (lf 8121032761))) (node (node (lf 125906229436579) (lf 1117002666804314123) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953567416) (lf 8412580083304722071596) (lf 12953567416) (lf 12953567416)) (node (lf 14832803997) (lf 7010393326728413020168) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 6789149499130388987926) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 155659) (lf 3522857) (lf 909809593470238742) (lf 155659)) (node (lf 1035927981531652230) (lf 1117019160754192486) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 55530505183301) (lf 1080958477025542188) (lf 55530505183301) (lf 55530505183301)) (node (lf 14899970264) (lf 666607518621007880) (lf 14899970264) (lf 14899970264))) (node (node (lf 112711552868493) (lf 3293521) (lf 111056043720736) (lf 112711552868493)) (node (lf 3154468903) (lf 102266795671606) (lf 3154468903) (lf 3154468903)) (node (lf 119310502125705) (lf 1035930177333149754) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129454227497) (lf 828737105206640648) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10182836931262867980292) (lf 1105960) (lf 7969876236634862157862) (lf 10182836931262867980292)) (node (lf 101716973740181) (lf 14630764634) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 8855473108646722584676) (lf 5839167571) (lf 5839167571)) (node (lf 132507124990128) (lf 76971182915596) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 4228128799) (lf 98964502642699) (lf 972886378143219782) (lf 4228128799)) (node (lf 1414162721943142426) (lf 1026926274868150312) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1777753) (lf 1103503965503078436) (lf 1777753) (lf 1777753)) (node (lf 991345) (lf 738671708118220820) (lf 991345) (lf 991345)))) (node (node (node (lf 1597603) (lf 3326257) (lf 6125057707475405668378) (lf 1597603)) (node (lf 57727112224777) (lf 112160655638556) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026937276696404162) (lf 954862085505450036) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 57731139018789) (lf 7231817306008113594376) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187979) (lf 3391835) (lf 765702103586127908) (lf 1187979)) (node (lf 1450033) (lf 125356808634426) (lf 1450033) (lf 1450033)) (node (lf 14698520779) (lf 981890280339488832) (lf 14698520779) (lf 14698520779)) (node (lf 16040878251) (lf 8191264170624869285896) (lf 16040878251) (lf 16040878251))) (node (node (lf 10256777044239291965446) (lf 14630469643) (lf 93465468338218) (lf 10256777044239291965446)) (node (lf 105015777091763) (lf 6641602571436743295004) (lf 105015777091763) (lf 105015777091763)) (node (lf 48933972254741) (lf 134699301863432) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 7010555458514021908492) (lf 1859795) (lf 1859795))) (node (node (lf 1297054836638056464) (lf 1080966172666970123) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 69823350956063) (lf 112158642372648) (lf 69823350956063) (lf 69823350956063)) (node (lf 16711885001) (lf 1103490772705525816) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 828743700665794580) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122439) (lf 3277119) (lf 7305766421785276301338) (lf 1122439)) (node (lf 12550791339) (lf 14362001448) (lf 12550791339) (lf 12550791339)) (node (lf 127008023044291) (lf 7822284278442500816950) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029942616103) (lf 7305649318299359805448) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1140957193) (lf 3506533) (lf 882795693897973796) (lf 1140957193)) (node (lf 106114751766673) (lf 116561655005256) (lf 106114751766673) (lf 106114751766673)) (node (lf 121509793800333) (lf 9150620998433449492552) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 7010429357724455305228) (lf 15906676909) (lf 15906676909))) (node (node (lf 85232590957989897477251082) (lf 1116978477548142603) (lf 882806687403638840) (lf 85232590957989897477251082)) (node (lf 7010591510958326464662) (lf 8043744272225569259548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 134700106776596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798679) (lf 891789699013197836) (lf 7986798679) (lf 7986798679))) (node (node (lf 15235113123) (lf 918844284475113544) (lf 15235113123) (lf 15235113123)) (node (lf 864796144299327646) (lf 6715425585324827770924) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 999920078253867162) (lf 134706147213392) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277077) (lf 693636808134836246) (lf 3277077) (lf 3277077)))) (node (node (node (lf 221195) (lf 3408201) (lf 909823886718533664) (lf 221195)) (node (lf 95119232770189) (lf 131952938975276) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964745) (lf 963870384271835190) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071983720075411622) (lf 8781397851398063046664) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1812111379) (lf 3506547) (lf 792724800862027814) (lf 1812111379)) (node (lf 12550840499) (lf 117661971955796) (lf 12550840499) (lf 12550840499)) (node (lf 6375989319) (lf 9150548947436481200212) (lf 6375989319) (lf 6375989319)) (node (lf 16175194287) (lf 6125012663782550487052) (lf 16175194287) (lf 16175194287))) (node (node (lf 1286173) (lf 131948911853579) (lf 972881980096708670) (lf 1286173)) (node (lf 66524816023593) (lf 981883680853491752) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804250415303) (lf 1103490770692259866) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905708437720) (lf 7453178241490100633620) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 125356406513826) (lf 1026932871938015243) (lf 125356406513826) (lf 125356406513826)) (node (lf 1597507) (lf 9150485875051465343020) (lf 1597507) (lf 1597507)) (node (lf 69825364418591) (lf 630578719991365640) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522845) (lf 765694407004733462) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548883) (lf 3309867) (lf 972859989864153110) (lf 548883)) (node (lf 22542605918217) (lf 131950456062064) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 8412535051706494795828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 7010438362724686807048) (lf 1859683) (lf 1859683))) (node (node (lf 918828891648401546) (lf 3424597) (lf 118754235842592) (lf 918828891648401546)) (node (lf 7449468967) (lf 116560447045686) (lf 7449468967) (lf 7449468967)) (node (lf 110514207752328) (lf 9150485886046581620800) (lf 110514207752328) (lf 110514207752328)) (node (lf 66528037642313) (lf 855758701360300040) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117108525670547) (lf 12214919222) (lf 7969885243834116915238) (lf 117108525670547)) (node (lf 1098979476296319124) (lf 131956831289446) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14430150867) (lf 1080989263351119972) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 6493992581253686394892) (lf 974899) (lf 974899))) (node (node (lf 6375596059) (lf 963870384875814966) (lf 111057654382666) (lf 6375596059)) (node (lf 105015911211163) (lf 105561572507688) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865737) (lf 1103483074916057126) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 6494001592850987663380) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3473717) (lf 7453223280784909303834) (lf 2483101701)) (node (lf 57728185999369) (lf 125354795368476) (lf 57728185999369) (lf 57728185999369)) (node (lf 56630687899719) (lf 9150566944242804670516) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603336999258325028) (lf 8191047997842755108872) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695889) (lf 3162463) (lf 7453277329477995986980) (lf 1695889)) (node (lf 35737416605737) (lf 12483280954) (lf 35737416605737) (lf 35737416605737)) (node (lf 1679437) (lf 1035933475868033088) (lf 1679437) (lf 1679437)) (node (lf 130857723248810) (lf 74773770665992) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 118209782145171) (lf 15435874315) (lf 7305766433879904206896) (lf 118209782145171)) (node (lf 105015777091735) (lf 810733703289798684) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531270608053633044) (lf 134699569905676) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2040053) (lf 792710507210866700) (lf 2040053) (lf 2040053))) (node (node (lf 1335331) (lf 900825487650652224) (lf 1335331) (lf 1335331)) (node (lf 96114251527134608856891438) (lf 117656200593448) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1558297154224275482) (lf 134702523285560) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260685) (lf 855765300040679444) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122313) (lf 3547567) (lf 7969876230037792391194) (lf 1122313)) (node (lf 26941055131685) (lf 16107044904) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486466154191170060422) (lf 864791192469504054) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 738665112659066888) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731785) (lf 3457383) (lf 8781559996377811468324) (lf 2214731785)) (node (lf 864788446912544912) (lf 126457259802696) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1062962225558880396) (lf 1117002667207360584) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856897103) (lf 666609716033650700) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 120407194837147) (lf 100064886702120) (lf 891813888269008952) (lf 120407194837147)) (node (lf 9076653869361651826838) (lf 9150666010240467468316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775720983) (lf 1103483073708097556) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130775) (lf 972854492306014220) (lf 16712130775) (lf 16712130775))) (node (node (lf 29140078370853) (lf 963880280480464968) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 9150395803058917769260) (lf 1581121) (lf 1581121)) (node (lf 1810651) (lf 5460866824533992112136) (lf 1810651) (lf 1810651)) (node (lf 3227927) (lf 8191048005539336503318) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1269899) (lf 3244363) (lf 909831583300042784) (lf 1269899)) (node (lf 130304007577741) (lf 102266661453876) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120437257) (lf 9150620988537844842550) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243941) (lf 7305676339897124077576) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10134659219) (lf 3449251) (lf 7453313359374526644262) (lf 10134659219)) (node (lf 12282388643) (lf 131955623329876) (lf 12282388643) (lf 12282388643)) (node (lf 14966972619) (lf 9150666041026793046100) (lf 14966972619) (lf 14966972619)) (node (lf 16040911023) (lf 7010456379322219577356) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143888187405) (lf 8456044555) (lf 8191246189211708604484) (lf 18143888187405)) (node (lf 136901614297269) (lf 98964502642728) (lf 136901614297269) (lf 136901614297269)) (node (lf 122609976631447) (lf 134703328296992) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905573990584) (lf 765693303332274196) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 56628003282983) (lf 1117009263874179083) (lf 56628003282983) (lf 56628003282983)) (node (lf 13356277955) (lf 918828890439909420) (lf 13356277955) (lf 13356277955)) (node (lf 12913288357382309134366) (lf 5682263782215928414216) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3277089) (lf 828744801788035094) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 747682203089240090) (lf 1204359)) (node (lf 57727649128487) (lf 136347898544139) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747289283) (lf 8412580087702768582708) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 675614716265152520) (lf 15369789635) (lf 15369789635))) (node (node (lf 647185) (lf 3359063) (lf 6789149506826970382372) (lf 647185)) (node (lf 12819243183) (lf 126456051843126) (lf 12819243183) (lf 12819243183)) (node (lf 1663051) (lf 8855392024062220468288) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 882780299124572168) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 116558702747794) (lf 12885426187) (lf 91266445082662) (lf 116558702747794)) (node (lf 1499191) (lf 16107159664) (lf 1499191) (lf 1499191)) (node (lf 14698602707) (lf 1117024657439916144) (lf 14698602707) (lf 14698602707)) (node (lf 1666396739890462770) (lf 738667311682322444) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10671579287) (lf 1116992772206690358) (lf 130849266532432) (lf 10671579287)) (node (lf 104466155389082) (lf 1026930672914726952) (lf 104466155389082) (lf 104466155389082)) (node (lf 14564384981) (lf 1103483075184492586) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 7010555462912068419604) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 7010510430214329516058) (lf 4630618117)) (node (lf 1400875) (lf 10470015004) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 1035926878798266420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497435301) (lf 828737101985218568) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1302663) (lf 3293535) (lf 828752498369429540) (lf 1302663)) (node (lf 62125695639569) (lf 117660629778496) (lf 62125695639569) (lf 62125695639569)) (node (lf 44535388872717) (lf 8486421118188385828936) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974509) (lf 5534689831825006821388) (lf 1974509) (lf 1974509))) (node (node (lf 963870385950048390) (lf 16644137080) (lf 891809488611885104) (lf 963870385950048390)) (node (lf 135802102669463) (lf 8486367050803601473564) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 1103483073171226636) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 7231979437793722482700) (lf 2023543) (lf 2023543))) (node (node (lf 11208532131) (lf 1026926277485690944) (lf 11208532131) (lf 11208532131)) (node (lf 106115691405487) (lf 1117018059967332392) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610379350219) (lf 1103500669115629636) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211535) (lf 882786897804951572) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760605864921497911300) (lf 3260741) (lf 84669375315994) (lf 79791760605864921497911300)) (node (lf 11068262641749675245580) (lf 100067101294636) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535120453701) (lf 8855355989767643299894) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526567) (lf 6789149491433807593480) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5436088337) (lf 3162479) (lf 1071946878650482724) (lf 5436088337)) (node (lf 1080969475564880016) (lf 116561923440716) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1695823) (lf 8855464088253328293964) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 8781316788803793485836) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 102815008776339) (lf 109955994943499) (lf 972878681561825336) (lf 102815008776339)) (node (lf 31339772813353) (lf 954857684640038952) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215151126) (lf 134700107169812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 675621313334919188) (lf 16577650871) (lf 16577650871))) (node (node (lf 88253503491431971867082756) (lf 1026930672914726923) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35737953509409) (lf 8855256905078282829868) (lf 35737953509409) (lf 35737953509409)) (node (lf 1810645) (lf 6124949611188743929864) (lf 1810645) (lf 1810645)) (node (lf 3162395) (lf 82470351667222) (lf 3162395) (lf 3162395)))) (node (node (node (lf 24740957921293) (lf 3440973) (lf 909834881834975264) (lf 24740957921293)) (node (lf 1062946280693907596) (lf 116560312827956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 57730333810761) (lf 1116992771602710582) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642343) (lf 7010555456314998652936) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403111059) (lf 3187075) (lf 828753597881057318) (lf 10403111059)) (node (lf 6863008549520194945170) (lf 125358687682646) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16040845519) (lf 8855419057754612645974) (lf 16040845519) (lf 16040845519)) (node (lf 62129856913457) (lf 738667307118886924) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86321998758028) (lf 1116987273641295883) (lf 972885278631592004) (lf 86321998758028)) (node (lf 1116998273120780468) (lf 1026920777309929512) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135804653068439) (lf 1103478676735262756) (lf 135804653068439) (lf 135804653068439)) (node (lf 16376496348) (lf 909808493555613716) (lf 16376496348) (lf 16376496348))) (node (node (lf 88859811084653856798556166) (lf 1117012562409111563) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 963864886713696300) (lf 13624729795) (lf 13624729795)) (node (lf 14967070879) (lf 6493920521460625080328) (lf 14967070879) (lf 14967070879)) (node (lf 3162407) (lf 855766399552307222) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p40911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b2997c28f247d4cb64328875920221d2995c0790536032a3dec047015a1ef447f87a500be001c97b532985a6032a993c7870bf14a16056928502554c963808508a647014c14e80caa64311dc281531fa5ea018298bc19500de4c5a98ec32713254c6e37d8508a6330c9c403531781ea0c9c9525315816e0b7a989c033010d4c469548814a61b138402383f526194c3e023930d88d610f2984d30901594c2e4438504a6131f04954805e8f8f1f1c05653078f0e0eea982c04702554c0e1eb82d6a6030e9c0d652ff863e082297ed2a911151e660238798a5f71ef405652f98906142297bd24303fd23b648188ed0e3d2de61d48b788fa71f4c47f87f103654bd63d488f30fea06ca979c047042e00dc02d52f187120ed2977d2a910514bb606b821d0512201a975c8e30fee06ba974c047007211f402e52e787ba0b1a928c189016603143c386e707721bec1eb82de900f011c94688c1100e07f400a800724a14a3602387ad0fb64a32941d2830401213e471884ea4c302b493081b2a5cb0a7c95a48179182205a971c051034e15b409e485d91e62172970c1c104fd4b7e07b924490db215443652dd8f122d2293ed27d01594b6e0e081ea8f7f1efc05651c5815a14248e287bca5b30a8438552d7a55606b293ac1bf24e94b563c48d16a5a706fc0f552d1808e033c041805d259f4aa43da52cd81ea04a2120c389048148ce0299232a59701c412048479206211a964c04701ae06340d68129250e1fd2963c89110aa1eea3dcc81711821ee2962c0e504e60b5a049c07501ca09cc049479d8f3a2242961c29d04112036474880ca58302cc05f80628f431e8444d5233853a48ca95fc38107cd22be48188aea57b4a1c40a47c58f8a02b244ac90311294aee1738304a5730b9c1c552b785ce0c0a95ac1a107a94ace07187fea56313fc308524580a206949225267862607aa409c0ad24ce204a408c8ff10214abe3c88beaa55b23cc40152ab8fea4aa647987a8a53f012c10e929ea54f0f5c0d952a5809202b49428130a54703840564845920a2112950c0c707a94a2e409928b05854a7e01a805a8f6724043d9529da4760b0a94dc63311d71c7c47588c6a53324044095283a506200a949c04b252549f63de88ff0f611ffe03a80928f3f21b43cec0ad0f3e1f1a3cbc7ff100e1e5c3ce87a510d649f2433c7c101591e6605687bd0f821e5c3cc87a510ce49f693e805ea52f02b421e87c1252b23cc4335293837a07fa948c3f50ab6110a947c04901b208c405687bd0f821e5c3cc87a50fae4a3602d800502510b1616280aca51724044135289a50a02b2940d28101594a1e47987d6a50b1f5c941c8f30f814a063e191eb025149fe0568701058b1f14162882d8f3a20b293ec009087949ee47f87d2a4f3012401b80d724ef016c91cc0ad24721e9293ac2a900a60cd410447e591c61f92939c1a90c21493692687fea4e3064c094526f85520d52936c8ff0ffd495e92b87d28fc324043f0486391fe218a935c8870a0549a605687e124cf24043df5265835a498e0569261a4721fc20b4c07702d1497e1ea829f07d9497605982d6a4b702b492cc7bd24af1e5c3f881aea4ab038c031525381ee04ea3ecc7d911c62012928c12900b6493e3e9924d91fe1e92925c1ad021e49263f987cb92021f2a475c90511d5491e3ce8806a48b0cdc09d5243900e02b43ce87c4a4831244033416d80ee05b291fc1bd03f905b607f816ca47b0b0491dc0ad104a48e647f87bca46f02cc05a83d4a46b014c1549233837e0822033c04f00cd48c602982a9037e082a917c02f03d548b6608878b181948ae07382daa45301dc0b6522789f618221e7c4fb0c190f361e780c50799489606383d090831cec21285e50a911e8e3d18840a433486442252238e7616843b948fb8392072c39a47a18f4223ea910c8f51067240c419521f8e7a0bb418b521d8eb21cdc1bc8772a4374794018483d920a20f290cc905106122b62888532912f23dc44b47eb915a24143f55217820a1cd23b8c7370ee148562db838b242722cc4628848a4232414456520f8e6e1dba906c5e3030515762ae8893113f241444f483591ee20d2905c3e924130b5416680caa40f1c8c8dd5205854a094a901c5912403143c29851ff805a10aa7a4cf4904ba44ea8fec1c303820e828fdc57d0aea04228fcc04f01ce018a2c5c3ff0b1547de8fb8eb308d23aa28fbd1f11d6e11b475351f5823a47ce01581ee909723fc42551f188fe119c75651ef80aa11543ad8452a3db21a48f5c8e30fb147a61778314934f01e41d089a6a3cf02f40618030a3cb070c0e28734a3c7015427a8452a3c30c4c08e51df80aa1dbc3aa875708b5477638587130542476e27f80caa3b303f429451d78bc213628eac7290e5e161a3bac7550ee9474e2708506a3a3013c03148b791fe22da8e7c0f7023d47362f084dc8eef16bc3bb51cb8e6e1dda8e4c04f01ce01928e3c50310c6471647f8886a3870a8437c458b80f613d425a45858b161cac2c251c18a42148c3998725062a46fe0f38030a37b1b4439291bb8bd21dfa8dcc1c704a546de47a88c9920623228dac6d1236717843bf51b18e661cac0cf81a106a546be33391a6a35b041c0b351ab8e5e1cac338866b055608228d4c51b0a3a00c28d3c1c7054608428d2c1f906c608e28d1c437090d) (q (ReplayFast.packedGroup 6 0xa441c487c2a7eb178426953f3a49a07fa966c327259a1f640fe53f1a61e10aa9f7c1210bce060a95ed2bd04894fb614f82d6a7d706e4979924d03f94fa61768314a7cf123c03253e589f6116a9f1c4e511894f86012813aa7bf01440d280caa7bb00cc23b84bf00ba4f6e9678084a7b31ebc9ebc8910a114f560d3813aa7a71b0c35d53d18f524bca9e7c3e307954f3630e8640a78f4f1c1e85373851e06f4038804b10ce1f14956881726e54f2e30c8636a7930a4c43353c787a64f1617a83a0a7871b2c14053c18782032a9dfc1a923b54ef608f812501f60c529ddc6f92773188c35d53b787e210ea9dac6ed01954ece364877ea7631ea402d53af8c9611529d6c7b30fe54eae987842ea75300cc0b992d6a74f0c9493853a583fe006421e537989fe4de29d1c34b06861cd29d0c2890c9e4e7e37f86e2a3b70ab48ed539d8c3a1aea9cdc083021e4e663e687b4a72f188c33853958f9604429c9c7d904014e4635f86baa71f05cc0d7538d89f6114a1b8c371265d4dfe9bf810ea71712fc0425389816a02cc1e8538787ee10aa9c2c02f08594e0e8f281eca7031cdc3bf537fa4f61f229bec55b02614c2e462930aa6f714bc0885379855a1be29bbc171035d4dd61fb845aa6e707f4122831f070e0f2a9b8c38707a94dbe2a9936d8c96116a9b5c5e50efd4da6954805ea6cf13f41fb8454a6cb0c0418f837ca6c719449b0c3f108790dc6402884306e14d7e156934589fa032a945c2872516090a9a0c2ad07a54cc615680ca914322843cd532789c61f5a990c38707ae0f2a975c08325d61eda98fc3f7085d4c5e362827ea62709e43bf530f87fa0fec39a427984f2134404b530584f21dfa97dc19711894bde02d92eda49e49c2418c83d10610d5e09e875f06a10d3e1a7872d06ad0dce3b483728f83014c3e0525189e64942973c047263d1f5e03687d6a5a3012c97b528380964a0a3cbc04d0f2d49e60c69278a523012c9a2424180e209028f8c0db2641477e2728508934f0a2c973490580e64cc2481c4f3264d240614a931691ff13ac94848f780da4b42479c73723bd23c603b89a691df06349a048e9831a4c12473c18d25d92396271930e91c701b498948df890247c23bbc7370eed017e023805e80b7011c02d405d808e0172030c04700c1052e037814a83fb012c0fe408780da021a121c07104850536037814c82a301bc0a8443f809a10fa21ec04d0879020e0368082894701cc251443b809a10ea221c04d088511060268440829f01bc0a742038096080a0ffc04b03fd0806025820082630124098412b809204aa096c049025904be024812e8253012409444a180e61282252c073094902160368084811301b4044424580e20912253c073094d169e39b85a680c7014403148cb91ee232a40dc9031035236e47988da914f23cc45347cd91e61f32462c8ff25f51e5647f879490e723fc46f485791fe21ca41dc8571075208e42b8822901f215c40747ef90ae1fba459c8c51165228646288a09137231444d4883918a220a3f6c8c50fd9235e47488d6910323a4440487191d221c2466c8e91199234e48288d290ab215447348c390aa230a455c8551155224642a889090c3215443048c19182239246ec8c111b91ff646087fc917b238c45e48a991c622a2421c8e310851fde47187f690b7240442d47fb92021fea38fc8f10e3d1e6e477871e80371e6c00d47958f2a006a96bc0d7008e4b5a9aec389032a0a441da535b808e062c06c821d006a05c496b532f80964cba938c0f5009249c29abc18b26ad4b0e02992c2a4471d5c911520580f248123bac7370ee912d603d84b4813701d404d409780ea025a321c7390c850c6639e831886371cf418d51af80a646ba104c053041108460298210841b014c106420b80a6082a107c053041d094e03c8252a37301e48dc454b8e76152a22ac05508a904ee028813a828301440a0414380a2050a04ac0750129026603a8098827f014409f413d80a204f2320c7390c81192639c86488c8b1ce432246478e72191a2a8c73b0aa1153639d854c8a931cec2a4454f8e76153a18bc73d062d0c7639e831c862b1cf418a47738e6e1dca8d6c0772359059e03b816682cb01dc0b2416b80ee05aa22bc05508ad116602a845888a7015422953598eaa483a8f4c73d23d1478e1ff91e2a34f014c8d347a98f5223cc3fa81aea5af4b5c02d52f184aa4bc2703ce0702ea37b2929c05124a54d5e03780ef02e2052a98fc481263d4d563148030a6a71b0c3bf5351906e207e474881ea53f036494f534f8d7e1c4a9a6c6cd0efd1dbe368827c8b4f169c3ab876ea6970a2c06e83dd05814d2636884d2a59b0654025832725994bc618081ea88b7015422d523fa51a2146460885090070a54025819525e2200c91f5347864a201a9a2c295032a0e2491f83bb1007200c479884c90fb215443e52a38f621f7e47f87dea4b30374039925925454d0e189837ca68303b4094533f805a10c299ec79303654cee247866aa67300bc21852ff837e07b294bc4490b11204e23492968f87204c1224065809e0192056c7c301594a8e27092a2a4ab013c92a527d8042018a3ebd27d010d1f3e47187ce8f83011c05680470f8223cc3eb92ff02514cde3808504a66b0f740d6533390c61e92476c7e110c9235647688d4a6630fd42535283a506) (ReplayFast.packedGroup 6 0x24324a4c9490176009c1048079213638ec855821f215d38ee03b8079206202ec013820907c63c524a4c0bb004e082403c8ef71fa2252472d822f21d1252603a8079042e39c470a8de107c639cc71d832702e625227e8c0af23a13bde03c8077207608648254ee19eee1df49f08919127e02ec0138255015e01ec03a80792a520f8c16d939d0d7207b43758ee107123bdc500ca0112d219e44b54a018d0e1a4c5004ef79e8a096c8634ee184aa009c0f680bb041201d403b8ee112ae267434981d920713b86770825b1fa240d2770cee11dde0c9c77b5529817602e47b34e71842e084c7384fe184b6095c7974f159fc23c544a44f199e320964859506380f601d426c4f77aa52095405d80b9015e1afc16d8f6787aa0fa2781c0791ece3c0c0b981751eed3c0e7b3807500f23b240b88f029e2b01d403c8f1502e6418aa94c07b00f21dfc39186ba92330dec9f789189fc342b47f083272135547e3478632928b1d5c907491b80f601dc2ec951e9233246c48c492b921a2454086892a9237243448d802506f6047405d80b907aa25141d9950eaa4f009408f55258bc601d403b8182aa470c14a90c83b11394fbe03a802500ee4fbc0bf551f8a32174a817c77d03053f4681783271fa154763478974a7c302e49f0551b80ea01dc80f8f6502ee3bbaa8cd4290501545e365827eaa232334318502183b2526a7b3c07500f201dc778902102ee3d9aa1cc4e92871543e03a80771ef75444784d50f1ef605d47844847908e20faa88d5112049545639e877ea59f00cc02e92cf11c5544e3ab87729dfb05dc0b88efcaa233dac0bb8ef6aa1f05c40b98eceaa1b0a8c0e3820aaa1711f4117862f173d54269749507a49e04a25d4c29d2a012e6e5d88ba9081e2e6aa82c1cd039e1cd2a81c071050e1f12a80c1bf04154cb627483f508864cb425354ff8caa1102a7ec0f5250953ee03984eb118953e611a821b21fd53de14a819d10cd077e10b81b903bd53d61a1813aa9e712e425f8f40a9e303941358096a9df06841cb8164a9db13f422c54eb853609a4a74c1c104a5539e01694bb2352047a10dc21b1d0a0884877421b8466086c1188e6ca9cb1e243c78d1ca9c71c44a2054e18f1e1e2466a5441997651043c5878d1971510668f8793197932ee3c787890f2232ea4f6c5e30b3e145ca2049dda996032c03b83a0939b27744e6841113d92776209840d13b95076a0e843aa9bf1af436184b4a9bb1d5c2d2920ea86b138c23594350881536e01994d989760212a6bc46b088153562da84a08f73096404187b92595534e3338210a9a3064c07a814aa99f4b3c04154cd81b61384942537b80824deaa65c079054a032aa64c58b298f1b0c35b54c5872a0f32a61c0ed01ea3b02a60c10524514a160249284a6234c4496554bf837a4b2aa5ec1bb04b64b2aa5dc62529731d7439a54b7859e1b44047827ea96b13c4326843ca96702dc03254b18e020b1aa57c19f01fe050aa56c569295713ec22c548789ea521a944c18d251204baa54c1a1072e0a941e554a7872e4812a52c75906ee1dcaa51c59f0b4610aaa50c27705c3039404b42d985c202d416c549f877a0bd41cd4c398bd202440c34b7198722dc45ba868f18752dc634c868b16e130e66208b730d2630e2a4ec29f07a9526e30c8632a933234c4635497919218ca94dc619253552562ef877ea927177c2a454918eb21dc2a47c51f0b9d523607c8164a9170a941e954898d7e1dfaa43c3ff08a95216367877ea9071cdca3f54818e6e4d4aa3fc6c50efd079631081e50c8551f63688432a8f70fe4215547990760c0aa3bc7310c8d51d62fd860ea8e7176428c854aa8e30bbc1d0546f912a232431887190a6151b628c854ea8d707a418d54698ebe1632a33c75f06a55196397864107f610aaa31c5170a95518690c92baa8bf09341d0545d8c3a1ad2a2dc5db095e1732a2cc621006122c603780730b76144445888970a65515e15283d0a8ab188430f8030a8a714642e6532985964ca2a28c11b063505e60868178a89f0b441f4544d849a1adaa25c61d0c855126126839aa88f0b44387544585ce0e3aa21c6cb0efd510608d854a8b7714442dd52b5854a0e5c95a543f809621ac94a924710ce00440ff543d80e613b4462543b8bb6174a828c3f70916114a46ac8d50cb106b60d693ad01053ff618981ee9faf3f5c0c98ffc9faf3f5c7ea819b20a13f5e0cc8195033a3f5a7fec197032a3ff2a1cc3f508e250de21e9435a666017aa19c0490ab623fc8f68130a86300ec02480d1285a23bca17d27b0f6150b60bb8082a8570a2c1ee83b4a8531cf439c81eea84f00e406c823508fa017aa12c6230d69508e14583dd0f8a21441da54218bc6061aa0fc03908ca10f4a0ed33300b941fe78684bf20fd506e2f080948c0b181428f85cca833067c07f8164a82f1b4426d54158b8e46b2a09c1ed03e600bc08d8430a8231bf432686e2a7670a7c9d982daa81f04141778164a81b067c09d540b83320c9c09454098a3e175c2fd85cca80f07cc0f682f1062d501606a803f097e021a9cec6c12739500e0b28169020e1732a00c25703764a2a9aac03700bd46569cb86f8a30b18ac9aa5183a30a13942779182a30b46542719184a7ff00b407d80fd08b64ff632e86630e694fee2d98608a7f3179c3bf53f78806100439a47c380e2))) (q (ReplayFast.packedGroup 6 0x3ee644e883b0615285e3c4878f142d382eae2845d0046007c2f085e30bbe10ac7dc811f1c153ee600f811f00aa013c7e18e0508f63ee27e1c46f08c2380a705c055009e382c7e184651f79576606c821d0512231494287a5000a016aae7c47108de3f32ae2d5cf201556d602a804f2ba256d28bad5c522ea12148bc55c588f65712aebc46508e211bc8bf4dbb9b8611dc6dd55cf8bd6183aae4c1bd25a1402e80595c92ba2573aaeac30b2ba73b8431c55d188de11c4235919aab9f402cae4805523114a4e1479292ab9b0c9c8b553eb842e4faaae4d00b00aa013c8fb8ead00aa013cadad1f71d72015402791f708ce3adaad3c5e108554466ae48ea8a19306340d9507d80461cec39c842ea04f1514ada500ba016569c22e804f0046409c83e8eb508be4464751507dab4e402c813907d08ba182c864845f2b9956d6ae795b4ab9b013cae68ea52b9f15148425155803e1cf48aa55cd809e34c43bf51558e760482864d5a72016409c83e804f1d6d41f622e804f004611a423191191d3d409e80595a708ba015402780231d4e409c23a91191d35409e805804f00aa3ab2805d5a72016409c2d595aea04f119423b840b00aa014c028801f204e44548048121023e422c189816f01ae06349e890d0a017569c22e80550046402c88c959b229d402ead3900b20fa182c864854500aa45548b995c788e245f28aac05508d6432e2419178a193035c22e805500a6014400f8121023e1cf4189816f0efe4214865846b2002442c8aa90c8a197035c0298051200a44348659155831a4f42842c023085e1b34215507d88ba0154011911920fa11ac840500b88ba008c805908522331514ae3500b80aa014c028801f01ae57348bb91552232402c2a2818d0242047c189816f27a2434aae6c45d08e257342a29180ab9b4604ae5c0232b8d572675084631d71571e217842b0d9a56d2ae2c47d231d570e1939168a31346242408483231d46268c484852319569ead380551f82015402795c19c0a120c7e255a7ab4e11acadfc4711f91569e02795a71c111e863d0876aab7b21a494a91eb10ce003c09555bb88c63a7aadcc61b0c8556de39787290b115646ac88e6cab6b007c090811f2b671cf48dd55b1852a4c62ad7c93d0ce71e244a0466f8ce61ca433753998bca518a813d15308ca453a785c17727313be677c902702ea3c2a77cc17702e23be2ad6d27b025153f625786b4a5130c9c14a92889c4b0fd42504df9832653f26eecddd1bf2375c0b98df69bbb56b46ee81751c4956b60bb81711bb556ae0ee8638a73302149cc8110ab5301540278e8b08d23a3aad3c055009e383c2348e04a86f00640039436ab4b120c84655a3896e10c2ad0c6c70c81567e30c8630ab3b0b441f6559b88d611dc8a6559980aa566423584771f71566602a804f1c0a117c70155978eb20de43b84ebb88d611a475d541f87e2507a741c213042e3a0aacad479293523ae17281db0c32526c3a888eaab27080c3ec8130ab23084c742558f8bba05740c0507b864e41eaac6d08108fa424aabfd57f085d391e02a805308e2089488a4e3d843e391a71cce39043e38f2832c225046a4192ac5c26905ad37fe7d38dff044a3e5aac4d5212575561e49a8921086e24b2ac2c2d103d9560e10e82172161560636781e928ee0c52489c917121e0d7c489557f80aa014cabec61b0ce142f602a804f1d16085c85e557b8b8612d2abcc7ab10d211ac21d800900b955de35886b30cd550ae0c7942aaaeb0a2496847978f2e07faab9c72f0e660742aafc19f0ae204f2951c0d5032e05d42da938b2546557aab8c5dd030d55be1f88461087555b62819369a6d2222aab5c4fd08a955a6839821d20d5559e37a95658c4619aaab1c4c92ac30fe425a5265831e0f6c932555f81de05d40a645c78b8e48a2aaec8fb04111ee61c482592aba052c00280150f7155763f387e5102e1edc12080070105556e2da8150a60f067414c93068f730a1c3dc5559832603d409855578092066c3e255558b92162aaa9c28f0405554608185790285553e0bd948caa9b0664098554b81c60192aa4c6ad0e69551e0c1942101f248a2aa2c13d06b1550e5428a372a830434579553f80a204f401280caaa7b014c10580270195297e52f8081145154ee28b95398ebe1cd2a9bc4110a72226444e88cd107618dc38d8306aa6b178c3085533812e060aa98c61b0c8154be44188cea8f751ec320552d8c3a092435b552b85e6046418d5529883a00c29dcc07b00f24ee2a3cd47911a1545e03a80790d9e07a414053f3a7e6017a9d4c0bd017601ec03c87290eaa260a774c1d90c7123560fc88d49dcb4ea477484b91dc94ea625d84bd20094a5e0c593a8a4cf1d543b850e9804e082284dc5a52a25418e48c80bb017240e61ea83e6a06b178481a4f7980f601d436184d88f371e6c44d85309eef226c3cd4f698d8e1dfa4c1c6bb0d7a1afc37c49499ef23da40b98ecc9233246449f89491eee1e244c150358d92418a7bbc78f1ce23c563c48a1a9e0716a42a44ef78c663b8646688369ce301d403c82d12a2d0c1617283049293246449f89491ce139ce3ad92969ce31e244da49678bbe167ca3149639ee605cc7624949a7c201d403c80772a4a3ddc7708949128e3c0ca93891b0bca259c4b1814701023bc24a4c02704aa25249338e3b9e06) (q (ReplayFast.packedGroup 6 0x278c20989f5103221144f789af242201bc4dc85eb0b7227f42e4903123fa07c24f8c77d0c2127be0378071288926e63be89de930313fc498c2a70195221627d856920a121fe26188231109130636086c51316130444288230f162602260c77d131625ec360806d00e6130c260850110fe185449889b90f1e27da43fc77d10fe1852498c4131261260603680711302282c4f3c1dd04c921fe4bd807300da16a42d586c113de1b14af089e70a02103c260887f119627c24f3c78f13cd5786346868b13cd27c631c81dd2bc127be3c78a0693bf16a430649d3837e08224dcc5af0b56277c20989d292f71b044bd86c313dd25ee4bd86c30d7e27c24bdc9b90d8a25ea4dcc06d00e20774132881d106a26e438d8619060624dc3c7835b24ce578a4dcc07100da0774132881d119620d4a8f86330cee1a2c49b95e30eaa1dc41ad830305ca1e4c4dc959712a9578e36189f292f71b0c4bd55e18f1e25faaefc2f506a1547e0ed951e93731b0c4dc498b8d7e262c3c5898ea04319f481055dd853a083aae8c67d03b208ee11d949b1192202aae6c3310419572e0df820cab8f2314009843aab871cc433855b58c3a1b0432154dfa9be1adaad4d24f00b9569e177839cab4b0fc421f543784ae4d2a3cbd4370f2d554e0de9552ab37177c2a546978d1a1a5aaccc75f0eba115aabfc46b125947de3ae861b0cd546268c491f6a99f039c16f48dfa3123adc46f8eb8a31357448c454bf8ebe15f41aa54738d2e333434c8b9e8d2f1a6c34b8bbe9733104c2088b98965300cc59452278aea489a2e3c1070b8d476e02780e323b5510e2408508a72b1f64097536581c60252989c1c103d94c462eb85190b9d4a7e0d1948ca2e71cd4987913f8c4e00c289bcaa5151a0d845904b3587e612e42504b3187420f52597c29506424a0a594c0cf299e016a592c04308ea18bc20b4b2396462c9459781db16612c960eb81d916692c8e5918b2903ba2c92895c2d70d960b7a893c5e32885434607b833302754306126827ca17b0a74105508585160384723c70523890116022908508ca11ac2388e4722f942167238045009e56627f8c5110a61391e7f88e47008a117401195af0eda16942d5957f2b0d41f62e481668c8f07ac323505ba596205ca815055863e52a20d6c0d10359409e232917c9feb14a439a4ff1ab6a01127a6c72f0ce1391e0278e472b523a32723c04508e211ac8ae4dbb833635be2ad812a987351cc215492da04e11dc23e918c924b0664ad843e18bc61dfa022c925008a015484580552b490116496892500aa014c02880d71ade011461c818d1fd63fc494f87ab0fee0f840da4c39924a24b406b803500aa014c61c9115227e08749d84c39924a24b406b805500a6120c0d787f5255230e494f911a987301548a040459ade249406b892d006a015408580b100a601446dd8e47008a36bc87a8ff52b3606349d885e328424c4c85e40459c8e24942418d6f125a035c01a804520aa03b40c68c3907c606bc3fa87cd250e043c9b288ee987336ec4928e470906416c496905501da35bc06b80350216030402a8f4d07ae30e429585e70222061c3e487cf258a49ec3d5940b25e6430261cc45d125a24946b78e4708ee120c6dd905b20aa03b47a683d7021603040588055004645e42158c3905ad416e02a80532235415602a805120193d3602a95cd2591391e6dd8d6f124a24b402a805300a2454c88a900901da391c1eb83e32b864b22723c10b00a2015480480ed01ae00d422e80c10162008c16b8c39231a11f4723917300b610ac3d3852b272936ee4848d6f924a24b406b80bf016201540298051003e05bc0bb81711ade44548048f4d20b606343ff816504aa0e1c6dd809304d6434489592f303720a3c9884dbb803e02fc0b2838700a201548048053222a44fc82a929f043a4c643d29169102253bca5f912a9adf24b40b7892508ee120c6b7817700aa3d3c492907d016202543ff86d1017e007c0b385db00aa13246dd877ea0fb02c404a87ff0da202fc00f81670bb61174269907d0efd415602a801f05120a54147913729de449a6b7c17102de01540588d6f1df2415404a900b899e13443bf4ea982ee03440424ea78ebe0d6250bc5e728c5249602780551d4e249446f8ea8924f008c2ef95a6924b249c2ef85ab009e01547538d2d0efe285c49285010d7e24ea50bc93d0d92285a493c04f00aa34b422e89270bc2402c842877ea54701049514927924e117402a804f00462494215840d1d353c2e01d80d11e15402e02a804f2b32402c74d5599ab763a9422f8eb6a0173a9c23a8eac93f711d4753492d925a27ecacc900b0bd61842accc01f0bbe178c08f95989c3f117c70f55bb88d256eaaccc04f2b323822adfce651cc6118c7364df5864e239a4fdcdf508fa11dc4fd80552319432e12e8086a04f432c8b94df580aa24b44fd8053221637d47e1c225121d382e36395309beb24b44fd805522f127ee496846508d6571a4b2c5f311861f72496ce0b2016117402880231f86409c215854512ca11c47b0855b294624b24b2c04f08ba008c215854500a237d4707855b294616ac4fd869d12c9409e705845d204e3f0cae595bf009e3822aedc8750945572e7e1804f08d657062348e0e8f3b1e742834fc380aa013c7e195c11f8157160dc81fc9f87382c22e85452b95) (ReplayFast.packedGroup 6 0x3432608cbe90f1a304264bccd70f1a325ab66c5e32d97168c30a4f499e924332b08c1db2c215b263ac960aad8f178cb5d56c58f16342ab61d68504cd5b063a5874d18d95afe1bd83e6ad7b1d54b0556bb8b5e1852b5cc0b70c115ade3c58caa99df103c34a8ee88a2714442898ceead6b01144db562dac5a2a12b59d20907d95ac6382929cad5f0e041f25479a8f218cab56c75b0e6a44fe312913ead5758bc01856a982ba0e72b53c41f0a9d5a9621696a3805e07b2a97d52f19795a861578260ad3f1124249569d8d921372b4dc52129755a669638502a0b70a1c82d56978d9246eab4ad5210a6d2d9e0ee8b669eef3ddc29b5693815a22f42f95691828a0602b47c37b0ee12d9e5b38bd8ad1b17a4b434cd988223362b45c7592d130ddc3b85649ac920d741b48a44ad0f1b249c0568590462342b41c1d9148557460fc95d0ad0307e432c567f805604829a2c055268912568e88494acfb0774b07567b97ca07645c65679a7ee116ab3bd5e90c7159d60908180ace70aacaae56718a4246fab37c5210e6959b63e58864ac370b940eb961aacd754a43205669866a0e6aa45c3a129160e72b33c1bf0ce159962069202acc7186c3224f5988923d62b30c6c72b71597e017842aa9731ce430d94b8acbb08fc03e82649827304c1b28a7898272da41b78c12acb70ae4130565986d22962afed5fd14ea29e41b28a8aacaf01144905655ac960e6ab22cadd0f122b6aafed6432c8a57f263cc7410e8e1d0c63c56538536594607282da984b30941b78b76ac9f0e741cf80792c95593603b8079073d592e17d82fd0061061603b80750309533603994ccac932a441af8a46ac8f032405b82daac8b0dac1ae8aa2abfb57f462a564386c20dac548564187361abc39a563f822249240d7563d8e723da2b1dc6c7270155161de82f52a8958e60eb8302ac6f19c4336963589fa114aa3cc71728f158ce3be870aac6300b408e562f8eba189c39a562d86c20db45bf562b8e761b249b55629993a02045f556278eb61cd2203c6c7080d58960eb8bb0a88f1b2ca2356238da60abc387562185ea0e8ab0fc5e302ce0e82680c50f1a012d760ee81db16b958763968770ac370d7c181546f882651bab0cc0b701920b5ab0bc7210e4619aab0ac5e10c21584e2ad8edaaa47548c29c4b6783b62d9ab08c695219d5166a2c8642ac1f0b9418152d9a5b21c4ab06c75d06a954be1b48bcc8987130ca978636ac1716bc907560986b61dc2b03d5b90cde1c448fb9232880f00bc20356058102130ab01c83b061158062eb93808c8f0bd41de839c880f101c1fc864690630cac4188304abf757ec5a2c791168957fe46788d11076226c184871d0a6d57f61af8b94abf72d643c68b42abf3326c3c68ceaabef076ca4d4f598eb619aa7aac2f529751fae3f585ba916304344584f399eaa3ce43828f58abeb1a743428bba99f7031c1e94caf995e1e343c48cac995f32bc3c88d0c99ef33ec3c5878919ed33ee67c878f19f53286afa878d194157d6651879119f5308e61195f38f22534a611cc450f1a308aaf8c02d024157be0159228abdb148401855eb8bc24e02af4c89b119d579e20383f90c8157961a995e3833e03fc0b355e18c36575e3aa866aab9b043451f55bb80620bf48c4c5230e69237e8c488de968b1e245a255838a4604dca345579821a28aa985c0e126151fae3f58178aadb1c843bf544589f21c3a90cd44524324ada64fd56d19461e2c64f556d8f1a1e4c67c4d658822480a6b0cd611ab21e1c6b24c438f121e3c6215569aa5a1e2c3c78c44aabf2afc21b8ac4aab70d841b68a44aa773ee429c4ca18f12328265ac789196954b662187891881546607c8122a9ff2a2ca7cc789151953de3a087471835534e3c48c24a763035c9d854b181b655b2a2ec5e32a8d1ee614587b8a897015ca7c52eb81a24baa3e1c1950f854b9e06d92e6a887036ca2154358ef254629a3c0db2af1419611093469fc34194ab44f199fc23c62a19c0e1296150b602594f6a837035c0d7541589ca17daa08c0db286950360cd9432a7ff13c4a0852cd852a4b329eec4fd27fd476e03a91daa1831b1486050cb807a432a9c5c2212b054d0623895baa2eb575c8ba51df832e556a8dcc73b2a75077e01b81dea1af13c4a7f50c381aa4e2a824c5e3283540de01d942ca06303549ee4241852209027bcc0df23bd269e06e89a69207067448148ff809a23fa47bc03311ed3c0e2ef8f029ea30724ae64b3589c22cd27a0c1a320f93aa601d8ea89e571b14a964a038bc23de24fec0ff2abd27d633b949a93c70aaca6949b983524d024d7c0ff2819262e363944a91df012447748e3819e238a4bec2ef073525ee360945c8b8f068c2e34783834650522dcc2a3237113064c5806f00e601b403884c10d7e1b14360897d140607741328819108a27bc4d790310b723cac77d86a7072e3d443c18f408b7340c435f84c10d82280c4c5897b00da01cc03886c512fa077413288211106130c20789e3082627d440c884513de26bc90884b700de40dc82489b90bd6026c2dc815d13f940de81886bf09821b04501898b00da01cc03886c512fa07741328819108a27bc4d7806f0d4e09440f890d7206e0e5c86187838f062862818c6ab0d7e13043608a03131625ec036807300e21b144be81dd04ca208444184c3081e)))) (q (q (ReplayFast.packedGroup 6 0x3dc09f58038556083ac00c10d06094cc63769330a8f31c54a3c57ffa67207c2bfec4e10a095fee10281eaac3b587418a49df8bbe277a312c625089e19c2bfcc4f709695e3639e978c917317cc0a687e111715fde311866ca88b511437686b4afeb0dd490f57f386ea4fa2909d2130b6d5fc61ce87272fdf1b0c8dd533781c24cda00dc3f30086006abf6c17b02cd4c260239308afd701e403a827b12a15fa60f5977124095e7e01a80ef02e2035c0a6979f00b92c9625c8b24afcf3d4422d9679005e0cf410657e58336155c84157e389de55babf0c4e30ab255babefc3ff2992188c22d57dd80f20a8c06557db89d20fd421d57d981de062c0a657d78322506abeac0ff1e815f4e0c9812aa6fb066c9be57d187e21184be7c52f08293b8e7758dd9044a3b8abe6c61d0d6d21be44a886eaf97036402f55a981ae23bc01a95a8af931eac02e455f8c46513228ac0ed0a2a157a45fc851117d5f1e955805caf8b1cc43948354a933526432d57c38ab64d1abe0c2eb074e0caabdfc73b0e6a14f418d544d8d8a5132bc4c6672e4950ce1469432a30717ac8c151898d7e4622a0bc091282d5ba62f096baa3b71774b7450cb8352476a069c0d3219540de0689036ab7b175cbc441e58d9e0792a73c02f29cd494614c9250a513012c944528180924a02a11c18f28454f4606b93d089af0124ade44d589ae1df426a57bd831a420abddc47700720172a0ec8050f56016c00381fea68f4d1c23591eb11d2005c002941c9bf301bc6fc57b9859e0b2406557b7a3fe047abdac62508a55ece4648638af631adc2dc8674a2eb5de416d5119a2ea4462bd7c1370b125d542c357ad826e0d52bd5c4eb0b6a3892bd4d7292e715e9e395872d02115e960718096af47187c21186408f73034c3dc5761aec21922bd0c7310e520d4abcfc7e10f4d5e763328734af37144429b579987522a3abcbc1a907a15e563ae8670af27061c0c18cbd81f20482648cc91197959be3af966eaf23437475c821722415e3e523836715215e3617694baaf171bbcbbc870eaf1317eca4757878f121e445655785a4920442bc1c385216123f641d88fd0ed557be211851b0a9d462637586b6a24b1d6c8c450ad80ee01e41d04f29abde094a78ccf19224a3ca412e90acaed301ecbb4578183520e72bbfd7292a715df605780bb05ad5dee05880c105ad5bde33796f723c51a1634e8685178d54e628f9538aef30a6c15086b6aeef0a6c1295775833e04f292ec0c524b95dce3638642a18700fc86157638f125d8abb8c2ef062d5dbe0d09228aedb00ac0f5576b877a0e02bb4c3f900615d8ebb18a8caecf1b9442a8852aecb04ac9adc00f1189420e076812aa0af0b441414fbda106443c750913b1f7a4d6c82b518389d6460abb1c36d14b55d86215861f0c855d7e20284b4aebb06fcbadc35506a2069409e57598e725d34b38c7392e7259c2b5cc0b32d715d5e154820aaeab13ec22a5753a12e3ae48a2901711ce4482ba8c55b1bf1324664883a718fd5d3e30e86c712f61aec0e09734ae9b0bb4a9c574b86de296a1abc357069d5d261b783651701340629181088a27144c6808cf0ae8f1ce41f05745a37e5cb4ba24c558eba5ca439a4c4b98963152ba2c115062d311e1d48c46ae8700d402e572799a21a1c5d3538b87ee5cb25bdcb81170a0e9c5cb4b79ae4e2de45bd4e7d9cfa39249c5909eae83075c95b573f86aa46760818734a323464475d919cae7b11a42418e8aae77158c2b591e4ae731d7c8c457378c861cc418a57358d761bbc1295733822a00c2b98c61d0d764b6c321572f87060c52b96c2f105e600c2b94c2f72e510cce1998734ae57031c22a571d8ae6159c39a5659984a1e24b2c4e7dae3a39f2b94c2f900615c9e1d683b317052576022895cae4b0aac10555d98e721b1c1f04c858096576262acc8507663152b91c31d06360bb41c1572182a60602b8fd52b06360bc4018571d844e084c72f51359d1e44d410e90feaa5f1d7c29182f90e69311664692b7185d30965658c252a5e3112612c36b18495c6e54185ed1501468e28091a2ae330e9c55b4e7da1d64e2c73e571788560484176930eacb32a2cb2c8ac8ae2b2b24551836314b1320e1b2836f1489313e64183b3189d312e1d683a9189527964f280450f1227aa10dc21b046e08cc1118e5cae27592452157118bc64e02b87c0fb01fa1cd2b60c7412d815c3617c8350ac87590c87582251cf9505e2f494168f8706f43e1570b8116060ab84c0cb01165172b21c21f046a397a9e0c8110fe1304eb218c12877f0efc9e057078d8a0f82b82c08b059e09fab81c29b05b55c0615082daadff5bfc3c9878d163d5bfe563878b15955bf627d849aa00b401457c56fb8d262d8ab7cc59715dd5bde3ad866cadeb055430455d395b21e2c56e500595b616445825001aba60c0a70cd0051c3211ac80056f386be2962b78c8910a095bbe2c493d50b055bb63a0874718f95bae2f18614add305742e956e784ba2ca2b72c7010f395b8e05a80b307a55b860ee81db16c930a62f1860e97eb2fd40ee8c28adbf0fdc22b56dd8d221a4c3458ba293cb01144f256db91ea1daab6ccc790ed5126622485a309315b5e2f59534adab0a7c1e956d38b465a7ab68c69317253296288850f19495b3e1be877096bf076c5af4cd799ae1e2c6694d0dad8a) (q (ReplayFast.packedGroup 6 0x399403b8e3100f239dc05c8025074204ec1e58e1b1d260e2498e4683927263f434189690cfa19ecc7d896092d363e405d802712d2082c732821903f2393c4ce837703dd1a0e341867d0cee25c2341ca050d0625a2c7eca090cfa25d2c7dc029206a126cc408496b1f34ea43b854598d9a5162c7bc72d062963d6a4384d8b1e700bc01682feb1e31b3432044a98da25ee425491d6b1df01e403d939ca1830934860828131db039404a58ebb13e47a2c67c7390e7a633ac6bcd3131ae3732c74c19103655a1613396850c6d639e8fc83ecb1cb1e3459058d988d611dcc6c58e38b4651d2c70c73b0e7a28a653a8a97021a28a2c6fc4ab0d6963761b68a52b1b71e2458f58d9b17e371ac6bc46b1b8d6356076819b0255634e0df9788b1a3036c06c8da4b19f09cc0f948d98e360c0a3d1c7a311b1633643188a2b197057432358c9870a36dac63d3332fb563163c68ac8b1872a243c58a8cb1830934a4f58bfb15e3702c5ec1b931770a240ff58b98f663aa2c5bc86310b162d62648430b16715f4c0958b181b65eeac57c7390e764c7ac56c4fd0e1562a6085877b0e761cf4c5446f38de61c32c55c58f314d62a60c2892ab14f1dec30a58a5950228cc0868aeeafa30104be8523b81c248eac51c75d06b1628636286230d6d627e126825103d95a063a89680b13b600caee870cb13743fc7fb8327229559061cc87832c81626607c8f40a7f31cec9fc5897855248d410481c9062962562b491e2b1275c3c018589186820822c47c2a9066a5572c46c2f10629622e36781e92b7162263678642af535ea4018588789fe13dca12578183465e02c42c51f2ebd56460fc82eb065543be87795911cad43be877821d042e42ea877d0a7044e43bac41d7230709620621885a9085961fe0c9819720313f760c9818b032e3f72c3ec04701b20a1c0565655805e009c0109654b09f611c113984eb0f71cec2ec877eac7f03b40c6963eb0f3175c2f18166b0df1df413f518984da0b622aed2010a1e1572811c6232311343ec378d0f02ea408ac3bc6cd0c9161d62f3854eb0e71baca1258718ef60602c37c1771a1d61b60bb81711ddd61ae3c48acab0d30a54100504b80e201bc8255867837e0d1cc32c2a90411618e2ac97bcaf83033c02f4f75831e037c3e34f658ea207e4be04e7d843639f22a8c5e50aa118c620786309e0f16ac9074ef59dea3b4a68dcd1b1d8d3bd67be81731ed9346e7b281731ee9343e78381711de930ee33f8d1b177e2f2433b8bc4982f2efc5ba81dd16c92f760eb81d9187519fe6879863177a19fc5dd4bcf979e305c0eb8bdc979f076c0ec8bceb0c719e43458bc29a1f1a1c34986991a1d346e68d8d150d06344268dc67d0d1e346a9d6c6951a2906d606881771d524eb40da50e9a1d2032ac30c21d1e4d617e18983ecb08f00dcc23585d846a0182c2dc03700b9615e18991f4b09b1fdc415582f841e082c19e88fab04f00a421657858f122c52a82c78f163d500e07a812aa4431b043bf4f5f81ea0532089c1130bbe151430a4f5daa0a094a6fbc4f70b9255825f7c1a1072e500a089c0d1305e2fbc03e94211bee00ec29583d7304e3d7c9108967146606d451e87f50fe61f343d981110226020c07895c10b5228b47ae8a22ab83177c30a522192ce0f5c2ef852b0b564874307984d306a38440c580ef2f093d7e29583d701a237dc01d807d2842259c5f785df146606d43fa87f325521f343d98cd500b60444089808301e23d7451e85ab0c293d762ca87450d3a0db43b592212c7137dec17896717de177c30a85a90b56615cae086110c2a221403e94210066616c0c5818d1bee5dd47ae8f5eb0b7184430a8885276228f434e98599f9211ac7e255c18bbe60bc5f786150b5216acc2b8611110a5702c2bc07d28424b7696e8b46b0ab13dcab05853947a1e2451f584d8bbe6132c28d5052409613e97782c0b09b183c3c1854ab0970a2c9304fd5831e3f52c24d6310859611e113805ab08b1e2456e583f86f6472ac1bc5590b315f1e2ef873b0efd3356019805c99835f1c0d94bef8bbe1cec30a85a90b5633543bf983719ae1b2c3648bef01023302c1bc73b0bbe60bc30a85a90a8a1dfc308888502ee05cc0b7807d1bee068cc1f86cf0da260dac1fc5df0c2a1cec2d58cd50efe60fc3649843964261063c58b1cab833814ae08e08b07f2bacc1ec08114e13d762358f5c99ab177c39d877f0f1205dc0b9982f0bbe18542a285a90c2222143c786bf19aa1b0c6fb81a302de01f4c1e86cf306f60dcc158164b07b303c0408ce8b07700b436186c1085937de7b68f7108d637da1c5c2eb071560e6995897d293e0e02c1bc1a300ee1b3c368842d004600b40b385fd2f7203a41df83e8b06b069c0a05833905a269ac18c34706760faac17c5df0c2a16a4033523b851a48eca19582d94e60204576582781da609ac15c02d085960a651e878f1475609e0c6817700765e16bc281b28fa706343e98128b04b0a1c1635147b04a43d41939146b04b0c941919102b04721843dd582183de07ac3678640b03f1b14b88581d81be06bac0dc1c705460822c0cc9d3302f02d48e8581581ce0a7416f577581fe5dd2c09c4f507fe116ac08d43f087a603e009801925a160361178dfcb0170a8498a91c2b013119c28157cd8d825f32374c4f30dd1601e365827cb00b) (ReplayFast.packedGroup 6 0x194481f407f88e224b200ec07f017602bc03a802500f2009c03b897512f200743ac83cb044a08bc11b85d12d162534895938105021dc490781ef27de047440988ed1256346c48648ed8796089400e875912f202bc05d85d12d1625343b893ef004a0474117823722564e04907802700f201d414081ef102623b44c1957d134a01dc48d85ad129626240a3847113b523b6a8d890c902700949f7811d0b1e02bc05d82df130601ec03a806b004e01dc105833106760cd43258e0b0816150449588ed1c7623c47608f6f1ed63dc47b68f5b09d20fd40cc8291102523c671d838900ea3c2448648ed91e254ec4c345d1879600743ac89792d1202bc05d82d7046e08bc11a804700f601d40358079004e01dc0f585d1216242dc81990b51e2e42ac105833b066a13a41fa8471019e192c7f190b3087a064c148879e90f7258c7b148799dfe40740ba8f72879725e4722401d92f263e400e83cb10f225621e5c01d12f263e443d894712ae256c05d80b9070e0e9c1e588ed2686543a476c0bb12f202e41c383cb003a256c4ab83a7015e01d403c88ec90f7255c4ad80bb017202bc03a807910f60df44b88313079625641d388ed92c22644bf5487b8bc6061243cc97106f9174605d80af004e174200ec0b9017625e41e9964d0039174616b81eb135500764bc801d00f6009c03b85d111da21e447f91ab26b2182c2e9487991da01ec03b864b12721cbc43c45d180f601dc2e88979003a02e405e80af017643a411289ad07a601ec03c807710f640ec87290e30b6a26a44de83a7133121ee4bc801d017202f405780bb21d208944d693e100ee0f4c7eb804700f601d4035887b208641047778fd3207e13ac23880cf0ab60a443cf97da90f74f844bc80bb01720f4c112801d017a02bc874807b10f644147f491030b6a156c23889db0b4e27e24d6c0bb01720f4c03c807721ce441c43d904492f3565c831801d017202f405780bb2b2e43a403c80772c9a2cc4398897910f126ae1128235045e42724a6c07500f2009c13d894d03dd25d64ba807931de282433e868f141e408c50a46839ce21a0a4d2c9ad12b21a24b0589a4934705d4780499d89d20fd44094993942a1e2c51049899df23bd24a6c07500f2262203fd8ef00fd252e4a3894d0d12252a4c8c07500f23c624c4c6cf04fd1a0e34189c692f31cb4ae1496b9d8a18bc76849398bae174a47fc939142101fe7e8807e8d071e34510407f91fe01fc05d80b913221a0c5078a11135a565c1e889c307521d6405d80272d12082c4b581ef1cc208647254683932223fc03f86830ca2264c33e867b0cee267405d80b9004e565c3ac83d12d12082c4bc8959131239824c9c0bb0172009c5048a0d1356565c1e889bf0752082c730499191fe260e03c8077278925a671e8e4291ff01fc34188ff0ca2284405d80b900f201dc43c8731166238c449cc78d138523fe05d8027042202e403c80771cb638a443c87311662398471883a310f70e244d18993075a26d243cc0bd017601ec03c898280ff02ec05c807900ee01fc43c872d0eba2cc243cc87b272e01fc05d8027312224e443c487b8c4601fc05d80270ce26244338807f127263ec3b88a0912ea1a544f448798ee225a22fcc5170b3e16220a7c545085d01fe341804d00f601d4035807900ee28144c893e11bce23fc7eb85f91c22376470a8e211c3a16d427783f5094e0a442da838910f621e443e88170fca1f1c8ef814f00fe00541204813809a035440949cfa52a10f247fcde711da246c47f8ddb00f201ec73c80751bc200a4b5e842f139e39d26edc8ed123601ec03a802900ee0e246ed8e332d7a10bc71789cf89aa4d044e748ff91da246c03d802900f201dcb5e85d7085e174c399934107462692476c0bd0172537430445f98eaa264493393e11bce192c03a802500f201dc2fc8df11c6e39ec1c4829111da219494c87e1297a534472a816f02ea478470648ed80f63abc1fa84e9005210f422e846311fe3a8a2fcc7550c9601ec014807900ee13bc2ad85f91c6639e41c4829111da110c22083f108ba3a7447fcf07085d23b603b807b1c6601e473c80751bda219494c87e1297a5344728816f30ae381a2fcc64b00ea01dc47f88650fc217e47138ddb071203d48ef45f991fe21a445e91eb0ab613bc0cc807900ee38ac07a85b52ab223b41d985f89c4f192c47f929509de0664026806b00ee0a44713886701aa38d26f3c07b1d2a01d46f3875500525af4783842f26823a4426a89cf897a273a713c55b0b6a4cb24c8c7550ee201dc03c96212b2e0ddc7278991131226ac4ac86952d7a26924c4c02703de01e403b83a9137e2624713895a9323009c0f7807900ee28344da89791322389e0ed8e269c9f009c0f78e4f1c8b39144bc4e4f80f201d472580bb015e08a473f896192c20b5a722c78d12b538c6b269062933b267450a4e279c4e0e24722496992d22822502ca0912d225d434a899db1f627a24b8c07900ee51c2476c07900ee38ac70a8e7b11fe23b48ef4969aa3a28522e8c5d70ba125462188496927302ec05c807900ee0cd459846838d0624fc3aa877100ea02ec0578079004e24e4acb837703de393c4a8827b12c344ac140495180ea37ac03c8e7704b65df44a882291d0124e63aa80bb00f2009c03b82090ce21cc449c83a1123124e605d80270412))) (q (ReplayFast.packedGroup 6 0x36c439c873d03de06fc0db80210e7609a45078431096e006c12a8d4302464b3c69e8d3b1a660a3c01a805d0f4a20441214d438e721cec5078431096e1dec12a816f030623dc69d8d4311164aa403082251a91350e37d8f790a0a351c26f81a312a134e639d873d1ae634e447b816f02ee048c6a845cf9a6a1ce439d82731b0a173c696c3f93169173e69a82731b0a35cc00d873b0e7a0b2c37d8d891a5a017401a85ce9a5b13843d287af10c622447bc94430a0a363c6c684b7110a34b46c3930d1b22192c328820b1af534d616886fb007236d469a82731b1611dc02e92a90f5e222c6a18dd91b11350e1398d8b04d6006c16586fb10da22447bc8d8f09ee350c6b684b70a1535b66b68d909a8716cc2e48d431ad535b625a858b005e0fbc6c390230416138c21e86511af5350e0c5873b0e7a5e7c2e74d3585a236d401c840b00361dec39d873d0d961bec26e8dc11a8a34e423b8269141e01743d788911ef2351c6b684ff1bb2350c25a85b30b9234d40c1818b2f3e048c6994dd989725ff26e0c01b04aa281401c873b0e7a017447b87a702de05dc3d98123280a357a6dac7370e7a36c61c296591ae9367e8f186b499871e1c6614d6d8e461ada696c7390e764ce2649c297044a1ef24a8c7390e7a0b4c3659329265601d44a382808b9f04846a8401b8e6e1cf416883850e7a1cdc16896590036254407b80f91ada324c39e873923e63604015877b0e760b2c1688d2d024a060c13593c68037031c4a880f71ace03e46b681930e7a1ce48f98d811926011c075802d00561dec39d8725059634b40d48db50b9e04946b6806f0ef61ce439d816f030609ac0488d9f086212d40dd8dad1b62006c2da87e5029934b66b387210e4e0d4c6d582091b2e085c0dc92cc92a3007c012802b0ef61c8439387370e7a1c9416982cb05a20e14b2c8d291a5a04246b3895101965c840d083531b560824c7083271b2d254664982d10e7a1cdcb2c83850e7247cc6c08db301b600b439d8951085e36b4a858db69a5b1cf439b82d1070a1ce48f996591b0234a407f8d2b9ada1ce439d873d1aea61c40b89543144e076c5114951992600dc26f8057005a1ce439d86cb0df61174c56805d0f5e224428284b712a134a639b873d070a59646ab4cc7948629340868a22994b036c2408509192b4bf402e4c9385a60b445a44c478b262ed25a4d1d1142928369638504940b0b4c22e8a05141a37346e1847100d234ba506ca0d140a1174c578dbc96770e14a334a0d8e6e1cf41688385141a11f416887370e7a59646db4a2189e649e2506c2d1141a285639b873d070a59646944a118e6e1cf41bf95fd1b6d283e0179434941b11741698064940b1174502847508ee28268e48d30940b1174502954b141262bc6e084831a552826c6b8469090634b2502c6cb08ba0b4c502845d1b82120c0328d2a940b1dec39c873b086613641fc842e94030a4c37249f98dd65fda4f5d28509ae27a600b843a93c3278485f90ff042e3a3a4f0c9e1044a086472449e1a13e08bc72f422d845a429c11b8e42845b08ac1168e6c93b70e840d0839a93b327644ed8de3043e377a4edc225046a3c824eccf3730c237ca4ebc21b2c8644d24e8d799152127367f08e391c81271eae68a8c938708641128e58937f3f7c83d906a93571cc43578b3091e337fc4788e0f043a3e724c1c10502c923c6478821f1bf925a68778983135625a24dec20b06b126d63c68a3e935b0eb462349a998ce32341d38ca293232dac5ae8b8e930743bc114822f043239724bcc6bf2f15008e35f802307971cdca4a402380461afc38586ed0e26260c90793a90eb21cb48e589790e6e1dfc1e5920905a20f8c16a837b03465e042f09711024a026456e8a2d1ef62aa41d98a9287971cdc35f877f25b21c2c37589832396483c395982f0eae1d64396897913221bb42f589b90bae5c4430481a32f0226a43c68cd118ba32245a48cc7074e051c1e59052935332646268c9319022cec64a83b305d632940a39214934b2b743c68ab893330d7c524414b81ea035c01981730296020c12a93032591052e07a87b50f621edc94387df0fee49c4980814a92f31afc38586eb132225e24c9c46b08be3a924c8d4ad295615ec9074989a3921c4a4bcc6bf0e26472435f897911bd261ea3d843293071afc4bcc7370c161dfa2dfc4c70b7e61524bac02f085d2426523878d14b5008e35f80232701030e75a84712315008e061804506b61dc4027805511be1784305802281871afc38586eb1212537406180bf00aa014c4f09381124e175c2ef85e1279a18244e889cd23024444328917692135374484877106b601144ba8978921317acb0a85eb29ba25d44bc804506b6472c011c6bf0e52030c0118975096a1aeca6e871329e224224bcc9eb13ae17b44ec49098eaa02fc02a801f0b561844c3c85e3023e2424ac3898892eb1afcb0049638a2e589a0c2c11b0bce06124b0c78f1e29256e03d80792721255e28785930a6525362d48614803b63bc4a6801d00f2408c500494d803a1e3c78a801c929701d403c93c2928f009c0f7492d8b52566a495c97120c5246e364870a921b120c23e8fba91ff0a4494048f1844a08d47cb48ed817602bc8959380803b007405e802912ea537422996bd08b51a0e341899290271cb4398866a8ba3020426243cba09e) (q (ReplayFast.packedGroup 6 0xa4c7678edf0cbe199485b8ebf0ab604a476d831f254e26e285bc347028642d6080919ca163011c93c88c51d7e062c0c78ec11d9e0d1ca5750ab9d863b5c06680b7006e011c03886671dbe3b74149848324f2231473a8ebf032240cc32581d30f4a1eb43d7926d11ba22448558ec70cce3b7c76e822f09061bf434f944312d6414476c50ab83760a3c10b81fe9bff039c6eb80371dae03340598d330156138427184e509ce3b547698edb1dbe0ffc2be9635302611746ff8667063e3bfc76381fd214f493402f506b81ce375c7618ed7019a02d48358ec7214e41ec10550a7819a039c6eb8ed71d8641ac76380b521563b4c853820aa1573b0c0738dd7031a01c40238ed7019a11ac9a3855b30b63b6c3d287af255223144488f0105263b3c76f931b26f1429e06680e71bae3b0c017818d008e02dc22a845b08ba154cc2d87a50f564aa493d87f71e0204bc8648ecf213b0c7c1eb96e2a0f734cc27084e309ca3b547698edb1b0a604a835c071031a0a3c10b93eb24f24194ad8831f09ca139c7668ecf1db63b7c829c3e31371413e09d8ebea08b0a1c12b984f26424b2a821c2a91a6600ac08290430e6a5ce43ad8210a08700ac154865f04154106431927b20820c7c1a3812f1d7d41068d791a71da6192c220903f88e23b723b4ced91d9a1dcc3b48a58a0770abc7eb80e8a06715f476d501d89ca47127f4d85d1db93f8e2738ed69fc306a435889390c113dce1cb85c700aa06a427d94cb019a0a946998f731d96039ca758dd71d8a3f8476393eb20ca0c7c9e78ecc9fc3606ca86875d0682198439a4fd781ce3b2c7e98edd043e08cc1148ec71d9a49d47624fd39dae039c765848f1dba1c1452b87131f2f1df430a4f73872e171c0d48d331ee63b548f185c90af648a435992169ee73dcc1cb85c709f606a4a658d331f2d3f1e1f984a29f2f033402484e100e602b43fb807924b206cc0b783d729de52a4016862318a93dce02494872eaa3b5401694ef02de49627b7c64f1db93db68e48eca9ed7222c44392872ec93d8e02780e701953d6ea1097d49e434cf47bc4f1982de059278bc18f0516231278ac471046e10f499980609e130f6c0c78071052202b4932884f02de4d741da8ec1070e0592780c0710522219a77fc22b042e3b3419d8ec69df308dc76e4ef5a61e00c2777c0531a66611c02d8ec5037e00e4018930f1da13ad6070845f111637643828edc9d5f06240c6818b1d7e3b042b680ff02793a8e1a38ec69d3b069c09e4e9587be06ca740c6511db939ee1178037287139e62738ede84f706fc762927d039334cc01781cb039239e40e38ec903a602dc0738ecb04f6095c73d848d1dba19144b5822916c139ee0178d3308a636143094e79891e361ca5984529cef4efcb094e7581b6017a72ec0e10e0a142272dd6791da539661fa83f31da63b44728c48d00d1393e02587c725a221f400c84a69c9301c4ae44e459d9252a47604e43843e3b7271ec45d00cd38ee4d38ec29c7303740c88e2e9c6f007476e4e3589c63b5a719c0dd1d8538c6364870c9c5738c47648e2b252538c627d81a9009e34cc15294cb072e171c761818d1d7e15f40b69419295e17041a58d891eb938be37f864f043e0a24714801103fe38ae40488550dc538a6144804b1c4f1f14710c8c10dc5324e3278e11192538760c88ec29c2b3b0c074818f277e3b3a708c00300224fca706c07309c21ef2703c10318a937fe0a1955102024ff26f8d3191d7d37b6c0d8ec89bc721ac76e4de1aa1a3b22435c4e3009a11a46f08de3286608cc10f82291d9a3b1c76292751d863b3c0c7886b296a004c842486b851a21ac46093fe9bc7378c119821f04523b347638ec524ea3b0c6f3c3dd1d9d378e38080e108d2138c6f1888b0a11378e380864d08d2236c3c886a09bc311a438080e109c64f5c4174ddb834a05042b68ed908da3b726e0c2ad135536f627886ad1dbd26be4d78db59d8223860c58ec28dcf0a64273845308aa154c2be864b1db61e1c0ce86e7282a22f44704db18dfa3b5a6c6d4612571362604581869a1f047c90f49499a1e25226c3c56f0aca1cd26c2c5750af623ea6bbc0e1251532464e89719159527464e88aa49897312c6484d73898e1dfa4e3c9c715f535b62c087349ab75ca4a33458782721d7c2c34a2594ca28940868a5c9a8f351c7e384bd1dad351e25f84b91da9350e1c482449a83036c9b48dd89a7f00bc0e5977308612d261f894b480370b4400d82d3169134f6375870a940b13f45024d3b8e721cf4695c1bf03dd2816bc48667005e116a4a8c18d0ab204ba47fc4e308ce142200dc7370e7a0b441c2801a859701c447f401b8ef6185439e873b0036281409082d10e6e59646ba8d29059634ac3bd82d31b6618440d192e31ace063469d845d008a16c430089509a77035c37d985b0f561ebc3fb8891035e142c0b784b7012928161688d37140a0b4412a88f702de1cdc39d873d070a59640928d2902ee35d269cc0cf259d34de39b873d070a596469f4d358e6e1cf41c296591b0134b639c873b1a59283e25c8dd90b9f576c44442cb85960b442e780d7019e35cc9628d368b9f281469a87390e760b2c16882550b9e362c6de92c504d2351450795a3259d173e69a801b0e761cf412a85cf1a7234ec6bb8d4111ee05bc0bb81231ab534ee39b873d05a2) (ReplayFast.packedGroup 6 0x222c28186b11a8d4d0e76b8ec309c6037c9a391c91bad4ce61dc8e811d8d4a9e76b8ec309c6037c1dc8ec7052a3a048734d6f9d863b5c0c480df1ade1f7494388910fea4cf447f4d6f87723b1c4a88d6f254d4cb60598064a653035c761524fa49e0182990c3b91d8e089498d8edb090a01843d292a924f650b476781a503423afc760855729865f4a98ec28f0d623b22965c3b91d8e012c0c4927700de3b040cf81a12595324e112829719254c6e1dc8ec70312069c0d48ebf2b623b3a965cdf11d9d4a9e1938ecea4cb1ac476a4d6f831206940d081a91d7e530c6b78eda9cef0a349654a21834a06849328ebe877302cc7578e7714423b0c06b8047034e3b6c0d28ecf0772062402d87ab25521fdc953981b1d923c0498cc4e51dad4a9e5108ec3034a3b3c0c4833b23173b341ed81b29cef288406280bf017234cc01b80391d8a3b440df820b04121d741a281331de92c962428edc944302cc8e88ec31d7e375c1dc80d714423b7c8c581bf1d8a00dc02d87a524f62c940c481a11cee530c0954a219bae035c1dc81891fc6288498c8003000a00dc9408ec5051a0a4c5928ecb254e3b2298cc3b91442035c0c4931900b6003ca835319808e0ee40c480d714424bdc93b8ec105320684767530b806e3b12981c0b327cd0ee696083b8a6031f74436844087733b746eb80c5045e08dc7628ecd13a60cec19a83b8a31703141058edd2f123b4c104831f0c96062405991d11bae11c49808edb09de462c75f855b24fa47b4097518b834a0cec7678ec31d9a035c1ed80610f561fdc8c58ed6a603069c0d483b99d7e0ee476152cf9d8a08bc76e52cd8bbe153a93ec55b0881288618f80b3018a0824c0d81bf1d923b140388293259a288493e8dd6a59b02cc8e88b24a47f01bc9404d4380263b24221864b2a192c9676e83b99bae035c06283b91dbe48fc592822f1d8a274c5d498d3063e192c7698471259a3b6c0d18ec124e21f748f5886d0f56017400488e51dad2c9691f83b91dbe375c06b8ecf031203140238b25063e48cc762803730060824c0d805b0cce06dc76487a525523b4c1488f01102213bc76d81a31a863b02592c3b91dbe375c06b8189018e4b3c762803725ee016c76087a50f4e068c93d885b1db604bc09485530ab6155c00b8ed31db2199c82898131da23b545928ed6a59f0ee476f8dd701ae634c7698471259a018476d87a503464b1693d9265a4e23b0291fc3b91dbe375c06b8ecf0312031c0628ecb05160f7411a923f063e4a34428882d28564d2c163838704aa1bec2dc86f91d92199c1c48ed31d824b340d18edaa47f375c11a8ecf07ba0a2c06b89d31d8a00dcc2782571d9246bc8d38ed30c961ac4a1c8ed48773375c06b8ecf0312031496292651d82068c76d8787247e3b2c37f82350772269c18f882913a64aa4c238ec4a47f375c06b92651d82068c76d84f3258a062406280bf0172011c699923f045e08dc7628ecd037e274c9668ba9063e0cf41988ed30cc21cd40838ef51da24ba4a84935b0f4948fe76d84f3247e0c7c9198ec524f349e4928d81b00e23b2291fcecf1db61e1c27980d703124a3442888c124a2192c5d4897724f23b121dcc0d707ba08d491f83b8a59b035c2ad84ef268e3b5a964c26905b5499696281891bae01bc9328ed30c9a13c42388799259208bc0df8ec4a4cb049c0a281ab00de4b1406386d31bae34cc966802f039606fc0e38d851d8a116c117866924f223ec27692651da94b369628dd71fc64b22965c6ff058d4b2607a806f031203143e052c5818a375c04e829305320a347648ecf1d96071c0d281a11d7e3b049538ec5006e08bc97b92b9863e0822953d233079253aa881c055003a032ca65828505520a7c7648ec71d9606f488181ff101221549d0529d89be3b5c24180db0a114a2e06d9308944306a47618a211db549962e294de9d5f47446eb4e77838e3b240df8ec5004e008493286671d5e39dc7695265838e3b240df8ec50aa600bc0138021249a3b4c2ad8edb277e41ac0745259838e3b240df8ec50aa600bc013802105263b7c90b93bf1db6156c7698667249b13f422d521785263b7c1438ecb1d5e41aa73dce7b0c96600a0a1c1a5028539ee04e92171d9648cc73d8ec4a42f0a1c6f64f15866a3c54766521589ee3b6a8f0c6fd0a1147162718037090639d43d7889101b61c0c284518b81b663a2294c053068a1cd49878103235214a28c0c4e11f8d45de37e8edca26b2c9476e511187ea10f2883d393025d441622e847d08aa0fdc7685103803a19443278ed326be3b7a877c2a31d9201c414e8ecb00920a1446287f11d8643a61ee81b29c430a8c7648071053a3b2c1558edf00920a1407084e70e02389a373cedf0e02139c070864b050a03242a984490dce3afc024819921ce3b1c1518ec91c42540a873c19900920c9c8728867254a4ab400a8202a1cb003c00895928dcf113c37350e38e024c2a858c18d031e42ae75f83471d9d3abe03886671da6013476e80cd016e02cc05a80af2156375c7b18ed71d863b2c2718705050e095c114929d058606444178edb11223abc47f8ed8a157199c7698edd019a00dc238822f00be1e9476b90ab09c6139c76986671dbd42ae7618ed7019a02cc93d8863006e192c0388d3321563b4c235941111ca39d42a980170f561fdc85880a70522))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac01685b523be1f8c3f492a910fa230c25385f300120fd42a98ed32c6a117479053699d8e0a2476580a3004a0a149b182951d9e007c065828f1d9200ac90282cf28ad4d8e763828f1d920a2476582951d9e0a5c76f809d050a03ac0518d3326c60f541e8831f05f23b0c1eb83e30d5e5cfc1a587d31d7d4d8e14b8edf09f23b5427e8ed307ea13fc76d828f1d920a5476780ab01d60e1c1cb8ec10b6a477c3f4887d094d4d7e9b891dea6b7028c09e45cf89ce3b546a3896b07e6173a96bc19120394a763278297044a07fc40488912539389e01580a3209e139c510864b00923c6496b8ec7038e3b2476e807105261bf471352d79e3228840db802701460a5c96b807100e63b2476a829b038213d47628f631bae085c0ff926d0f4a4bca96bc2970092139c51081b70146219c9568203064a0c9c7668ecf053e3dca78cc18d1d853a8e024804b1d463afa6f0c18d01d60014a618f1925ad23960cc92a9009228847808ec90f4a218c0078017118a0a541458ec71d9647e46eb950d0c96199c4728ed2940b06640248a2126424ce43d292a910c649ec09781290aa6003c00b931d1dbe281476984e311ca3c043258de0a6732884996c1f700b94c860cc80491442000c0048005006e04a476287dd250e2ea4436864b11ca3b4c3338edf263b139c14c8866a6370874be5530384563b1291fced3247e193476e523f9da60fc4271845d087a4a5444591771ef1273e7688ed307e2138c026807b08ba288405184f7247e3b7c7618497009e039c7b1932326560a7c7638ec91d9e19540c789cf1e0148fe27b80a305423d8c24b513590da3b4422e8a211bce3b4c02684e311fe0fc4ab786fb0e0210f42aa8edf0c963b6c35893791d923b3c038818f1c2b0f74c254de788ba20ac76d84e51aef397476e482b87fe015422e8a211a663b743828e5d0a16139c25b8edf0d5a162c41586b10d4a4f342e28ec51d9235dc926866327fa4794b9698209aef1c1402a8d330af65dfc90d91e50e6a278c17981f11d8e095410f81bd1aed25ae5108ed51a8e236e2708502905701541578edd003a20ac70a8de690573b74114801d03a6117402a848d1da225ac4158ecf20764efa415c70514420f744d38829105620bc46d87f711221a7c864850b0c963afcc598d469bcf0abc6eb80e9044e4efc6f392e69c6f13f405182a11c6e3d8a42dc28901ba06340dc81ff1002491c42d91351db61394aab8e49247d44d627e8569312a22142298ed51da20fbc89a510781463dce1f183d29e43035c02e4df98526090a26bc4d708750ee676e83b907fe0fdc7688ed709aa351c23a8acc877313ec761975508a6154c2b4857d1db23afc1dc8ec70cce3b7c76e801d1ade3b5c479c4e711e535be0518285051a37e2479c18d0092288437e847f1ed614221dccedd11e63b5c27d8ec3014600741dc8d6f050a0a246fccf631d9535bebaa864b09f6114c2a9857d1d7e06346b78ecf144239246fc8ec91ee63b02479ced71d8613ec229857d1d7e06342ba85690aa65d5432580a31a6602ac2738edf27fa3b741dc8d6f1d9e0ab4883831f064a0f5476682ef11e60e026b7c327272a61a21dcc21f1ed9028e1dc8dd70146117499643b981463b5c0fbc4831db9028e1dc8ec71dae028c2728edb03523b3c0d38ebf064e3b0c0d194c31ade3b4c2708ed507fe139c76f8a2128161f4c3ee931d11221bec28584b70b161bac303924c81473b5c0c48ec301463b3c0d281a103523afca618edb03ee3b642ab812b0fba22444558f790f1e166a0fbcf211bae35bc9818ed281473b5c51081f71e42375c0518ec307723b1c0258189052a02b43fb931b1d7e069c76d901d0df606cc98ec0b3018a0f5c1ee82df1d954c6e1dc8ec700963b5c51080a303120a5443392ad064e080c00a928081473b5c5108d6f1da60ee476380c700e601bc0518ed51d820ffc0cf81a103463afc7678edb21ce154c2ab8453091e3b62790cec31dae28841dc8ec703123b74112931b1db601843d587af0fee224479052cb8f263de2649c8910a05288606f8ec283ef192c6b78ed307723b1c0fb8dd7265a123476e8ed10c9e3b7c9328d6f1da63b5c1dc8ec70096062451098130aa6324c05688c5117a221c28184b70b1616cc30385f31db5324e1dc931d1d8d288676b8ed51a8e0fcc0fdc5cf0a0507de3258d6f1da60ee47638189018e07dc6498455290e0fdc76a8ed100e600e49a5930883ef0ee4763829503f607dc767924f1441324e1dc8ec719263b6476e82252642000c9654c939ade3b4c1dc8ec70312122c76e8ed1044a324c01c8edf26124996038923f80e649947644d6f87723b1c6b78ebf034a3b3c14a8ed71d86037c91f8dd708d6138c99c87972697089476e523fa47e4cb2953c45f276d48fe76b84e31ade3afc0cf8ec100de06241dc8ec700963b0c06f81a51d9e0a544339295034e3b6c06380c508ba407437d92a71db2155422090d70c961be476f4d6f9dae138c1dc8ec703123b0c06f8d6f0ab63b6c0d481a31d9e3b04a618295064e48fa953c45d09223b749b18ed09adf3b5c76180df09c60ee4763804b031202cc9a38dd7254e3b3c0d08ec100de4ce46b78867252a11049a1c45d00c935be99c8ed71d86138c06f93471bae35bc76c83b91d8e0a5c14782891dbe3b24765934308ba12442208ed1252a) (q (ReplayFast.packedGroup 6 0x4dc10641f181fe3b040a488271d8e0aa476782a31d920e2471989ab1bae04044d783a3055e07c476683d907d62e0a0f8c0ff1d820404081809d00560cec0f8820c935f08d476e49abb02e0522470cde31dad209e7f187c31c661f167178edc8f8703fc6da44a5a2063b720a4cec302923b7c7f180ff1d82062c4d78ec702923b7c7b789af1d8e012c07f8ec100de0274012801f0146129406580cd0f8a23040a48edf0dc636c476e4149a78e009400f80a3094a032c06687c31d9e26bc763804b01fe3b040378103020202740168d331bb63b54470882727421cd435789ab1d920c7c09b81bd265e2004956929910ea219c1228149279d209e25288e10df21bec69980a301fe040408187c31d9e376c76a93c7004a007c06580cd1d820274075834b165e0f541e9838707ae482476582c7104e1f848ef8edb0afe4e52470cd33014603fc08081030f863b3c6ed8ed50c964ff44708ed29bb71ab43588b2f0e6923869e38025003e028c25280cb019a1f0c76789af1d8e03fc760809d01d613a49af8edb11c201bc9419811063e376a9afc04b00de065c94180ad063e1f949af53cf8c46129c92683f51da54f1e01284a5135e4f167638e4fa1ae3b72597c34b166121f63c585f4894b40fc07f8ec111c2137c4d78ec7009603fc760806f013a1f143e388c110fa241476f84a509ea3b4c76b93ff1db9129607f8ec100de027426f89af1d8e012c3e3887d120a3b5476f84df00de027402587c710fa219c95492950f8a23044bd84a50b6a3b6c27d8ed31dae19541fa86e3087a140425144a589be00b425384a507ea0fcc25b8ed31da210b422e848d1bae3b7449cc22500c1241626f84fd09fe13e47698edb120a3b523e1c9af1d8e012c07f8ec100de02740ca8b2f207e1f0c26f84fd09fe13e43e38ed31db63b5443e89058b6a24123e1cb2f207e03fc7608195135e3b1c03781030202027401280a31a661f0c32593fd1da63b7486b93c51d9224e43588edb1daa13bc2da8e4ea78b02740de838925264f0e40093a9a532091286bc0a3043e08947658f631bad24e635786b10e6a24e49e147c3965e40fc07f8ec1135e3b1c0818101005a4e843e193a91da91f0e0168b2f21ae4ce4769903f01fe3b04037809d032a26bc763804b0202040c9d087c710fa0fd402580a31a66129c2d993c30e6a1abc3e153c38afe182286bcb2f207e03fc760806f013a06544d78ec7009600b4080810327421f1c43e90d70fca03ac6998edb27863b542da91df07123b243578735094e0fd4769858124994f0e76093a980961ac43e1c7c31d914e8669993a11db613bc2758ed31daa35b692686ad1ad94e8699c93639c6a3b4a99cc57d2499435e597903f01fe3b040ca89af1d8e012c03781030202027469980ad26323b6c76b84e309c23b4c76a857d27fa604a597cb2f207f288476b4b2f9dbe03fc7608195135e3b1c025806f013a4c2c99c80ad10ce22f494a8b2f0aa64d8c76990d708ba019c81f8dd6a6c7154c07f8ec1032a15f476d8787282a3b5a597c0ff1d8201bc04e8195135e3b1c02593390f8a23045978edb1ede1e1c04e86e8965f26bc763804b01fe3b04037809d032a4ce443392950f8a491c01693e51da619549b18ecd06422cbc1018e43044200647658dd7087a11748e45363b06a26bc7638655009603fc760806f013a06543e2924702060404699831f067e554c10192830e6a3b240dc8e431d8a3b2c30e989f29d54ce608080ff09e613c42768edb1da63b548fd9812a617028c985875b0eba0502985c103020234cc8c4c6230e6926be08181011a664e841a687350c4645da3ccc6610cd21cd20f8cd3326d23b7c278864b00de3b7423889af0f310276142802b26c608240f88edf013a3b4c9b180ab01d6028c699831f05f24624325865f0dea4da476e97390206149c75f86091db64df43ee886d24fa11a476b5189a6c60a148bbc02b041507c69b1828500561b4c14c8293051a3b3c7648ecb03e2082410594250d7e1b148c483bd04a507c69b18285005608241498ec90d660a6476786d3013a4d8c142802b069219ac105409da6c634cc0f88ed520863b7c14c809d1d9d410e016802b13c6199c35682f92615027614293630056082476b81f11daa13d41498ec90d664d8c05580a7013a03ac0168d33063e0be41a383492e721cd475f84530a4e04a422e858b0fba45dc25b96f083e34d8c142802b093e4ea417c93391d9e0d1c0f890431dbe0a4c76492050d8a50941055043805a199c92685232086042299cc2f926c600b4699829905223b7c76486670d5e4c2eb9c924c83e30e1c9d4831f26c6029c07583471d7e07c46eb81290faa1f8498584fd09f63b7c76d829323be3b241cb8ec0a6174d8c142802d003e009405180cb1ade3f5c76f866708a907c676b80a727524d8c1a38ebf063e03ac19a812923d61eacbb8849f005607c4bc48ede83e300ac369829312f63b24126933903e24c2a9d4d363050a4e860158208a72f477c76a4e3d88d638f46eb5371a81a3afa9b4c65f2f394d8e763828f1d920a547679369072e00b4012801f2c964d8c14b8edf0056028c69986af26e23b6c9ca85232b7615fc08453959fc24e4e2938608a6e33b1c1478ec9052e3b7c3588ed5052a3b3c9b483971d820e1c1448ecb0146009414293631ec6375c76180ab014e) (ReplayFast.packedGroup 6 0x12401586672586606c1048edf1dba3b2c76482a90dfe38cc11a8ecf033207c4a8183a7105a60923e1c8150c961f6c18f81491d7e00ac761818d12d61f0c767496b80ce052475f8ec3031a0e8c40a801f004a028c2238fd71dae3b740658a21055a0a7c1548edf1d9638bc76343a392d60e8c767496b8152205432587db063e052475f802b0f870c9c76382091c423b5a1d1c7c31bae137c00f8025014625ac06582ad074525ae7eb83b911e73b5c2728eda8f871f0c26f87db063e009401580a311e602d476e8235044a3b2c9918ec691e708244b547c391e6027c05484df102a192c0a48ebf013a03ac016806108ba114c2a9812b23d650743e18ec691e7015c26f87db063e052475f87a524da3b5c27084e709ca3b5476f8edb191e3b1c76e8327064a08944798ecf1d9a414c07448f3902a192c3ed81491d7e007c051832725263b3ca658ec8902b3b5c0a48ebf1e3200b440a845b029223cc6eb8a2108aa11742a98ebf013a03ac0958d01299a47ac76a87ab191e01844b5d34b1d8d23ce016881508b636d476d85691db2115422e855302923afc04e80eb004a12347618edd1da20634479812b1dbe1f7471b88911d96379c4b54db5944200b440a845502923afc2f5819b09ca34046eb8d6d891e184a680c02d102a115422e845b0aa6052475f809d01d604ac94291eb00065f2240ac1491d7e027407584df09f613d476d8ed51dae066c0398a21250a3b5c51081491d7e012426f84fb1db6066c04e84f51daa01cc46287a5005a154c2ab84571db2122c2478ed12f76375a3edc1491d7e012404e80eb005a1f6c26f84fb09ea13f476d8ed51dae3b7c0cd807314421f1c95288910aa6155c76c881508ae11742458ed11dba1bf46ec48158fb613ec76d81491d7e137c0cd8ed71442027427a8ed500e601243e3889109fa3b7c05b844700ca375c76e848323c11f6e76b802d1a0211543258453013a28846da8edb0ad23b641dc8dd71bc635b42408ecb0fb647ac40a92470f563b1c02e80070405378e0168d0108a636d476d85691db235b48f584810f56376a6daca21005a340422a864b08a6148c2a981491d7e02740758d3303361394952806f21ca3b0476381050f31340622e8d0123d61eac6f18dd71b6a3b1c40a8ddb1d9526ae4d58ed09bb738cc7f44c8f9a66139c8218ede902b00ac40a829d191d36d66f18dd71a0247ac3d587db248e117404e8ddb1b6a3b2c04f88149bc734043ee889108ba0094246848f1d863b5c7688ed912d644d476588151c6e39e26dac45d013a4d2c6da805e9bb7087498d8db5800e07f2680c1491d7e3c6468044a5894a3b7a6b6c1491d7e03ac2a9812c9a03052475f80eb025120560a48ebf01d62054150829d053e0a6c76f8ec71d9e3b2476e864f2aa6491c3ed940a8fb31f64aa9481582923afc04e80eb003e009405180cb1ec6033476b8dd71d860634094928123d6000c3d5932c83e301c40a48ebf013a03ac015819903e23b2c40a8ec7053a2cbc9408c8f9fc63b7c333820a965f0a744f1c02b257120560a48ebf033201c4024809d064e205426f84fb09fa02b476d8edf109e4c1a120cedd21ae201a0f8c1491d7e066402480eb005a07c4763832713c609044268c8e93c7137c27d84fd2a063b6c5978ede83e307c47608107020a052475f8199009200ac699879913c6032426f84fb09fa0844a818edb1dbe0c7c597c851260d278e69981f11d82041408387991a023b54038802d0056116c597855309da35b476f831f13c534060f88ec1020e0414016802b1a6613d46808ec70f32116c2a987e71adb052475f80eb2a9a1f6c4288c8e9a0313d440ac1491d7e066404e80eb005a06f41938241102a0912120d287255a04c49b7955283e303ac0a48ebf033207c40a8809d0b661f8c1208ec7064e06f40168d0108b6154c95e95589a03192caa98805109e323ea158ec28fc713ec27a8edb0b6a3b52120c071013a052475f8199009208fc0a287e3015a47aca8188c1005a00ac1208edf165e192c9cf8edc965f052475f8199013a03ac016802b08b6154c95287e7863e0832120c2ab0cce09023f1c149005a00ac26f87e313c6199c17c8d0108b51f8e26f8edf09e613b476d8ed52fbe532439891fa83e3052475f819900e2012404e87e30fca4a1c05681f11d8e1f9c15583a29357509c76e47e789be052475f802d005609043e1c66707473f8c76f42418422116c18f85532ab107c63f38851102e1f8c95681bd064e09040fe82b726b9052604e80eb005a34cc07f810102063b0403781490f8607c476f82a1055a0a9c1558ecb1d9e3b247638e330712012c98583a31da64ce476d8d6d1daa477c2759268874705240f88edf05563b1c1d182a71d9206f404e80b505423b2c4138e8103fd209e10e8eae874705240f88edf05563b1c07f8ec1055a3b3c1538ec9071206f404e93c283e305240f88ecb05360a747648ec7104e20041d1864b252647e49a58dd6874705240f88ecb053a3b1c07f8ec1053e3b3c14d8ec9071204041d189ab1da6195455849ab829207c4765829d1d8e03fc760829f1d9e0a6c764838902020e8c064802d08b647ec76d8edd0f0e193c647482781fe3b040a481f11d960a7c767829b1d920e2414e8ec7037a02749d441f1829203240818101005a00ac69988271d8e07c4769879908b6))) (q (ReplayFast.packedGroup 6 0x3b4c3e08ec70caa40fc10081491d7e02747218f190f85080681f81491d7e3c643e08ec703e23b4c1018ecf04020a7c15282ad1d963b2476f8071037a195472195748403154c3f381491d7e1f047638201064a3b3418f82031d9e07c476980a31d021acc72187c48d671f0476387bd1d82052475f8049013a00ac72492d11d9206e41cb94a729523b14a75825507ae48f4765420183e23b4c2a987c11d8e1acc1008eda840707c476981491d7e154c3e08ec70d663b6c19382018402080c76f926509fe3a0404e87c11d8e00947279282840708043e08ec703e23b4c0a48ebf0092027432a87e710ce4a0c94a92ad1c86080c7658019087a3b5c2358815a3f2375a3f3c6b31db61ef4760801f004a028c0398ed509ee1724b5c80ca84031acc76d87bd1d82028c064820100e63b543ecc5c90c1108063ec8ecb016a1f0476381491d7e012404e8867255a080476f82a71d92209c997420183e23b4c04e86551c8608023ecc7c11d8e07c476981491d7e012404e82a105363b7c764865500e2490caa947c18f820a747658e3302923afc1548ecf033243ba3e0ced7207e1ef47608107020a052475f809d01d600ac69987c11bae3b0c0c687d91dbe4da49328211063e4a023ecc1f11da63b748fc886b1d951f060a48ebf1dae40fc04e80eb00561f6478c87c08fb307c4769846b0d663b6c3de8ec1005a01cc0018ed500ba13dc2e484b50f5e12dc64946b380561f6476387e705524ae43ec8ec70fce0aa40a48ebf033607c4769855b0f7a3b040838105013a03ac0158d3326fa1f74436903f254a01c403980131d923b54221864b04221acc1a487348fcf3b3c0f88ed301d6052475f87e726fa1f7443692870fb23b1c0cd855b0092027481f92a51e02350a3f3c7d91d8e2cbc7658e33063e052475f819b005643bc10447d982923afc3f383270fb23b3a3f3c1f11da6205476f865502923afc0cd855b013a03ac81f90e525491f663f38ecb03e23b4c40a8edf0caa1f640a48ebf01460c7c1928f731d991f660f88ed302923afc075829b053e3b2476783270fb24df240ad265207e052475f819b03e23b4c2ad809d01d64a123f3c1491d7e066c0f88ed30ab602740758e330fce3b7c93292848fcf38cc0a48ebf033607c4769855b013a195472187c28fb73a043e1d43f301e110a3dec1f11da6052475f8049013a01bc0c987bd1d8e1f6c76588e11c66192c3e18edb0ab613bc3e3886d24fa110c22e801925a208740338dd68f871f6c47087bd02920514bd381f11da61f0c2748ed51b7a19c23e1c7c31d9e00943ed8ecb0fce007c0518e331202032c0a48ebf032601bc0a28049013a03ac01687bf0fc2241418f83d5070e592c0a881090b662052482c06f0f7a3b1c0a48ebf03261f6c7658e3311c2192c04e8e4325051f0e3ed8ecb0f7a3b1c0a48ebf064e1f0a3edc7db1dbe1ef476381491d7e064c03781f11da60274075802501460a8481f89011ec6375c76b906509c63b34ba892811db60c7c19390531d9d24063ed8edf02923afc0c9806f03e23b4c024809d09be13e427f87c71daa3b6c76b886d120123863ed8edf02923afc0c9806f03e23b4c024809d1d9638cc48287c710da238427c84ff1daa3b6c76b890187ea156c71e843a91c33b2c0a48ebf0f7a3b1c47083271d9e0c7c3f38145005a007c01280a31202052475f8d3301460514bd387db1dbe3b2c3f388e1063e1ef476383271d9e278c76d8e33032602740378049120a1efc3f080eb01460f543588387272d278e012801f005a00ac6e083d52c9656ec9ca83a0920b052475f87bd1d8e23841938ecf063e3b2c3f387db1dbe05140f88ed3005a007c01280a309d23b54358890187aa592c59848e183e23b4c71a8ecb0f863b3c71987db1dbe052475f819300de07c4769809d01d64a942ad8edb269e4de23e1c7e71c661f6c76f87bd1d8e052475f819300de07c47698049013a007c01280a311c21efc48087c310ea154c2ad8ec91db6241406586b11daa0fd4253896b8b665ae2470c1f126c51f9e71987db1dbe1ef476381491d7e07c476982ad054e3b3c76483271c6a1f0a3edc1f11da623843f387bd1d8e052475f829f1d9e0c9c81f87da8fcf40fc0f88ed30fce23864708eca8fcf052475f87bd1d8e1f6c1928ecd064e3b3c3f391068fb707c476984f10fb51f9e0f88ed309e2052475f819300de0274075831f207e4a023dec02b0f7a1f9c71990bd1d951f9e0a287bd12d600ac4f182a305520a747648ecf1d961f9c3e149e38f7a45da4b5c1f11da6052400f80250056028c26f84f109de3b7c76d82ab0422032c17c81090a4e205629196b88fb7052475f819300de027407592808f87052475f806f00920e24a118ec28f7b07c47698e35029207c40a287bd055640fc32f8ebf032601bc7698049013a03ac016801f004a00ac0518d33015a47ac4f1937d2ab23b6c2a984ff0c12149c62a82088f7b5e9c409866b0e5e04221d1c105020e1e620f8c1491d7e3c640f88ec702923afc3ed83271d9e027440a864b07461f0c6eb896b063e028c1928ecd0f7a1f167b98eca8f7b052475f87c31bae0e8c40a864b013a03ac0168e33043a1f1427e941d23d604ac2a9845308ba38443de47c59c660e8c3e28ede92d70a7c1528ecb1d9238cc10e8e4883e31f0c6eb83a3102a1f6c18f81491d7e) (q (ReplayFast.packedGroup 6 0x1c1476b44a79d86080476f82ad1d9e063c1538ec900e238dc7658edd05563b1c10f804b050a38cc76b8705134e20a441292ad118a4cbc27084e5064e3b5476d8ebf07fe4ce2100cedd003a013c04e82010c96193c3268ec71da63b5c51084e70dfa129c76281bf2a0200c405a83ef07ee0ffc0328ed11daa117450744a79dba08043268ed30c9e3b1c32584a7016a072410544a79dba0804325864d1da63b5c37e84e71442193c763950d1d920a4c00e80a300ca11742468ed10a12173c44784f5105a4c8c765822904ae0b0a100c2011dad0eee1468866840308047698edd10d63b2c8e483bb1db208047698edd10d63b2c23486fd14423b0c2488ed1104e48fc94a8edb1116273c25343bb877624dc1008ed31dba11a437e8a2109e2013400e88ff1116224494a843d08820fd42aa85591daa3b6c75f885109ee35bc3e343bb84023b4c76e886b1d96039c23486fd144213c4369801d014619bc99183bb09da3b442488ed911fe222c94a843d08820fd42aa92151da913b61008ed30da619bc1dd8edd003a028c4358ecb01ce4c8c23486fd14423b0c413923f252a3b6c44584f7094f376476a43bb9dba21ac7b64201840213ec309848f296509eeb19861084033b7400e804f013a34cc10091f91d96087c11482331d8e3b1476681bf00620fdc200840330420c343cc8735041a1d7cbf342019dba007405182011d8e09ec76580e7264509ee1008ec704f63b0c1dd8ecf031e0f7476b84e71dba1bfc15786d31dae1c444b7896d24750eee76e86ff055e1b4c76182a904123b5c38890b1066a3a8c2738ecd12de0f7c91d42019dba00746b78ec304023b6c0c884a71d9e13b47658e330dfe0eec4d344ed84023b6c2538ecf0f0e3b7400e8d6f009e028c073932b1d924a4c40488550dd1129e2798edd003a3b0c0518e391d960a7c7b142019dba00746b78ec3040202a40c7818b1d9e3b046d88e2a84033b741008ecb1c663f8c71743bb80963b7400e804f013a20a441292ad287a07fc76a81b707fe00c2100cedd003a35bc02780a301ce4cac7b18ec9053e4a4c7678805109e22f41dd832704023afa1ddd293100a213c400887501ce027405184ed10064a4425383ba90074a4c4009299037a0ea412244ed813a028c40183b5094f3b041c392290b66172476a84ed1cb2129a3dece331d86027416389a707be1ef476743b98512138c23486511cba222c94a92ad274902960528ec3031a0a240258edd0e0a38cc00e804f08fe407476d83b91fa6123448284e709c23b7c76a93bf10563b3cc19888e920b0a240258e46814b3b0c0c68289009638cc76e8073014a004476a83ff09ea241476c847f1cba222c7b592ad0aa64db40ff490580e63b540378ec100e23b240528ec3031a0a24719848f23c6521c2a9864b21ca439c18f92b51d9d210e271818d08ce1564421801313d5210e2338842920338cc74a48e189f20a847b14873813a4d6a428cec30322062c76d8f5b1d81210e0c6855909ad209e271845f26c1205676587051c66082c0df81c71d8a3b2411494008fcf066c0ce90aa8f8b1f0c76d84e514422ea476280370f8a13f476f8edd090608bc37e93d900bd1f161ec80a32a791f0e05184fb0f860a741ec953c8f871f0c76c848109f634cc76587c508b6154c2be8d851d7e376c3d2927b041a082c18f82a9025e066476747c58f863b642408a21005e0fbc1fb83ff1da23b5427097251dbe1c0450747c389f622140fb85691da2116cc09803900523b5476e87c31d9608d43828d408f87028c1ec9322871342c406b831f008e027405183891d9a0f6c7848fe31dbe3b5c77c92e709c613842728ed91da63b5476d86670ad2604a1c4c3891d960dcc76b4389847e0abc4d790b1063e3b2c719809d01461f9c76783dd07121f143e1833b067a0cc475f8eef1bc2541a3e1cecb0fce1f0c76743899d9e3b2403b8ec12c420e244ac47e7a16238cc04e833506920d0476683df25ea244477747c5a1620c7c719809d070e0bd4a15884d10a24aa49468eef069a3afa3e1cecb1d9a0f7c11883a507d6291a1ecd5dd17523b1401b8ec31dae011c06680b521620dcc766822b00b64aa4105950d20f63b24780906b21550dce18f833b066a3afc5028ece84231f0c7658373046a3b3405a95011d8a1eb441687a51022084476787c51d7e0cec1ec47c58f4a20441088ecf016a540476287ad105a49ec05b8d3303320f6418f833d066204bc2a985591cb50f668d38ec9286e3b0a108c0b52a023b1406680a3066a08448d381b7208a3b221b9cecb046a1f0c3d588430b1e02d41ad820f063e0dcc1ec8ecf06921da23e1c0b50f82540476247c1806e3c8476147bda48a3b32359c21d1c664aa403045739d7e06646f84333827a04ec2b3857306650ebe9948dd684030274051813d0276154c2be831f1db61e1c983890325220e1c2d9820084070a7410482031da6082c1f8864b1dba3b5c51084e31e29080e14e82090682082c3ae8053013a34cc9fb8edd003a00c2100d2291d8107c605180532fba3b243d6882d0f4a21cc023801d01964c8c15582a91d963b7c7678e33046a1bfc276943d1cee0ebc5004149832253ea04ec1f11da638d476182031dbe499481f820102923afc04e80eb031a4a12101d03f040207c476981491d7e080c7658ed71d864d1c40a420383e2) (ReplayFast.packedGroup 6 0x532c3744151837a3b2403c8ed70ae60a8c7698055039207c47638289014a375c10e8e33008e028c1fb815110ce01cc76a84f52996032c76782a71dbe091432586e71c2211748f1424583e23b1c7b7893682a306f476480791dae0a8c76980550392028c3de815108aa532c06584531d9e0a9c37341518f7a4ab476b857305463b4c0e481f11d8e38cc27e84f51dbe3b54380807302a2115c3258e2882a302946eb8047039238cc2b981f11d8e0a241518ed309ea3b5403987bf0fc2087427d8edb29f6209476b84fd1dbe1c0416383d7019206f476480a30aa6091476783d328ae0c7c1c3839703fa3b0400a87e302a109160e481f11d8e0a2471980a51bae011c2b982a31da613d476a80730f8e230c27d8edb09fa3b7c3c385f6837b3b5c2b982a31da607240f88ec7051202946eb821d1c66011c0518071037a3924a8188670c96205c46092a90f2e3b441fb87bd2ad6115476f80c90e0248ec12286e507ae0ea49b98ece8f7b02946eb81c903e23b1c22e86b28f2f00e423b8e748ae73b5c98c8edb039207c476382891c6602946eb821d0f2e15cc76782a31da6015427384e11dbe3b5403d93be8f2f0a8c769809d014604f42be88f285473b5c0e481f11d8e0a240528dd7043a38cc23584e31d021e5a0f8c7bd05463b241558edf039238cc0528dd71dba08d437f81f128023b120f8c1c90f7a0aac76f8edd0dfe02946eb823505523b3c029809d037e07c4bb48ed1284e1eb44168e3a83e306fc0e480a51bae1ef415182ab050a032405d8053013a3b540f894271da200c41fe86bc8f7b3b5c02981c9055e028c76e801d019620540528dd71dba120c0e48705046a0abc3de8ed30cce111c3888ba28f7b192c26f80a51bae120c0e4886b1dbe13e476a930d252a222c72e41c99d96072476e46e99d9e0c9c82744ed807211dc6a043af85364b22161c29b2b1508ce2358e7483c3085c0dc80371cea07843fe87ac839302946eb81c90c9608cc27681c9003a028c32786511dbe3b4c14bc2a1268907260528dd70392014c7e18ec6840300dc85341c9803a02946eb809d014634cc0e48201044a08bc11b82331d8e3b147669323246606fc19e927509be0cc49948ef51da211f414b941f1da50a5e7688ecf1dbe13ec27a84471db613546a38cc28403072476f801d014a375c0518201052e3b1c33782c32656032c76483af053e01c49498ecf255a49b43d28061014a375c23e84851da23b644428fe3285a3b6a14bc20103923b7c00e80a326461ba476988131dae02946eb8471003a027469982971d8a48cc0df875d1dea3b44413803910da1ebc73a46e9813a113476b91e7040a389a100c0a51bae0804276cec7053a2ea476282971da61f1476b44a791f6082a14bc0a51bae471476b420183923b7c0528dd701460a5c161932b1d920ebc949926d0f4a129c76984f10401129e0528dd7220a02940308dd685870a5c0528dd709be40fc1008ed309f613d476b8edb1daa1bf42418e0d253a065c0ce81bd1d823b3c764839729d606e4762420188e21e5a0e4c01d014a375c05182a11dae032c510848309fa13e47698ed5261a21b43d78201046650e401b8ec5175207247634233814a375c112822f1d8e2ea47624201803a3b5c0528dd709f23b5427e8ed3261a21b43d784ff1db6120c51081c91d8e199402e80a51bae02746998005007200dc7688ec5246606fc77a831f068a4dc20e4c0a51272375a052d1d10392192c0528ed304023b7c76e801d009e027469980b501ce3b2c76b84e308d20b0c7638665094e08a41198ec51d9a274c0df833100624da477a83ef080a3b4421e8ed5252a3ad2253c1c904023b7c1618ec70cca197c76e80e71d963b5c38280a51da611a4271864b1d86028c69984a71d7e3974445888f252a20b422089a70aa642dc76744a785863b1c76e80e71d963b5c38280a51da611a427180cd0392192c0268ec3009e02740c68e5d1116223c4439295105a10f44138441134e004c1fa8ed11d9e231476a92592ed10b0e0528ed31dba3b5c0738ecb016e02d400e90d7077107260528ed31dba00740e48ec723a202d405b80e721ae3b2c1dc8ed68393080476f8ec30556600ca86950121623b2476291d100e20294769804d1dba03340738ecb1dae0a1c12b822909c65ac2052c2011dbe129c05284ed1d8a0b0c76381c92e490b0e76e82011dbe38dc76584a71dae1c142768ec504523b0c161888f105a269c767888b255a38cc14481b9058e42740fe44ed814a3b741008edf1c6e3b2c2538ed70e0a02d476195011d8e087c161888f105a13b2161c0a51dba080476f8e371d96129c76b87051c6613f41618fd308a9173e8198ebe814b3b741008edf1c6e3b2c76b87051c660074027809d0c96199c7638289043e0294414882f255a22440ff81b700620b0e1fb83ff1da23b5423a8dd8814b173c76482011dbe38dc7658edd0cce3b1c10f82890cc6192c2538ed70e0a38cc00e8ec3013a34cc4d382c70f7a0b0c76783df1d7e095481d8ecd0dd23b1442d80a51db11ba602781c125b600c418693f68b9f080476f8e371d963b743338ec7043e192c2538ed70e0a3b0c94992ad105213b64d38ecf1fae019a253c2011dbe38dc76584fd1dba0074761804f0146032c14282ab054e0ab47638ec91d9e087c0de84a70c9607fc9568829134e)))) (q (q (ReplayFast.packedGroup 6 0xcd405093031d9906f6008828b1d9e0a1c764828d1dbe0a2476380ab014e054406680b7015e02946eb809d1a66199c8d78341069259e42a98eef20821e92008c0a5002203a40a840118406004405480191d7e054406680b7016a02bc0528dd71fc63b5c76f84e5037a3b6c76390651d9a414c7678e4f2b61080e00880a900323afc0a880cd016e02d405780a51bae0c7c10182411d8d080e76b81bd9c6a3b4c0528dd709ca139c76d8edf0cce1f0a050c151016a06fc105875d016202bc0528dd7013a34cc19a83411d9a3bd41188ed104063b2a008c151016202bc0528dd7013a34cc00880a11d8e06f40fe833506820d24766823104563b2c76281bf04230d1c1018ed083fb02946eb9235259d07c6177831a837b006475f8f190022028476381bd00323afc0a880cd014a375c0239277000a00dc9408ec5063e07f20dec151013a028c038807300de3b2476a8ec1038e0e5ca7794a72452170c6c440a180323afc0a880cd01420f5c0de87ab0fee432476141bd8422054406680a51bae016c0f8800303790286108801100323afc0508f19037907c600c81f0837b06f4765821100323afc0a880cd016e02946eb8047118a219c93b8c850f4a4ab4003855300c207fc22e84370c96116476940a180323afc0a880cd014a375c038806f01423b247609055100d06f6108801100323afc0a880cd014a375c761818d20ca201c766831f07c606f4038806f1c8906f600c8ebf02a23b0c0c68ed7019a02dc0528dd7008e231493b87a5000a00e403081bd250a3b442358ed90aa64144769421182a202dc05a80af1c9d004600c8ebf02a203340528dd71d9e066400882111d8d004600c8ebf014a375c0088ecb1d8609149198ec524f20a8e0528dd724664b3a008c245014a375c0088227043a110c76281bf1d8d00460a880cd014a375c00c8ebf1d9e066400895b11d8d004612280a51bae004401b8ec503fb06fc0a880b50411004600c8ebf1d9e06640528dd7008e05440669277048a3b3c00c8ebf02a202d4038800300223b241518ec50382110c1c487a524da07f44e98ec683fb0c9c0fe444382a202d40528dd7043a0824763438982a20334052805b1bad0a8e12280191d7e3b3c0528dd7044e0a8c763832712a90a8e92882459d9e091476382a307123b4404e80711d92071c0398ed502a202c4bb443898546003c001831f00323afc0cc8151019a02946eb8ed708ee541c02e42a380323afc0cc8151019a02946eb8047118a1e9476b82a3071226ac765438980323afc0cc80a51bae0544066831f016202bc04e8d3305463b2c9478ecd06620cf41a38ec5006e089c0fb9308868f06fc77a42a3814a375c00c8ebf063e2812122c0191d7e3b3c0cc8151019a02946eb8211a69656c200cc01905463b1a00cc873048a0c7c108884b02a2006476180a51bae34cc1ec834706760d148588ecf1d9a0f6c1c48387076a0a6476f866726d23be476985670936573c5244389814a375c0a880191d8609141a38ecf07123b2419d8ecd07b60f64102977729d60b3c7628eff148d091600c887302a202946eb82a31d8e0f643ad8244854721cc1518ed30afa10fe2b88612854708444318ed710e6154c0528dd708d6138c7408440848b0844431815100323b5c4398553016a02946eb8d3307b248cc3258ec52aba4b0c2bc81b71da637fca6b421182a2006443980a51bae34cc1088ec707b21d6c1228ed90ace23ec96181511d86084476387f1019a0d1c19d90b123163b3a122c87302a202946eb801904223b1c1ec875b0f4a3b5c06680b1015e027469984810f825eec7628ed1246606fc1a28ef484231e940528dd72696054476b8873019a02946eb81bd1db215c4769846b00c106f62408060803321cc00c8ed30ae23b640528dd7164a02946eb8ecb04223b1c35987f510e60064769857d1db63b2c0a880cd1d86064448081b31d9a0f5c1ee8ecf066e5b8a00ccecb04223b1c14480a51bae08744398553048a1e94431926d037a3a040ff8019087d06f612287a51d960844763828910e6154c0528dd708de3b64740856d037a3b6a122c0a51bae3b2c1088ec7043a21cc2a98151019a091476d856d1db211bc0304245851202946eb821d09de38740a880cd0fb50846765887302a2033405780a51bae0274051813b0ebe0cec1a28ecd046208443d28eee8423091476980a51bae3b2c051809d02760cec7668231068e3b3c14588730aa60544066804710c63b7423882a304223b649718edb09de1f9cae342a38146027409d833b10e61d7c2a9864b037a1da49718eda848b02946eb80a3013a04ec1a288730ebe054405b8d330ae215e49fb8ed90f32115422e82111db906f6277886302a203340528dd7008e110c0098e1d1189054604e80a305463b4c0a881bd09f63b6c0cd8ebf027a05441518ed3037a13ec76d819b048a3afa0dec151037a07c678c8ebe837b06f443941c987ee114a0dec1bd1d9e05442b982a31da601540528dd7039207c4763821d0146091475f819303363b0476d8077277e1292122ced70ae60a8c76981f11d8e07240528dd70ae23b6424086b3111635da0dec15105463b4c0cc819d0b9d054676b857305463b4c02a81c903e23b1c14480a51bae0874719809d014606f476481511da200e423b879726121e94039801124da3b540fe84f5063e) (q (ReplayFast.packedGroup 6 0x34042ca96f89a032b3c2c98ad0998717942a449558a8a2552648c58901ee5bba647c20f05520e6a61ac25103a130ce2a291ff02412f4e173830897370d4c1aa82a9094d2e661bd961c96df16ac8e546498d821ccc28d851d237e192429f831a969313dc35a45838a2e518c2a4842d005a0ff41fb85830b12069c09d90d123712cbe1769758964b03949d94af58d821922510c4e30a09281601f84153046021246cc1dd119220cc46c86329403084433649e583e607bc36592e093a346149c8422d842e08bc8894215845a08524e1c36314f125762b6977489bb137439d873d0bf3178cbc944dd8bf20ab40d485e30306061c07c807709fe13741ea815d072a1824500875b227e274439a44dd8bf2270c0d485e3030613740c380f900ee13fc1de85c714021dfc3ae913f0e6a0d0419782ed2d660fb407397b90d82565c0f9895d140a08b44f24a05842a27965e489b98f122f2a4aec1f3137208544ae49b983e608b44aec78f0e131e2c5e645f98bc6060c26e818703520ab427f85f92b2e0f54a6e815d0c1117e602a80530bc606a415684ff22aa28042fc83ed0e1246543ad875d11e718240ae83d48bf3178c07c81a9055a13fc1ad89e52d9618240ae83d506ea253409044dd855a06a42f1818309fe26e41e882f502ba061c304875f09ba013c028805300aa17e41aa835b22aa23cc8ca96cb0e1225a44ae4a01a9124de226ec2ad0352178c0c183d1030e056426e937929121afc9fc873d024113764dc84ff03520ab42f1818307a20574304875f02b20bd403b84dd0ef244fc39a85e3055a06a40c183d102ba13fc30489d18ac618524e7cab910d71e4c56c44dd855a06a42f1818307a205744dc84ff0c12061c1cb815905ea188c37591b90d76273c26e9769040a074443589d093c7138c9a349e1831a06ba4e8c75f05ea0ab427f94bf2329273ebaf84b52f1a57c24e1d525277d1c26384877e935f1cc417c82f72a5256824d5c6190e9e1c7a4d3c2e7200125be33c959492db01549c5495982ca05ac0d185cc91cb3b94801485b90b623945d54955abe210ba49cca9306c62ae2488d3f708a52416015811e920306349d848fb805600bcb2f9459085d23ce1898121024a03e490648e59736216c2068b9e90e7045489f486b8626048242dcb991735214651c8af5021a2a1a427c10d2a75027e2cc88a3114e218c3fa843b0152027c0d7484b89de155421d98cd0b3120be1d383b3193120aec0e924926f5209614a82172515205e27594d4902b03f4af6480b8c02184a3d1d5910f465a02404c2ed2f1a5aaa403c0f902cd201684784bd1e1d200e1bb921e90034fdc22b42a383d21df4151947706351ff639e972d0e691fee3fd86770d022e7a116c9e1044608b23fdcba10d1a2eea3f3c67b0d122ef210ac9e1045a088410a8e568fc70574a7881828fc31b0ca7e44a583b61294185479f969213c43cf47db805607b23e2d6c30c651f0e2f296868f83588c11c47bd8d9246ca3d0c7a12246437c10b8ebc8f43270c737822f21511da685282251ca91d4e6198b6f17a6408461a46e98c8e527c1de80ff2a1a0d622afc6eb0abd1b9e36582d10e251ace37793b48bef525c40545cf8ea61a4c2c9895706ce1e822b9c2ed28ce04dc01844a59dc218d2221c331040a5ce477a4425889255f212bc2ed0c365d64b3041bd837a3cdc78f82571e590f6646f964487771cac399835287131ce4a424373818a082a19ac10d2b1214e2151c4230a8e5c7a147c25f26a20c0a122c4250aa109063e6811084634484193901684571b1412686ba84231cc439483508407039404b91bb012507f607c97ec83bf03741dd41c793a232441d683b3154d06f60de912904b642ea0dec25d04b242ba0a8c0df27c502c614e9233037e0b5cbfa81ea814b1be427c86ba8147035cbe140a18956027636194248033132404b4011813a0c7c0ef8ec700323afc0088151014248cc76292171bd9028604e831f03be3b1c05080a51bae0044765828d050e06f476f8ec91da63b748d38e7b0cca55dc76a409d83be3b1c05080191d7e02946eb801102a2033404e80a301623b2c143828b037a3b247678ed31dba071c238985d03ee4b143d240b183be3b1c00880191d7e054405880af014a375c04e8d3307b207f476782031d92485c1498ec51dbe48cc0df866506820842101c1fd1d9e077c76380a100323afc0528dd702a2033404e80a3038e07dc76092f7006e3b1493a82692fd107f60a88ed703be3b1c05080191d7e02946eb80110156029c066829926423b7c02d87a511ca56b20fbc39729de529c91485dd1b11077e0528dd71d860044053809d05120a541478ecb1d9e3b240ef8ec1072e53bca75816f27a23b120efc0191d7e077c76681511dae02840528dd7019a4e9c8f587ab03ee01820efc20300323afc0528dd702a203340fe8ec525e61e9c3fd803700220a5476782891d960f8c1478ec90142027405182d904aa077c180837d063e4bdc760839729de55c49144203814a375c0a880cd03fa3b1497987af1122004476b80ab0df64be476e41fd80220a5476782891d960f8c1478ec902a23b5c05080191d7e02946eb80cd016a028ca7583971d823b741e98483063e4bb403040a182a202dc05a80af278a00440528dd701423b3c1458ecb1dae0a8c1b98ef91d9902860528dd703fa) (ReplayFast.packedGroup 6 0x192c7fe84f1231e44c48b791a109c601c41ee8701263a0b1494a825504b2401400c8f5689e3037c0c68049108644b48b5919300e20f74273926321910f7e0c68349092212340df8fc923364634076855907be606c9198209225e450c14282ab00e2037494284f1233d0f7e22e848d231a12448cd855906923f24c3187dd10da5f6c8cb831f23f2474492a80b51ea65404a18875d2aee3bfa1a4c491091a3f7cc0c8349024e0f7c6e0919b231a156407c905f01fa0be40df91d124aa02d47a9950102e63504a5c8a33022a07ba6e0c3df01f203ac7ef8349031a606418f8491091a117409492870fea370482e8ddb24aa3d3a6e0c0eb031a0c7c09487dd10da037c07e80f905f234ec0df84e31b82192c220843d0ab2004c7ff9369234247e414691449b8354348258dc087bf60641ef91d0a00b1104888855923313ffe0c684e310864a0407a90609ffb40748a043df9a7606fc02780af016a40cc8024349b03234ec0df804f06920f7c03180f7069a02bc80243dfa3f23fca1a4d8191fbe123422e8d3b037e013c06e8ffd204a404c8068fff09c6013493a975706920d047fb864b07be40ec07c80fd1fb252e49b4806f03164bfc80d8255051a49fa81dc04d01ba5da477a901100ee01e48888fd91fde4a540c58ed6a04b34ec02790249ffb606469d804f1ffa409603180f7068a0d3405783469ffb60642468d3b037e013c8069025302e3ff48e89501067a0cc430d80af2e1e0d1a812d0131fbe606469d81bf009e01342719817204a40ce3ae9500a05b03dc960813ca04b0f740c783a501ba5e84b879005036601ac78b87f0a03b450c42191449fbf1234846909309c6124484b8d3b037e013c8fc981923a24954839831f015e02d40668f112a0201b43ae900501d60be407b80f901fa3f7c81693690ab2064c84c828d2549401677a9529062207ba801c48d0eba55927d3cfb71f9a3f247e28fa70516210a800c33b30313fee2eb94748a7f14fc8ec49abac0626aa7f4c4cf01293f6e11584f92899092e362862b04961ada7ead24f02553f3e7e78193031a06648124fcf9f9e062c0ca8fda9f9f3f547e74fe3a34e1ada7ebc24d262d37fe6ff86109fa7014c018820b0412149ca5c4fc389f25c94ab0852726d13ddec0d950d0eba55da084c5270211260603c89809ee701bc97d414989c2037c0a4926a9edf06841ca89828c6b18640ed86349edb1cec9b54ed19da247527b5c04900963fb27b2c3251ffd3d6e02798929e5b2d9c5bb8f2983b2076c5ec4c2f9862164c6174f198c5212cc35e4b59947604345444b5796b21e2c5ab4f15952e2a8c2c98a989e13139c8714effa25e3d4c12c91429df306941f3925c9ddf03bc0ba939a9dbf03b49bf92709db73b6c0bf4edda3da375a76dd57102d93b6639a831701fa3bd276bc071050e219a437c5e10e261364072886e8f8b0adc0ec87c49dab1cb4398866c90df1ffc26c4591821a143c2098f76890f1644901886f090d3b0e27c95608c6319ec30c86309cf3147408e46358cfa18d2423cec3108e39e2644c9ad19113b4e27c84b4943b1e343c88a1c9da35d54adb438b828e14441c54ecd9d9a1fd21c5d2130715356e02a849b2d692d0659386991681307605d97291ab52ce660e8b39021a3232767c0dd058261340d94ecda50e375a6adc75f24de356a541caf1021a2a0a764c4bb1d913b2e28b94929d9313843eb4ec795f228f40868a8a9d8b042489f492581ae2492761c3a707153b0639882f92cd53a8e7518ac29d7f0f747a194311ff53ad6c15854e85230a5414890e0865f0cbc1e64eafaa420c22751ca5306d22a120a1c10102853a564ac85d28e831d1c3a08c6e9bb7062c6ed47e78d021f9a374c2f90dd13a060c5979e8773087c1dc484381be210a73dc18d025d23fe06f88fe91db0dec476499388d2264a4b1c73b12c539e61b18f649cef01c4c3e4e7581b26172737c4e7266d396e35f94448f7306543dc4df1843a37c2712c4e91c49396625c91809b6b120c6da4d778e4635da72ac4e3254d393e13596529c9309bc98948e180f62382723c5e52d4d391636493f49c87033c66a4e3d85a2601a71dc0332f8118963ad86249c731554bf14e3782e25f6271ac6cb20ad38ce2ec94529c5f1b049e64e2b8d7e61ca0b6c19f02d938a601494e69c4f0bb4b384e21a3fe5c5a70ec04f2435384617c973e9c1b1afcb9a4b6786022d9a6ffc5d72c3d37c6157944a9bdb1cf4ba64d019a0240126f3c3612de50bde17b962e8d231a44afa4de387ee10042a7496592ca420a6f0d1e309b124c635a86bb09fa24c26edc0d1271d375e0c994029b830834105831f050a4a02101c273040536f61fc84c9085936d601b822f1ce936c61cb80b3016a5dbc79480f91b11361636386f1088e581a6bbc7290e6220025e9c2a9041d168630c86790b262f4a2c1c5a10b06488a6b7c7512b21351e1058ba90c42190a6a1c2d518f71b1c38949e58d960b444f2905698a71d54af0957d2b720aac4e94bd397a64802620c49d26ea126a456cbd31ac916de28888ad0b6e042cb484c21a3c64d2260cc6192d012f4ea8888988e971d2c2ae46578c3219ec32b436b8bc218521b2c6331dc22f4a1aec35d184231041b28c1886bb0d74629836b18f50d761ae8361197135063ad85889a670d5c09d42a78d761ad415386f89a03))) (q (ReplayFast.packedGroup 6 0x954421818d0fa63e947e48fbb1f6a3f047e58011051601b43cf48438092424c8408f0f212a41e4845907100da0a340cc879e8fa750c43e98f4307ba3cd2332c4930cc20d1c30486128a4f59bcbd44349869248a2278cd190f163452202c019037e013c084831705da082405d82ab10261114b9643db82de3d021ddc7890f1e33a21a3c7350663149c292803082fb00447da84bf1f65040e0819819068a40048e880b52a0202bc00c8d3b037e013c084831701ee40b4b4d8030820760648e880b52a021d7400c81bf02065a240844103a3a202d4a808019037e040c084c1ef0c366082081d1d1009e606405780b52a0205f41988103021206fc69d875d068e0e8e202978c868f00c408391888213040cc0c817d06ea0c4c198927523a202d4a8080b324aa47e400c834709aa1d7469d9421021225f41d18ae90f1e2baa1d1c7112c8213c2084cd3b0212538a1a6c445074600c2084d369020e50840b24103b03205f4189833123a202d4a8080af24aa47e400c8d3b037e013c1a69369020600c4b4d8525080a5ae426a834709e2292c7178ae50a521a3c3498ce6820700648e880b52a020d3433380af009e34ec8fc981902fa0cc418983bb24aa0dd4084952f2d7238bc97f8103262e0f6c7bb834715ca292c3498529a00e404c7758fd91ec24064951901089e327c438943db9c5e4bfc08193171eee0d1cafc434d809e474405780b52a0260640be833106260eec3ae80b3003206fc99d834c87771cbc762434d8926198422280310ffa04249138612869300b408387fc868f3b9447283491dcd05f61a39819003206fc0be873105da60820bed81923a202d4a80875d015e013c1a9817d0c3644fc07c834c82fb4744c0c80b52a021d7405980af003234ec0df804f30421cd418b810723523d6c40a811f0a4a05f46d892292d7237fa1a3d81923a202d4a80875d015e495400c8d3b037e013c1a3865f30420bb49b491a9062e5c3c906811e869312fc8074347b032474405a95010eba5594c0c91d1016a54043ae80af003234ec0df804f0cc21114c1097291eb60c5a081c6d12399006669d81bf009e006400e981923a202d4a80875d07b60d1c294981923a202d4a80875d0032007469d804f037e0f6c1a3930f0922040c1a6863d1fa654bc2214103803200748e880b52a02040cc0c875d1a76013c0df83db091a47e41a380b70166495424892750692210c278861307764e4c9b443bba3ee0eec33292fe89e3006400e91d1016a540408198190eba013c24691f924aa124427895770775210e0278491003200740df91a92b35200e093818d1fba066c8154665a67e09c48eb45298c465c3a221d6b90c250f6e17c82ed2a5207ba1ddc75d1a7606fc40991f70cd60d4c1a392ff03de1cbc189986f0a9609fc368933e869b06fc18b81ee86931d746a095b708860eea081d8190eba34ec0df804f20020d141a381032972487c0f742bb97922d9415d8b9485970c7c12a871123ee0b2c37f8f3928624052165c31f04aa06fc0f797f524aa487c40192751d7e0b1665996d11971006624681bf009e0d2400c82c520264004165905f00ee03fca9481ef243e0c5c10495cb0556204a165d09330ce45b40c7900122ba0f6c7e481bf059649547a942cb82e203bc068803b24964bc40d642c580320d2469d81bf009e47e44219725055619944e982cb25fe07bc12a82c504de0c0417691d100f2487c77a9369019a40040838f611fb23bac01d8eee8597210c15589d3037e5c9432f864b0cca47e4477845d091a0d2400c834d09c634ec027841d0c7e109c48380791d8254a4a978fd3059614a47b090111fe63f6488880e110ca1ecc4a88eeb04de5e924a8c03b02ea5362483cfd10c7e107442182ab13a606fcb92865f23f223bc22e848d069200641a68d3b009e3b04a948e072a521074b92865f0c960aac271804d08ba40447f98fef2a5e3f4c1658073222203841438fd9252a219c0c4987f09fe1822477c4f11087210cc0d95cb2f9a628497f4843837e400c1ef44f187f2013c0df976900f6123469d9725055619944e997291f86109cabb82c525fd0d3669d804f231a3f148069867200242348b5915701be063c1ed81b30fe61fe43fb87b311220d3407380b104e6095481b8f4e869b423406f84f1069a0d140c781bf30624504145812d23265c949b481032ed20d1c8c3806b120e138405644f1837e48cc10491410556464c096c4e726490066c0c8019212606fc09683dfb02e082a096c0190922117432583df09c604b43ee886d0882156484b412d863e00641a484911f06425c076855902590f7e00c848d21190b2e20e80772a52041c62a401986921244246845d031a0f7c00c831f05965434325900309e223bc3ee928710da1fd4421981d02de05dc7a7826f2565210e32586b1108513c67e68fc509c625442ac9300859747e4c0b950108ba123424883df0032400c3ae864b063e0d2469d81bf009e13c497f92d3084e0bb48e880af1dea03ac7e182cb24ea487a165c0df031a3e9c47791ed059513c622e848d09220f7c00c98172a02400c162863f09e24742165c843225a45ac8c384e10595210e271900489e3038c13f42c5aa021d7469d81bf009e07bc17691d124aa02bc13f930f26d21b448d484308033037c0c68049037e606c9198209246a572c05a82850556) (q (ReplayFast.packedGroup 6 0x532a4eec01f13b937fe00f93be9b83007c9044db1803e47726adc01f237d346600f91c08197007c0654031803e00c2688c01f2351334e00f91aa999b1cf43de4ccb8bc65222661c10d14f530362098acc978b5dd41a94b9f8da254525a5d1e30ce92d0e39e9488968351bcb6d4a1d8c465ec24f5c5e92901276635a872307c127363498679174127263438b9e938b26ec39a42fd85fa0bbc08e49bb803e46124dbc5db26a5267e20f8cc2927b0e5c0b445818b021d7422d4927803e5cca490c0f70279244e85a813c921f1194886467387e210521b4c1e90d9e5cda060c6cd0181086e36180c18bc2545205fc9210635015608d94510e6661d2029c2131a49013e3649514808b3c9c11b8dde803f56bc02a801e804316bc90e401f936e0da400f8021127a0d9c487402186b602fc487835b008a014c02780210436561410a40bfac761dc449387292b41007e3398369136e0d6c02280c1017e26ec4cf8913207247a4bb889c50d8e2dbc00f49c5808a0084ace81ec93770114acb893c915b104430c88ac84cf020413349b7ab5e595c02ac5af00a9266e1bd877691d719f447549978cfa567a4c2c7392441254e2eb94888bb31764a3649519e0e16ac395959a928327340bb89d8808b01141ad965700aa01141ad965712a216bc50e493581ea24d249dc4e3087524d62d9814c92431ccc2a749178d9e4fe21b4c93b0f16250202ac055009e126a191c6cf2e210c860c881ae80a3046cc3a8733062d01160228a1d12a10116a488044803f007cb88811e808b1ddc06080bf07a601540298051124201141b48321136e0c8c23891471ff10c8e0298051009e39841928e168643011402a805300a2013c4dd83230642384c2388fea86d3254406080bf07a62484022891700a6013c4cd895306d208544eb898503d25dea48bc9210ee21d543ab89350cf6265c4dd8916932f01544db916b086e265a4e0c6cb2a29168620985a093770e94029805131360c8c1908fec932b177c3064951932a25424dbc05300a2626c7b29108932b1e244e4495192a2030405f805500a601444e289eb2d6a26dc84d89bb16821d543ac83d31382265421b91471ff20c847f54b4192a21dc44e249eb938a1ddc4a8c951139126762c992009327089c734495186b62544b5a804f0b5e356a4a6c5df129925463c489c4920f506407f94af033e5512477c73507323d72472d1c30d6d21ee43d88e51a221a5466748e58d1219f4666487b974a2efc33d8bc490db21b475b90272319204e398872d0e6619c4b39881290f31b9c32f486daafe264c7564843884e63c2402c67d23491f4e39486448f73083431081bf0c851e7e8b0915709de1e7a051d1831d62465c8c39091014640423cfd15720ea45747fb80a31d1d1996332887a8e831de43854669a10e41640b88fbe8ccb21e40bb81711dd9197e32f96dd28e6332c34e8bbc8cbf197c66993ad1791197e34b94730d1e2e922e2c0810021135e249946327321df4adc842c892710bc21586cd2b711016717989e87bf617cbfa40198032019a009c9eb0026135a1a4c06d00e63bea0bfc5c509ee5d7a084c0b912e20f42081d0731e6e05cc8264019837e34ec00c81033032474405a950102120c448fc817f25fe02dc05792c124aa1d7402786231fae0d1c7ad97091c5105fe3609530820706fc08183de82fb1d7c2c495b70e66149a081c019037e042408197f53031040e20281bf003204248fc830d24ea34ec02781032c9a25f41ce981b06ee474492a80b329c61d7432f9369068e50848d64103b03210140df801902120ddc3328ac90eba10140df80190212124c69d830d0cd21cd402791d1015e0d1c05980b7069249541bb80cd063e199408192ff1c161e4c58e4131856e0af46064103880a49d408181271f9e06fc00c810923f204c4180864b08ba09540bf82cb2ebe05f2334c405037e0064084837723f2197ca714493891e124a26ac7450e8105fe368801923f2606492a827f0eba55dc26a417d8cd200440be817f1f423e8c01f808682ff01b41ee828b1efa3e0c4ce8f7e82fb05fc7bd8fb702fa3e7c3828b4a8cd305fc0938fcf0cd21e7c7bd8f451e5e3cfc38294f316951e7e024879f00e613843dc8f05210a3c423dcc3dd1e623bcc02081711dbd1e7e78683dd1e6519a6024803b2862021c3349076810f138425d8503258e021a334d06f211241fc145932686930d1c1a446658032199471792fe8ccb47e41658cba892710140df801902120c3469d804f09265e243348661088a111c30a877d0bc61784a98870b26ca4bfcc0a827f239a01e41a384b5284916e68d4854e826300648fc81310b72382c97f82cb8d961c4a098d1d1019a02bcc0c831f24aa47e420281bf0032042418692750c96040c22e8d3b009e154c22485270c36197c89f92ff108603ac0c681310fba21b41658fbb2b4a3f02165c25530320c7c92a91f9024e50c47a982cb1e6916e68e880cd016e02cc0578405037e0064084981906ee1d7492a91f9061a49d40818d3b009e199424797f50eba049c0248d3b037e50843cf865f26d20d1c8d695a71f9e1f4c8408f811e1e41e48459071205201040ba87b9051641b435885b9100a423c12a84e90fad1f4e3e98efd30511f4e7d28fc91f6a3dc400883dd02e62d045a1479f8eba0c7c024845d0cd647dc89f92ff01d6) (ReplayFast.packedGroup 6 0x391e7238eec86e344c48af83712241106e20d8fd31a2224b2858c5e3284203e40c141578166055a838c29f2ca1015608d805520e261d2857c15d291542ae2d496eaa15306a4a4e501f95420d9c52b42e184e60b82669c02f0802334a76ac2e520ed346e399872d2aba3b52409c7271025268e68d986d1346407a635c74318d5429e39882f105e640b670995a08d0f40b4343509d9ede0684a468316a133556c52150959df20f9c0d4858ca12300b429096eea11f3bb418a508b924e4226776831698af5d245cb836718ad42161b38aa494bf297c54a5081862a0c5c3ed811e9e670bc4799507facce334a83dc7190c6d41e63c8878918ad10963ad842498d71d143a38c6a9f4317ec7d05077821a548a839c0c9041141c60f38d109edb1b447b64f65ad72184263ec78918f93a6e0728f6688db11b474949fb8e763d9203fc07f268227ec74d506fae7a3a342389152a0db03e4a45506b8702567282ec2e51d5d3a562eb8e94a0af3c44336401f8bbe007a81fc7390c7a40fa210c42131e1082ea86820aa0ab5c3c08f408f811e1362825c61b2afa0fdcb1b50418ec633da5a2c3310b9919167098644885310a45a2869931b5409652d8fed8f16295a77dc5ed0ab9351e3c48a5a968b10a44dcc78f13711bce05982da8c431ca4398872f0e722e6c07b813d018a0694310420b84160a7413e442988521b9cbc346858ec65962214c4292f0d17fe3c89629168910a62ff8fed0d8e10a4385871325b200746a197f52fe60dd40f3904b01ee1a146a3834f078a3bea342d7f50d8e5fcc0f3904b01ee350c3ae8d850de60f1481245ffaf0e3fb436384290e16350c21386ed0d8e4b6400e80cb2b6a5cc491784b50a33175c2ff44299fda410421490390d8e00740f28d112f463b94a5c44299fda1b1c96c8713003a4104bd185df1dca10a481d851888533fb436392d90e26007482097a30bbe3b94214851985ae184430a859f2d7214643c494b90d0910a6363870b0bbe10a495886c70e260b5496c97a30bbe00740659731096a17fe2ff861088531b1c21493cca0833fb482a90391fda382c30d904107ee1bac8fb50558e721ef2829c7390c3a54ba827d50d2e4a1ada826c0b71881412e00e8e131e0a1902822c6ed2ac11886310820b0421109e2138e2ea0871d7cbd750418856568281fc53b0e6940eebf997f50232356a768c61f1da140e63c486858d0a5c9a816c679205932d63c88cb4a06728dc572808114d540b63c48cb69a27175c3bf468799621a1c5c749c99392344a7f6cfed139940ae3768dc0939b27343c48d1299a31e246684d1397821a1c68949cd8f12272633c8693178d055e2ee81572a651a4634889cd0d222722814c2ed06ea5fcc97f8350a04f07b4bf9502585da0dd41a94337866e0d52379c01d1b821bcc0654fed9a7a3fb2670cb55181202046704d3d8d7e34f2099c75d06a20d4c10381332a7d4076c6e8a84a0371cec28c8734a0331cec6888c5487930f1c1e480caa02b0d441aa83c727bd40463bc8712a01f0c5c7dd8d0ea00b1e243c88b96866f0bb419b813d01ee0c5a437c6c910dd400e1fb9634978b0bd45e2839ca00361e43084fff8cde19b427d97b49ffb07bc13e4ff9803649727fbc72f0cc216327f9c77d0e193b2e2168eca9fdf2c1c2c98afa9fdb3f2c7f5c6930d1626e27efcfcb0d161e441624fdd81f205aa7ecc2f5077a57943234fd7826e05f27e9c11900613f461de83e69f9f175c30a4a018eba0a7c1508a0099671e3c3c88cb29f971e3c96a4fc58bfa12c42e64fc3aeea0d627e0c2052f293eee07b83549c233844bad4fb7878a032a757c50f021a3abc2994fb58a423c3a7d9c0f9023d3e9e2eb8b429f4b1444b4a92ba992f611464b4fa18bbe3e827d1c59f1d953e862cf860e9eff177c7bf4f9f87da0f9c7c1d49d1f0306a4a9a4f7f8e7652227bec5e31685335e25986b4991302442f4818299031b24ad94c5db0365bda626c5e1173d20bea708cd68def1bd437b80ca874f0e9c4178c4c920300dc480482f874e20bc6404c5b8dea559c27a9424935b31743c48c5a874f32241d389ad18b92d2e5a594249ef70b543874eb5a35a059c4038eb49eef1b2cbe34cc985ca25ba4e4c9c919913dc6549836714913d9628b8f0e9ec30c3477a451d8a9e02fc28e851b03c600c2742ce8507ba39027aed82b1de93d6eb9592529e87039416f4f3f861a501a79cd8f312213cde0d081809e6b07e47ce4cc3998628b2799c90506353cc60b388070fb607c2402c5b11ba116e60728098856f076481082b711a2203c402401f803e16e24c0c01f130105f600f817c868f007c1a3434d803e0d32198c01f0661149e00f85269e5f007c90d4ed9803e3b6260ec01f183924c600f89308c93007c32449d1803e2742151c01f054526be00f89ae84af007c12b48fb803e23ea2b9c01f0ae5205600f88149e23007c89f4f0f803e5ab2439c01f10e51ff600f87fc9013007c4044f0d803e482a359c01f0d653bd600f8ef48953007c2544c55803e3152782c01f28a93bfe00f98389dfb007cbdc4efb803e4cc2779c01f2ed1389e00f8e269ddf007cba24b2f803e2cba1dfc01f077d3bb600f972c9dcf007cb8f4ee5803e5ca276fc01f2e113b1600f96b29d83007cb254ebf803e593a714c01f28b1385e00f91729c27007ca944e07803e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c19b8e651c3e63bc211903a9c3f086cb52433780b6387c7178e652d464bfc19b845720fd399602d8e638e7a392636294949c3f0bb4bfa873d243a1d642a1853d0e6a4794a41861d204d386e8f486f29c33392472f4d739ee22b6a4afce191ea6257a5d0d23117520f925cec29f05b52c165828b0d0bda2c824afce1f1c3520960f384230c9d19463c7901e8c9f3bb48d4464d9cca11847314439a3c658d435e43d987b2193c328915887b343d43269100863b45748a884bf1e79027604e8e6708f6443204ec48108e6398a02dc06707ae1cf404e86fb29120f64bf98b992b6a16c4680831d1fe61bacc0186911d7243748909145006e0a2402d431d813a0f6418e8919173234042d88f332b6a5fcc35f82d525860f8c3858d3d29da1acc34888df03123ae48e290dd231e466c890916f173a257c5d0843910490f6604e86bf0e261cf404e8d7306f60c342d88ed911ca0f626b9c09d059a0b4435f8f570dd653b46b985b107b135ce6b9877129d2086c39687290d7651ec8404f57813a3b6635f870a97934c4c85c409d979216c404e8d012b6a197c79997f3238a0dc25e4c09d17311c263848bc89c9343d40d6c46b21f102760d682ef0e7a35cc04e8313105e3b648f18e491c5e400c4bd4e499a0216c432f9829212e3f340bb8f571c92405c9e9822b01353b660d68d73098f16c446f409d835a35cc2d891bf05de25c439e9771120a047c07c83a131d6101430e86c11db25edc3bf8761098e027447288df2ba535ce177837b2ee2047c10d80f92f6e10141d048e5a3ae53b2052c0a50d6d0dc64dc8a58835b239439e81ad06260c346b981e703d20dc4bbb920507d10dc671786c10c3a1cf41b84d739a0216c432f9645212e3f34c1481771eae39246b990170d764f4c362809aa02f1ca49d591ae9ae7478c6de9118835b06b41f68e2f0d82187439e94eb06e34e746b98986835b43b487188e51a02197c75c909707da405c0c6915f07ae0c0404994eb1eae00cc0d687db1a1e48cc1b88221224106b612a81ad02e605dc8308fb31f9945ee85c91c3014a18a48f350ed91ca16c285cc6b70d7201ec4dd50a380fe5912472c37b0ee2499cacb872906f65afc85186f3233253ac36288e4a1470dec1f64e83a2fe45ec2418ea09ca74b0cc3283e89327264c7418e53043a42e24c9d0ed1326428a8eecd4714b10f3e46f83cf08a547663969080a0b3421c82c8f4b252e3a928ebd6350cc64fda88ec225046e43d48338fe721fa43e42ad893c9cd3447473451d5a3ca1cd4797861f03d92e9e5d387891749447688784772239445e068926084b7427c791825b21c132fe0fc8cbe858f445c734405b81b2087416392ef00b5243e48795bea38b3ae486e9791044e4b0c8a251c1a46648d41f251afa2fe46bc75c51bfafea3ecc32351bb805a047a8d7c4772335447e3c798da981f1e3c3c48c0ea22f443c232911686e3457c80b9121064a0dc2871d0e305da465a88ad0090ce141fe03f882e866f0bb43ae8351078a0bb43ae8336a0134fdc8f389109bdf5c3c6874deb8442243e487847708d6442a487c90f222937a66f48def08be37aa436c0d7036501fe03f886c9ea711dc23290089e8f3d1c23b84831e953d1e7a9847d1e8d183630688df09f6072248cc37512e2246282fc72f0e5641fa6f1c4772b1a3d4c86d911f20be05cc9e8499586ea52ac6bb89950ec25efa2a7c3130a9e378c395872f08ae114cb1b80c913a546ae27d8610a33f11ac8cf41139c82044c6f94ceb8f1633aa8c3d1872356120c23a8e88a3573a3c23b9150a113151420f90889dcf0dd477381f1123141be8378e8f22ba11ac8ab51a99fa60c5a63fc78b18fd46963c58b14a3431e2c57d519981924a828cbd1cf062d46563308354a31b1044b3b8d64a3175d5c1aa50e5a0de43928c3d15d1d1a11f48a7518583d20c769de831c8de70fb41f3949d053e1bca8bbc501081a121a8b9c37b24cd4586a5d8f1118a9455638c8536850301e403a82808b272ff42c98bfea28f57bc773514383d2545cac08315083a3bb2151c2a32a2e51acaf78eeca27f0e844ed8806830b0d246ad8184a26b076cb07513186061c5c3b5512f949a2d04525512d88463bb2894d57915792f462eb89c096bb2d744c881d917a1448e3c78c7296b32d6457b51118f123272882c0df2c7d3fde39e83e09da3186c7684f7b8d923dea500c29d140121ee3948ff68d231a4443d412d81c204b247dc02711f534fe0df8d3ea20711748884e2981be44124f1c0df220524f606b89e2830b0d247144055830a015229fc1a1127910861fd853e8693187c210419580de0d220a1c3430285052e0ca814a9dff0efc77f4fe1872e5902412c03710491e8e3a887a2941f138450745838eae160a3f1c5dd0fc5202639e880883ef06840fb4f0989fe3f8245cc28d1e11065e0cb88b89c4f1cbc7134f1781ba3c5a0a8c19102a1444624198d8a1831b14860510781b2613a882c4e33011440e0c881b0a1df1b04b984649b1de1922151d51705453bbe777908e8bff1e242ff50e784e21dfa872d15122ae117c8ae50e3b00a04fc1798316881310243958670a1af45ac74c846522cd391e399830f1c8d43469878430a19310442078ade9e0717945cf441b88363c0a85ec59715f542de3c48feea16b1cf428b896702323c3a084c0bb0211) (q (ReplayFast.packedGroup 6 0x79c31f863d0b2e1dfc36d82a312ce261c9ce42a3a9d60ebcad380b70546170c15346db80aa246400f86a585aa184c3018db08a7b11e41ba801f1f2e190cadc853c8c1b38bc23cc37b003e183423c89670865183648c837b0e7a183421993850a8e3f4c1fb88df291220ba306c37b08f30cdcb224267974e4b7413396d915b5099e47a88f91036203411c847904ce183223ccbed03f22f6a081c6030c02370202ac10301820152226d09308d64232193ce991c46383c6f98e41064e50c202ac10300aa0c3448c837b003e1cf42f08c4d2c8a1f6c1b586110ad215acb9d8ef500fd0cde19b844d090a11e423f8e9e8a531874360893082070154189837b06ea0fa491a810303d214a2334ce6d1c4514a604d934f0a51183665f8c588a5360a4334837082070154189801f12ce10cc1ba83e9061a24641bd873d0206078c362934f0cbe20bc0ca833700fe361ca4384032ad6115435c84052331065631183ce82070154189801f12ce10cc1ba83e9246a0c3448c837b0aa61cf43ed96a3013649149a7865f0c1a1884417807f0ad2521c22a9409018e137c0b381950a52200cc1489a3020632146ee4669928223c2310c75b0c46361c338460d9016185430980e90efa175c30197f91bfe381c35c45d983ce165e30d83cfa24a3ed40184329a90e55ac4bd42a3aac20a9a0d0c62312c50156ada821b06f64d3c32f8375003e01542cf8f3303420c6c179843307d2394c9228f6f12d2216c75290cf200e421c33489008343007c02a859f1e66163c1bd934f0cbe0dd4219835b07d2394c96f896910b63a9489e90072226421c4738a5314b20ca4897405586f64d3c32f801f0e7a015418d964512ce10cc1f481a1079d01561bd934f06ea0a8c7998054866f11340d0c1a108f611cc75b41a19d4a12048be405588660f5c729896910b601540d08a590b2e2932151c30f06f64d3c48c8375003e54ac7d189fb066d068615181a104aa026a29ec72f0e621ca430f8ed106363d6c648451d805a10ba1e7c4330e5a1ccc1eb8f6f311e3ef44c9885a866f4e14216820d07ee25a446f805483433a8488781a122750a8e750910f22763d240d0d0cd0512441a02ad4e117490146bf991e907a9007e00f805113d60144acb801f00a20dec1f383ed053e178c1e7873d00aa0b840c181a10efe09d41ea815d1cc501561bd83e707da47a4b8894a125ca40ba028c53d003e1cf402a95250bc60fb42d8811b00a2061c1f090892941015610d801f0a7a16c408d94210bce246419b80550546451c04b863f0c2202cc05b987b0c110cde00f853d0b62046c2f38181284224641ba83cf0e7a0f8428e8dbd31024e14a5083e91e6e0cdc98296a4866f16c408d945103e20cdca608e3326f24ad478c451d8236179c2ec851d1eca025a2a7c4390866609c9c2811b1a22152a2a6c61b0c4114f6b75801e889b3a0c226847508ee3ae2226ceb308fa466a21cc5e70bd210ca204d4ab2a690f3e5a185e3003f019c00f429b8e7a0a6a19bc81307ee113214dc5df2911007e21c801e84db182430842318dd638ac62e9022827f58ac21640bf8dd6287200fc01f066e0dec417405ba2de08c4ba9401f803e02fc0f3805b04364e1202dc05b066e02fc1ba85df0a9e01fa05fc01f017e016c19b802f1dce15142a3860c817f007c017805b017e177c1e740bf817e0cdc00f805b005e3b9c29e82f10e7a04fc3cc807e83a306f4520413f80b6007c17883370c4e00bc7738f5703a204fc4b4826d05360b6c05b845300fd04fe19b837b06e1007e00f833702270decb22401f80b60cdc48c811306263444acd8113003e102409f86c503d9044e089805b066e2464a95801f00620fdc46f411380b60cdc00f837b0812197c2c785450a82044c09f444d8e621cb4409963720e64142089c9190636391c0f883752a561134205837b06b63bcc4b68959102608340898a590a9a31ac3b5411392d2528408998290ccb199410b89a28a9b23e443888f511921534acf878f178515365dd8bbd1756468c5da4409803e016c19b842312323f4c773863f1a22566c09fc05b0a82545200fc33706f65914732801f017f0cdc02d85df017e0c3c1bd899500fd007e19b837b2c8a086c19b837b1cca016c48c844d06ea54ac09f835b07ae1cf42a6858f003e177c96183e30efe02fc1878fd31e22528488a873f0d8a1022116cde3045a433a204d6630cbe3dac20488e50d4a2c7463f89bf14b21e846708299064e063c7a38b2100da1b6c88b46a58ed623d43528cef1a8e33841938f531e8d39b68098477200d33be46489b90f122f846778c6299c3431c88482171d311a963529123064e40cc7a343279c460c9c73646a59e8a1e24670454d80b615342a4877d1ee1007e19b8e6500b6246422685df2a2a1b1400f444d8e66146c7e9831a803f0cdc732805b2a56246439e801f0062026c788830f1ee21df422683e888131024352866e889b01fc30880e923c611349fe81a91c0e1af27b8c05b29263d5e02d85432a293d4ec1487893059399e3c48a729ccb0cdc1bd805b06ea177c2a7907e9cc73d9416d433780ce0cda70fc647077a2096bba834e866f016c7bf83372fe6399470d4337866e10e67bf805a866f016c19b84391cca24ac4128e1e8873016c19b8e2f1cce398c49587db2d464c4c4dd843920fd399e5b7805a866f) (ReplayFast.packedGroup 6 0xe8ca0b42bb94a60dbc561413182620aea198c33110112fa603c8be897db2e1c3c98ba28c1b1b143064be9803a01d40de89692fd52f6e39e938284ff49548fc827e9793320cbc74b4b8166264a57ac623169504c60988cb902622bd25dec4ab01952eeec09924d0d712ed617783a113b63cc25d5d6a308612e9e855801e932f1d440fc867d2932408246ac2eb11a920fe41f88c9132d2bd615c8be894bf094ca748f32943b0834ae5988c93f3257c4ef49ed862a078c32749ebb1de44b457a49bf83ce268a3dcc6c10f7126b6b238f629353448486e9791042647e48a249a39e0a40b24cac7db1791264e16d83e892db3c44bdf495fadfa31024acc5d31639252639e844a846700dc1194941a61e3fd2412c8250739249635986b6923342e403c89bb19ae00c2487d79728cd24062bb860e91e313fc15348e78dd6188c7ac48e58736276c1e9480b8a8a202a43dd48726ce1ad243cce9922ce11dc8b6485ba9da1c2a417d0d7105e3a442389162905f11f42318e9290272b3c6068ad4901746ec21742cd8c5626ec16680792171200e23e848322c91776346867b162d174e58c86d5164114960ae85dd0a4a12cc2e946db819233ea351c0b5016e1be2166c9bb0d5e1a8c05d82cc8187030c2418ebb1d5519a674c916d08d645aa332d5fb0f1a2fa40408c9a8c0b26a462783a9075a31222ecc6c32399165e33b8b1c8ac7344420d44798bbe1842226c7bd2881112ea449440879f639456443afa9d645ea1c5c4fd09ea1af21b8c78b15d10ca651e8b05161a2a8c57c838b15690b3631490b923ce1be2151c4ad27a5099e6889054818312c4302405990f60f3a028c3c12b4d007e033801e80871b14141401f8182007c4f6804307ce0fb484d85e32a4a3e040288c4d032a0e2477e844b08f1014639e952507da01641f3829f2dd60b6c0729535284242c42b1856b00a20c448ea4195a11e078c84540c1808603041f6413b8b3e3e8c9878eca81830304021801f07ce0f14310875f05da5fd4bf9873d1a1e41548cb802506aa2ea430d887b0bb2180477e40c180860fb406082a304ce48cc00f804305a224ac310873d0f7a16e484d85530276065418b8597023e5edc0168329059a35cc5d389ad06e243d487c8fe71cbe24f4833437183f2334466742cd921e43944af832514be29146f58de8832b010c168801f125634641f3873d0e5a1cc41779851293a46640ca90948277465c77c82f302750a8e06082d10e7a099cb51801f008624ac31083e721021ccc39682ef30a2466481182a284cf007c02180c105a20f9c39e87bd059a47a418a805123321ccc3968731212a61440cac2672721030602183ed0086007c84d83af018207a48e081e3189a1cf4134809304ea52541f381952ee242741b841958622549c02183e7003e426c39e811f005a03e41d084792332065422a40c180860fb40608043062e0ebc00f80932466426c3328f6f06e30dc4226982881830ebc021801f0622188484080c12f6e38ba1d7c04307da19a4626804323d2007c84d82cf012a199484e8621230a010c1eb865f08660ebc42d90588cd3010c70d466580860f9a310c59f2b8118369dc81948bb30bb484045978e7a17622b7d193233e3af2226c44d1291153e0d483d48a7b0bb439e9055232e465223cc433214511366ee822113450ebe18a821505e24b0a151c2d11b82115484a4267b10a0ffc13391ef30a1099e8119486813b027473440438436010a02cc1032a69010e02c8043045b1cf4089c6c107c1028e607922c80b3010c00f80590226153a02cc04306f6007c02c85e30c2215a483f8f7d00850166b75804280ab2c442088af68087010c02a86c32a2901562f080438546010c116832700aa51ac0f4873131110156151822d064e010c2c7805507c60abc48c837b06ea0d6c00f85530e7a026c1d781d3061a48cc0f3863f0c7a165c3bf8d872e3a1504a3d860b00b2028c81c8ada814740e452c86891631016613391912306028c03991dd30a611e4c2c844d00b205dc7a28f2725123baa23cce0f1c8205dc6f943afab6a010a193c5452f6d08b67178043803e0a8c02181138b3e10ca021c2a300aa0dec1ba801f0e7a010c1869233022609d4134964500fe15bc9fb86210357521cab586b8822701541ba804324660c3400f82a30e7a5a8c089807f0ade06acb23862108a906ae4fc956b1db1010e02a98ed06ea0dec02a83e3075e0b4443c964500fe06aca4382a3003e15c4164873d0aca15bcaae82551232010c18d81f1064e1cc41798eed23ba60a42258665238625643be86b4808701fca4385711ed619a42b4856f04aa1cf418793f708aa55ac063859f08f218442eb8ce10f42201c0cc8299045a395c7208eb71be63a94758804301be3b220d5c055075e0a8c1bd9645003e01fc2b8856907c624642288efd0356113c2b2853d0e7a0c3c07c8f0e88f3216c7529167210e249488943af803e0154151837b075e20bc03f856908f2521c308877d2c8e115420182a688f30dec00f83af105e01fc48c844f08f214f6776831a88f30dd41bd8055003e0a8c1d7882f00fe1cf42b7856508f20c3c3104479853a55721d7c01f00aa0a8c1ba873d059a044c03f856f0aca15a4aae89f9290e167c3088f332c6655ac31493f705de3832151c05507c6246400f873d08f2183429e830d0626))) (q (ReplayFast.packedGroup 6 0x271c18548fd9dd2104c6278d3d20810c765fe8b3308260434aea415782ae0c7469e8feb02ae0c74ada8d3d0f121a6668b8699178122be11f96a10e192026404868b2df520265b08699180917fe0ed8bd4863b0c746a345a19dc256aa18ed5b50ec60c742ff85a08fc71e24ada8b14863b1e2418e87e31efa54123f1c31d2b6a1e243b187e31e5230323f1cc3d18ea302447e86a58b1e5baa18ed5b50f120c7449586a501362c5453981d915da433c2098b4d0ea7020478f431d8f1256d43b18381024a2c54794831c8de7104c2078cc48bff007c5d3892b0b5202fc2b182511f9e2ed22e7c4490b46350226ac4130c71055eada89cd02ae56d43c484d517822f1c5c085b717762dda2dbcb67199113560ab876309aa1686ada87890ec60e0458a8f29217d135600f8ba7125654ac2b180bf05e226ec1288c3517a625f20abd5b5139a351c0ab801f0f1213547f796cd0f12055c79995b5162a2a942ff8aec89ab56d43c48c790b4213543c78d1689ab1dac47a88c909aa202467245a182ae007c49587891efa56d463c876b11ea232462788950ec602fc79981f1041a042c4ab85a10b4626a22d0cbf71a050ff614696e482af31e4ada876302ae0e041fe85e307ce168461d927318351686b75858f0bc656d43b588f52dae164e457889511921e2462785b70ea6342446c8c0287fb1d8c1c095b50f122c547968125063b271c7c441b59b22366c10b8d3082af1d8c1c081b52a4a055c1f383ed053e52743f1958f02ba57c47608b30836b1d8c1c095b5024a06d461d8c7c836b1d8c1fe83810a32306c09283d70a4a41d47d8831d036a3cf2292c5b9269d0ff6ada87630b9e1d842c9892b0d4a1cf499f95350a4a5ae42188c7707fa068c91482ef1281149639e81571efa14943798c1528420c3c86845938b9e56d499f840b166e04842c9953528425ae404b4593939a2d545a587890b42164c6178ee9119e234444d883b2c36319c4ce8c6e96ab31e43b588f516aa2d2a59bc7632b6a4cfc1c08121166e333cac786f2999f56d499f81210ec630ec1c08c7d9f621e3c5ac4b37ab6a4cfc3b185cf02420e0463c851918362cdcac78f9e9837007435f934f20561c2a59bd0b719a1173eada8433166e173a292c5250861173eada85cf0866102c2d18ffb2dd61d8c61d8b4b29ca1d8cacf88d10f1e303cab489b91076586c63e45cfab6a10cc2e78b3792565b34352d5b50ec602fc0f891bb0861173e35f95b5199e335c21985a32dd6173c00e86a50e25173e20595b516961e242058b1b2b3e234441d85cf16ce583c55245cf98362cdc5bb85cf1855335e69f820c96ab2324acf86390f122d9c61f4b4b8f1231d46848b5519e62d2c61e4cd1ab6a4cfc090840b0ed623d44648fb12a86567c4284ccfab6a10cc65fc5d731c52d167798b4482271ce40894cb9826e2e6a65ac2f51f860e72043c0d5010d1656583859515b9328e30e86c10d764114be64c9d8f124aba541c5391fe22a0c51a4c9b81924892641c0cb2a6a17f46414c6da93e191ca868c6c99231d7c4124c83812e517263bc5e32a6531b6af1834e98cb177c30886150b3e5ae262ec51718ba518a630c9670a2e167c62ed6312086047262cc3bd07d1312e52d8a8d2e822ada60ac097016a3a6a606c381217d2d2e2888b4a975f1b3cadc4b4b821a5a54c0048fd8e8e23f4b0d436786ce30524f5d09906ce0db453a48e78ec644da3cdc28b07ba3b3a3c2c01f28811ae60628b4a8d3b5434b344665ac321c3a20dd0bd15b90ca6ba58aca817f02fcada878908362bb41948d472f0a007c3c48aa50b463ccc3c485ff0eb61124b699091086117fe1068b1b147e173e53981f903b2020404d8f1289ab2d043b591b7189d106e05f95b517760ca63c88789196a4014afd90790bfe510464e8beb06521afc0ec86211946104c77488c7119e2344469888310465814132849f047e1ae471586d3183232da194c9c90d3a1a4c34c984511ce345a05fc5cf05c61cb426a8baf0cca106c55a80bf0f161cf41948953163902fe3c596c10f0a0ecc5898b1d18da31846328f150a1e104c3cd855d0c3210d463b86bf017d199626a89eb0b9e0bcc17887310cca0f341c1971518b2312c85385b11a0245225d7c4d5164127ae4f585ce8b432f1c5d98baf0b422eda26ad5b50836303463f8789190613547f78c5d0d262fdc57d4c858f1e33e45a083ba98bb31744dc4c838f1e34f496a4c0d981a31fe3c48c6ba10a296a606c4d52f0a1e244e48fef0ed623d44648c4f17ef2d045764809a0422fda20dc5cf1012007c39982f1083520262e782f31012047cb9148099efe5102332c645003d173e6068c6b0b9e00b4015831b0cca007cada933f1642610463f8c5d1642610439e876120aa1afc40447698ed208bc10c8e6a8ccb5c541c183cd18962c8404d86651e7525960cd89648b9f31ac18d810b062a0d6cada85ce98ff4b048e891f9016a3d9a627ccf519e6313c5d94c6baa5630322e7c7890b9d3176311902312f2297a2e7c4d51fde296c57d85cf18c6317463a45cf962a1a4c2e78b4119b531763498b4098b30f341c182d90262312cb8a913298931a4c3458bca979b1e345e64c0d8636303408f480998922022627d02117f9312635f86af2eee1c3a606d72f1777253400f48099776125a1b7c11505da1cf40f189271dea) (q (ReplayFast.packedGroup 6 0x7b40e292ff2d460d6cc73801f05da1cf42eb95391c221cac3ae8fcf0b523f1422d8497043610c2487c1dd2d0523c6b0680f72eb5158e3168b5c893312641ad83292b3a258224cc8f1189a158c478835b05da1cf43168329003e639c487875f0b464344b7584990ae5243e9f498e7003e487c176873d0c5a193c3ae84db21a20a9429e84968c9f4fa45d0959d243e0bb439e86c52e0e465cbe2834f07860294134985e8ac723c41ad93e903c6158c00f83288547078c151864e91fb271c3c58b5891e30d6c342959d15e50a962f183ed07ce0a944d4951491cf1b141d194248ae71d7c176831503c6487c8dd91970ae648c41aa44db877a2f12256d8a10d761bd4baf441f826e243cac142a38bca0a8c20f84ad04de136a420c3bd2bbd09164208e7904891f062af87c10d2640123e0c55f0d86023c50883e087a70f4cbc095348ecf188c11847478d661c2a2f4c8f10d69157e048808f1efa447a152c5e30e7a344c982827530be55c2048c0910ece024431682a50abe055a152c08f0ec617a415288e68bd33fac048c9eb012116de92f83e68b27114c254c4fb2a690246048808f0e765fbc3e043d583de3cba152c6c3240e256c15283c107aa02dc4d343d58782256c36183bf0d66637a152c5e929121c9cb57839d05aa0554361920712b61accc6f8f0c8123023c3e0876307aa17a404886d1240e060c85891bd2a4a17dc2c981a3054a48a425483e88b27516cbb792be87ab023c352859307aa164c62143d58b6e23d446c8c0e854b06a41ea82a5055a531a2c9c08f0f8218b41b596150b1e24ac47e85b70b2623d22dbc7890ed61d1c2db8be092570244a2784dd288d23f604787c106d6163ca7b876b11ea18b42c9c36b0b1e1b2490396150bd21d8c9a989790e4e239cbc085eb2a4a1d8c1c088fd07ce3b1416a892b310e164a473c3811f3d1f063e0858f2dd6023a0f7c02f03dd1f8eb8283be8f8318b420d87c10f121e3cb76831d19091f8639792cc8f831d8c835862d083707cc0ab408f8f1231ac3b1841b2882023c39e87bd05890db665b8b9720422faa047c08f083632ea047c36d058a3db4162836d0f82023c20d8763195e328461187890f2241e42888b9711d632da3e0c6c30dd61c3c00d87bc811f40d4047441b8836086c162454f8b620daa20dc54f083517de36885e114061dfc393872305cd153e2a7911e811f1b442ed84af136e1c9439185cd28761f840d1808f0d65153e1628e710bc25224a2387270e461bbc173944f0a9e58522dbc1dd28f1106e88f836d8f122a3469e8b1b0b6e2a921b3c85724d50b9e12694491fb652dc1df42c58c5a0b143c48aec858b0b14173868b06d90b9e162876328820b143b180bf03a61afcbe387910f12401483c8ca118ae104c31c88c711a234f4469880f0f8232da162c2c50d2626e43c48366858b1e2463582e717760b12173c41b223e02fcb5184310f120b9c0e986bf1a7a2c6c30c949b0bee231c46987e317661f060fc87c1141d1f8e20980bf2b96026c5398a5b163628fc04081f91e491a66177824d28be1f8c4ed802d02cd0d86bb898eb05de44fa173c78915490b1616289c905ce0b141dd42e7817e0b9c375944703e50b9e162836105ce0b1405f81d30d320b944b7878919c91a663c48c6285cf0b143c48c2a858b1e44173868b058a0b9c05f855f8d3207ca173c8e71826239c3c480bf03a625040f9876320f2510417382e50abe25bc65b4941a9a6239e3c488e70f122cdc05f8941063a07ca4a0c0bf03a61d8c0f9899d1282319c172896f19ea157c4ab4b37817e07cc3b186e72ad104ee176875f0e7a253409d43298f120ca229bc4130a6d27263c89110817f02fcbc346878c463152173c7890ec6321ca2082e712de34f465b436d8f220b121b3cd3d13910b163b186871a7a0b121b0c36706da0d845be4b338d7e03141528924966307740408f1a95e7310c1b689b8817f02fc0ab97f32ec5204e5728af3081a2b52328d0c910250d9e1b38b6c817f055c05f865093bb07743a9492b8bae344c28c86110e4e0f542fe89dc817f02fc0ab835b2b3902fe0ab835b13d61d8c49591e9017d152e2a598490a910c4618881f2932f18644cb4a0f8cfa3062294d8ef0a51267e1af9134854718a4151451b8a36267a099c2f902650d3603b834c86230c4479f49cd81be4b5a4ddc3f3141d1a3634688ac8407633c10149a98efa09dc0c1818701f25dba4d3c3811d891a663c48698933b33dc4a0c301082618e4468883b1281255e4ab899d03b6296a4cec2e7134e25bc2098d3d19e9255e1808b85167232340ed84132ba923f61f4976b07d91f8e1158fdb09691a664e486990e2f1baca23469998921a620abc15708371b9c88f431d8e7639220abc7890fc6106c5b395b502ae5fcc18e842911fa29cc46c88f512ae234441d83030e2e1a943b549578c7218cc20587151f461dac2cac94d0b2923f6ada81572fe61f8c3c4831d0bbe106c5b3842914e6236447a88fd11a220ec181830b0e2e042c3b5858f0a96255c4ef87830c8e312a4abc9670b2923f621486330e2a1dac2c795c088371e240ab97f32b6a1f8c18e85df0e761d8ca449568863b2bb418e8a8d16ce10a453988d911ea23f4468883b06061c5c3b5841b2d9a3fba18eca8d15da10a45b3831d128220dc46688fd8c7223f42098bb29283) (ReplayFast.packedGroup 6 0x81400f822d022a07947098e2e845b05f41ad802105da5fd447882050eba07942a6826683cb04ecbc2813b06b605f493384f082fb00840be822d054a57640f242a5845a0d6c010817d12b60f9c1e183bd190256741ad8318845b447c010817d054a0794aec822c854b0d6c010817d054a0d6c0be802127d20bb490f8115003e1cf411689bf1742256c9898357293e0f0c3de831987da0b54641422d804205f4116835b27d20bb490f811513921d641d1417d863205f41944319934e05f41e742bb8e7a344a0bec365063200841a2817d03ce0d6c15d86c71a860f9c1e283bd240a1534492436586b600840be83450d820aec0f3873d1a260f9c35983c3240a0dba1a2c02106b64fa21a0c45929da199218ccaf300410aee0f493e882fb00840be81e582760d6c0f2820b85762c4a0f2c2ed0eb20c6490f811913924fa20bec02105da0d6c327835b13f200861e8836502fa00841ad959d2ec6610a0bec13b06b60d0484d842706ca082c0f287390c36153c290844f0c4a0ebc0be83450c190ebe1ad909b2cb204ec21386cf0e721dfc30583e70ace51a21a0c13b06b65244213820b0eba0d94367861b0c82412cb2c8739063a0ebc9f8834107cd0ebe36787392365082e1b2835b0ae61ce436783af213659640f2820b084a116c01886410a420fdc3af83e70efe4e8c2c6860b0b110ebe1b285730d9e0d6c0f294912cb2567426d853d063a38bc1ad94912ec259648ff863d075e0fb22b9c13b1d46565c213456faa1a5d5c1cd454f9dca149a22dc7390e5e187c22d420b9742082a22dc75f1dca32e40184427a03a2c4a212c75f12dd0d96bb1836507a30d6ca48965886cb0d9422d959716425764c20436587a2116c1b284270b46109410284490e725a7c7eb8e12884f0d941e8845b0a9e109cb308e0b245e14f4215454f8e72259c28b96310d0d0d961e8875d08b60d6c213966106ca382cbb689af2eba384a213d59730850f461ad842712ae0f442a79597013202cc05b8ec48a9f585430186011d890f462138957024a565c763845b07a214f639c84ad8bc24d32213d59706b6116c2569843084e0fb416a8098884f109c2a744ad88b61ce42ef8f692b2e0d6c1f383c3078a25343848b1d15b61a6c256964723863d8c22c85d30add12b61ad83ec88b7116c09d8ea288b704ecacb8b12883f52acc098457080217321e8cb5707a2026c00843d1a45a02046758ce68133026453843a3827613c204ccaeb024a3b1c04c85c514790dbe30e80a486cb1d7470596612ff6412a061c0c323210cc66bb96df0c810a8e0df904e82770d94316813b004e0d6c22d89a727d21a0c0f6413b86ca0bb439e862d06b604ec198836f27d20a8c0f1860c8547487c439811527d20bb439e96a325fe58342f1875d05463cba1b7c33102760d941ad83a306de01669f4921f03c6205417691970b9e007c8dd8c1d2c1a3ecc687875d0e7a14f402c841f1a820e8430590e687470cc409d836505da18b41ad908106df0bb485a42a5a7d2136c152433182761d741b282ed0e7a18b41ad86231c221cd4103820507a24fa490f85e3022a26a4493836f06621b141d188e7095a08ac37a826f1dbe46c40c143d182760d6c1b2873d05da1d743118e11040a0f446f7921e87a31cf431183739a221cd2133c73d05da1cd413397f482770d6c1b2813b0bc60dcc22583d085475c74480413b86e61d7c1b282ed0c5a0d6c09d90810e7a259c08c8517138904ee362857327d20a8c09d444b8ebe0bb4bf9801f1742168c1aa96eb2b82465a1b9c36506e6178c50783d1934e25221d7d779075d0dce57a8a0f06ca0bb44d3873d08b618b41ad844b0d8a4fa40f183730e52413c59287bd2f8e2f448cb91bb06c20d3c9c48b3323a20f4406384b5272253ac4eb8a10964b269ca20444b941e0d9417689a70e7a18b41ad90810bbe112a57ac36515e70bb41ad831694232f345ca4a0f86ca18b41ad97f32fea639c1f383bd13f2283c15295352d464f9400f821b2826125a507c35b06ca0bb4316864f8c9e42024fcc01f31ce16a44fc49fb823227ea478c75d11e12096ace92fe86cb269c22d893f06c91d1e35f87468d670ef4636875d1fb10d961b2845b134e2a2a1b2c825134e116c1b28a590cfa2bca1b2c9a72cb2209422d835b141e076c35f8a1106ca0fb42f1895b07c20b546e087230d662d2430843659d8e0d947e88ab486cb0d9430c8af39a7a2c62508cf7f1049283e4d3845b14b1280e72b91c92175209622d89a73085136e17a84db293e0ef43ae950d104927c63c68a7893b7276c5e5878d17250c661768319243e0dcc0f193e893b71e2c3c98b96933b2e2c2088b868bff26742ff8b62933b07640ee8b7286330bb44d4899d06321f6c4e4d75b246254041a980c5027926a617693e9243e045497f975a934f1d64b04499d920a0dce1b997571f765d6a1b9c35306a20dcc49049799496104c526490f921e25e22b3c567274525e652081db14b924b64968eb492df0be4bd649618b5648724adc3c507cd255e2cf96eb129a31824a0c72f0e66384233ac6230dea19d457a84fb13e11b8606d86e120c91bce3798cd892571864b4244998d922494359824f177a1ad222dc329093218b4bb197f32626527c176873d06b6116c495908107da0f9c2f183c528ba2c94170492b86522eecbb1445bafe6)))) (q (q (ReplayFast.packedGroup 6 0x1dec1f045e98eba5e5422495448ba725643d08a588b8b0ef432398c10d721dec3be82f5215a059c8d6802d0d0e1ba43948c592c8e0a9c2f084b48b1b18741ba97f3165e387a2b9cbbf17ba301a2b1c563003e29ec2b3c99900422a4a2b1c86b004224e45c3454f8bc252022a6c61b0eaa58dc4e980c90556114caf0454386ee008a290c3b31add0bee17a869d19690b9e35f824d05a238f47fe91f303de071417d91fd13a23f6c173957a8a27188c71591e32bad13c60ed965b103a20d446596390e36547a277ca751386290a26dc4e30a1112b61be8759070912a611182371cc1116e74390f1044a452a227c6c70e721c2c27c86ad2b42344cab0444b8bae172430843838706007c1c04439820a3bca212c0d700c1084e14482132b89108607b930f1e5d10160108bc92e290f3e2b18991183e075c5f342c397f2589461641a5834a2482130cb430efa10840e081d300f20f3c389870b0d5e1bb4161858f0b4647e4202849708164c4c4d182611b82057c0284261855e08fc21297870a26098440e88970a623282212ce6718211016245840485871bb41778d3d0e7a01e421284270586039c309849b0aea15ec39a44278dda370402881a30c2510968fc8c408843169c5a1877d0b5e1c4cc1f844305850f462f1963d26250f3e0e0825329d61bbc35f870c878b07749e543c39e72114a1d7c67d0c32196a1d1c4bf238e209a1cad30503d90dbe27084b923e10d9622f8a2086830e54a604329a4f6218c2ad84ef13d236ea193c03900ba62c406b9068861f1cf486842a5818a0a92186cb070f162c0a152c0b305bd08b643c88031d2e11d474841f196f22dea021c043218e44e41138e9880870a9473f822f2165008e021830d003e0e0c01187550e7a07c448880c913a619d20f8c023003e0e0c3aa8043061a1cf482f91888087008c02181f1045908c6c768968845b007cb7f4209a35624420f8c7310461010e18d801f0706008c18783130412019c08d873d0eaa010c116873519a6124c0f8807f09522442152c229046a392a116c73d0e5e21cc05d955c8087007c116887300862fa2116c73d0e6a334cb1b420db0362394154897c8413019c1898023003e0e0c1068027004a02ec08f820926b2150c4768be8841b0c4c187801f0706008c3aa820d045a0a94a95896c854b202c3aa82a523763ccc033807f08a603241048674845b0c4c1169662854b007c69e89ce841b007c1c193590045082e0649314808702ec057977d12960b7a011c01f070608342d5873d04160c3400f8383041a1db440080670086008c3de843300fe07c2106c20b003e0e0c02180230e7a0a9418c87c3041a5a9218cc7bd08650a96033801f066e269214dc48308d23a4a105c0430536010c10582a503e2010c011801f0e7a1ef421994890efa0d0403f42d385a6237a152c1f100860a9402186cb00463134219885b00fd0b4ea558612854b1b2c92a806505a60a0a106c5df1381082e8e4934e83e3007c4d240438086008c0f8801f0706574c03396df041610e439e877f0872254421984d1030d082e39e830f02360c620f8c043003e0e0c39e81f100ce0c34ae983370eda200403f41f1803e019cae9820b03e210241d1420b803e0e0cc0f95d300ce007c1c1873d061e0cdc3b688010416606c5e9820d2caa0dba105c06706c9010e011801f07061cf402180672dbe574c105830d054a0c669d5876d11bd0a96105802330ae0a92105c0232ba6010c033801f04160a9421988fb041a0c644b48c4d05b10c665268a4f14aa294c3468a56854b007c4a883828417202cb6f81d180ce237a021c01f07061cf418c876d00860c3440095d300ce01fa021c06700460c64193820b03e2007c1c1876d0e7a0a9402181d11ea220041d1404383e2007c62683a308b2032405b82df012a010a0e8c01f04160b644b4832903e2007c1d18459019202dc52f87ff03a10e8e1e6836f838e20ba105c01f07061db439e830f00ce2414400820d00fe082a1b2c01f05b225a44ed4345933a2e3a105c01f0e7a082c62690c128fe182c5f683a7079a25a4c0587a1068a21ac3c08c98868b1da48b8420b85b2082a194c7e70ff62f0a193c01f070616ac18cc067066e0a9600f89ce84cf1cac783420b92d22fb2011c01f0706082c717873d00461db42d595b5061a1ef49f84023803e0e0c10580230c25082e717801f07061cf4105876d0d8256d4186903f0efe17849f8422d8e7a12b4193420b9c5e007c1c1873d2b6a0c4c4a886c10c3a12b44c385e90c25079639e8f60837b52cc22c419595ba2c6c21b8b0682771cac4a04133a1ea13bc87e41158bae173202ccb59138e1b544284021804263bc010813b12650086099811500420d6c02c861b165e4fa202cc13b00b207941054059826604543af80212fe6007c224805917b64bfc7a64059804204cc08a82ed2fea27ec1ad873d2d36065402c413386b600840998115037a4fa20f2c35b022a1d7c3b841bd83ce116c597417d8d2206f2099c133022a1d7c09d835b0ee2082a099c11500420d6c225411582fa1d7408a861b00420bb439e81332cc2382c0f3834706b652e42108316822b04ec01081152d16082a099c11506b605f43ae87712881045601097f5003e5fcc0be82ed06b623c41038115104a26fc6a18d851f6e04ca08ac17d06b6008417697f511e2) (q (ReplayFast.packedGroup 6 0x1a7687c90fd09ca18940068f2301c60394875843f1cbe419c87c8625019a1a36023888b110e4aa40a8800300b91a0e312843f21f1003687c90fd09ca189406680b700da00347f38049033623143e388871186140c25b84bf097643cc87b858b0b6617cc2a985570ccb414487d400d801a419a21fce5d21fd003603690f921fa139421f85530cca215c0a8800d0d0643dc25d84a28d07011c72f8d6d23c5199631290f9019a1e944438503097e12ec87990f723c6123466a8e5e887f43f40c8806d21f2139431280cd087e2314b4988870b66140c25b84bb0cc910fe31280471cbe35b421f89d48c4b43e431290fb08ff11fc87f46759f32193e30690f68c4b117487c80b7015e365c31290ff090611d472f90f301ce038c1fb9051110a43ac791906708aa154c2b8856521fa1c140c88fe7009219d4145828d050e43c488090e10cba4ff41c98c550c9d19d687c84e500da03343ce9693096e12ec2d986658b1643da327c28b246e43c2323c17724ae5ef2312c45d00ce386230fc48521fd18360b78173207a03e483e45fd9e8240f22f4c6b121c1174e4908fe68b9f3aa47cc40d9910e1fc406c81b3057a510a2e2cd630efd170601080912c5916363aa875b0b6115ce7c98e0f042e3e722b7c481296114ee92a896889e71b3cba344dd8c6e136644d915489635b3400f44ab86ea567224cc3d12045101e0108a99149e0d341b1801f157d0ef606b925a876f255421984d128410aae15591a701490ed66618ace869b293c1af8a8085ab1724bfc424f8a8a0482109c53b085d084603893c8836b432c26e41619bfe01d426e41078dfa141204cce2f26250166a4f82f53182008402c86bf020e06d40f981610d62026416a82112c2a055a108c0590132527c32383bd0d7e058435882f505aa084cc608107036a07cc37d82512b2e0f5c09c824f04225f1c0928ec71f29093e6c1877f0b86578c3de90c52ebe162ca348b0484230e1c18f824f04210b5685697811b821c3a127c29909e64c1c3c3976684230a641c3831f1b1e1dfc2e195e31fca06641da885310aa084427390d884230a6417a86e30422192cc09856f1d4d0266109949f02c21ac4c608059020e06d40f986bf0c8e0ef4acb8021016e031c27b84ab0962201c0ab861f0131084e0b0805905ea42b432383bd02aa3c3427b953484230a6437286e30f0e192c869856f0caa42920b0c05905ea42b432383bd02c2055410886ed1e19084602c81610d7e27620b0d49f04a20bd402c8e2b0ade630408381b503e61afc32383bd2b2e0e1c010831f02c21c8c39486af04221dfc1ac82fb2bc6154c2d9987b136e1704092815702723b1c7c58f951f224c1c45f890282c30bd402c86bf215a191c1de86b50dda084c0b08f0c8427016471583bd042601641de949f0c8e0bd4128856f2bc60d6439081b5020e1afcc609597004202660f997c70f7a055c04c421385aa0fa20dac059020e63048778059293e1ac4c608107080e58f432385c3049e0bd485681b50346084a127c0b71ef612d2109c0592c7a191c2e198c1020e101c17a90ad036a031c31241b58c3a12642274107a93e094417a90ad0c8e007cbfa837531d603e44d14059a93e094417a90ad020e15bc02c83750b1a63aa02cc5c5130a016421485c5318200840f98157036a36449a941b580b20084c6081f302ae17149a980590852527c12882f5020e15bc12790ad31820ef418f8db91b361ae414a834d109a4ab4ae28213036a26b46d4434d88520ef46dc838707ae0c7c3c483b680b3041cc60959700b21cf439c8c3b066707cc6c881398c9e305a02cc5c50efe0ef4083949f04a20bd42b7834d02720bec395864706ea171412790ad3182565c36086a70d561b0c19981f30d7201642e685fd07d23d8c2e9405983e630ec403809b09b2193c86f8f93125a016226cc1f3165a2efc5b28b7513ba2eb2199c3bd3196398c1f44139a93e094417a81070ade0d3432383bd0ebe1ba41ac813909b2578c2b986a90e6a0ccc2bb8c288ae717143bf44d9a93e0bd42e295390d521dfa1a6c3bd05ea324442041078c461d742e2949f31820ef401085cf069a041c2b987790e7207cc0ab83e91c9e13622b9d8c10eba188c1a681070b8a008491081f326a6055a1a6c2f5215a0ef439e837520521cd468c8bc4820f173c311875d0b8a527c12882f53182191c1de95970d721834877865f0ae61cd43bf81070d4e17a41a6866a8ae7565cc6085cf0c1a43bc5b8857303e60ef432385c5293e1cec65e873b1aa23b1c1f48e4f030d15ceb7085728c1b0ef432398c10d721834311875d293e094417a90ad2b2e19940b38807235a00b439a90191d8e358a332c3bd0c8e6304306949f049e05641f48e4f05b6508463281208b9f527c12798c1077a173c4c9464f8ae62f74b708bd68b9f527c355860d0b8a02dc059949f0c8e0ef4a8a877f0e4a1cec39c86652bc6059c327802d2d7212d42e7851d07d2393c8e6466582b20fa47278121030d193e05b80b302ce00b4312d6150969187e39c81f30e763b1c30f460da93e094432381630c1a1aac35889188c3f35446b08f2d0ae51836323860d31961e0c2e286108c1b1d7417a86232036632c2e2949f31820ef4acb94b90e6a40a43bc81f3024a0fa472784d9017e3b1c6a88d5d1abe00442b984bb17e917162eb85c50efa) (ReplayFast.packedGroup 6 0x43ac1ee828b031e000c791806d123a445a053c18f00063c8c03685530012189406680470066330479087a50f5649ec46287f705220eac6ed941b025e40f40b78fe707325062001c62521f2033407180e51cbe43ac83383dd031e022c87d92e71982000c06c408b8ad20b1487a4009a1f2029c0bf80091b2e139c27184e1220243d487b85750af65522004c0f51e46022c87d80091cbe43e407290eb029a14fc652414d82fe154c0a690f320ce002472f80a721f202bc6cb8005006a00dc7cc909f036243d449e8fe70afe15dc21041b182fe154c07a8f2320ce03940048e5f014e1894066857d1fce275c0c68fd481b3011c0c78f1701b105fe04580a71f9e5ae20a6c08b0012397c07a8f2320ce43e407290eb014e189420580e9064e1eac3d787f711220dbc87b8683015221b41eb83dd21e25b8ca5f849d23c503d683380091cbe00cc053862521f23c843d387ab0f5e1ecc3fb88911bb640f407a90f3029a12dc25d84ce829b189487c80cd01663aa404285031f32138432740f58012397c01986251e421ebc44887a70f6643e405380b3097e430c1b78ea90ce902b63068f988013029c31290f9019a02cc0718f2320ce002487984bf015a05bc0bb81731f3240f4306880721ee16cc2708367166902b60718f2321f2002487984bf01ce43ac31280cd21861eec448853f0a15002600490f501ce43ac053862521f202dc6cb83f7091a5d54229857521fe4ff438285e88013038c791806d20ce039c875808b21f6029c87c80cd015e365c11990f3001212dc25d90f707f205fcc2a82d50b6640f40b9818b015a053407580f5138a3f9c2bf8e9c815b138c02687e90fca1f7c44880ad0fe223fc15a81b0801343e4271906701c63c8c04590fb014e18940598e291116222494a88750f663aa47cc8499001210ec2a985590ba512660718f2320ce3aa47cc80cd0166021424c816f02e616cc1b2c807207908ce83380e31e46189487c80cd097e00fc714888b11124a5442e87b32fc219ccbe880851fce14ac7cc816f239d022e05390f9019a022c87a82331e46172c07390eb20ce176487984bf007e43fc38283651116222494a88750f66395424c855312d517a63888ad88bb349042e545cf8aa639522e5c0a7011643d4119906707473c8c72f90f909c6189406685cb0fea222c1d190f30a06376c25b84bb09db40f4267cdf721ed126606680b31d52021471286748747138c25f85028467189407180e51cbe43ac35490f9011643d42718625019a1ebc44882330a110b162a9856d127a3f9a119c0e521d6052629f90f881d3038c72f90f501ca43ac87c84e30c4a43fca1387af11223972045c0a70c4a43e4442856921e643fc0748f2301c6039472f89d721d6509c38287ad09da237487b98130c961a7c350862f08521f043c482c5213e2f2c045849881d302dc05390ff110a43cc2b4862521f2033425f80e921d6039c72f85cf020e44040a4981321ee376437d91c2820f139c0834149a1e643e425f807d014e18940668d9727fa05240fdc8db21ed05262ec817e81d3029c87c807d1b2e02dc87f85690c4a0abc3828149091e03a20a4d4ab12222b643318710814f43f405390f502923c8c833806d009a43e42728625019a06440fd89cd10ce172c72f80e70a7e43aa0fdc1fb21f2139431282331cbe039c875828b050e43c487086831116222494a88750d6243dc1fa84bb2fb6205c250855b207a16cc7f3839702d908ce0c890f909ca189406680b70b96222c45d85030a1212dc25d84bf21ee43ccab085b310f907ee87c84e50c4a033411990f707ea12ec0fd4233a20208cc87580e71cbe419c026862521f2133c1d18f790b9f172c44543a3846643ac833819101ce397c87c84e50c4a033405b86d90dba0e8c87985cb111622ec28185f5096e16ccab045cb8c4a4aa472144cfa0ce440403690f90c4a273421fc6fd21fd08ce036804d21f218941468701139a419a0a4c0a721ea013487e862521f203948759067087e43dc039814922020a3438089cc829343dc83380e521d6038c72f804d21f243f42728625019a16d48798233096e0234267850302922224145828710ea43c487097ab17de40f22dac36f111221d472c4233a1ee01cc83380e521d6013487c86250466438414389cd0a7f1c1487f4233a1ee039487580e31cbe189487c80af0a7e08cc13781c101364c4c1e890ff13ae43bc3828ba3083a422a119ce5f1cfa08cc84f453fa1f2139431280cd0f4a1ebc4318891261a142432586fb0d4510fe07290eb21f21394312843f20ce038c72f90f90c4a033429f868c81a7154cbba40a7a1fa1a7406990f7014e3c8c29fc0e50a7d029e87e869d01a643dc0538e5f01ce14fe875828d050e17a488040a781a643dc05390f909ca18940668d9720ce14fc3d287ab0f5e22dc3fb88910a06142425b858b0b6617cc2fa85530dba604c88093fd0b965f5c0b9903c8a7f189472140d3a1f2139431286a71116222495488750f66034c87580e501ce3c8c7218e5e81a7189487c8d9705160a3414390f1220243843558f230976034c84f81c10a7e43cc3568e5f0d5e173c833453f966a430c2d985b502de14fc81e46af816e02bc1fb848d006211548f7865d2e1d1ab66f88e3a8d5718940718e5f0d5339d487f46a78c4a43e4066850309763c8c072843f21d5))) (q (ReplayFast.packedGroup 6 0x2b9a0a1d1d11cbd040633c859681eb478c87b40e99d3a43f2073c9d714b1038ec638e4281a7251c1ea40cd890643fa056c255010d022606a8a0d0109003625f87b510ee222c4718e6f04b2440487086b1230243da004c4bf1409001600091d080070194000c0011e46038c72f804701ca43ac00190fd20ce064487c800509ca002431280cd01660224870800d04aa09bc73e84250f361e943d587af21e21fdc448834103663de481e82b51ee50226023819109ca01c41438e771dae27343fb92a903660af4212400d80023c8c0718e5f008e0394875800321fa419c0c890f909ca0024398872d0e66033405a8d97039a094c4778393207a43c40378e148003000c87e906721f2139431280cd00da00342818889110e22343d987f7015a278c04280010066054472f91f921d60ac404440ad815a3e648338005016605bc0b98364801b43e425f800d21e502b687c800321fa419c2728625019a00ec0bb808b21e60034053d6990109003600290f9016e12dc25d956121ed001e0b99066800b000c00487330b66001c98885d5207a00140b780af20ce05c47cc80fb024612cc7764007800a05bc87c800321fa139400480b3020a3dbc0b290f10732067487080071e46038c0728e5f21d6419c73b83dd0fee21b2003c009000a05bc08280b302ca419c0bb82fd1f31001683380051e4643e400190fd09ca002431280cd0166064400690f1000e3f9c04590f3014e17cc46187f9035d029e00190fd016e154c2ad85570cca43d2045c4bf2d32430a006c00321fa06440028f23019a06bc00190fd032243e403684e50c4a03343f887f9116e22442fa85030f0e12ec88090f70d620a4400688c5009a43d2002d0f9000643f42728009019a02cc07180e51cbe43ac83380470322001400390f107ba0a2c4f187f1116e3dcc2f980d32079001e08094f4800b419c07180cd1fce27843fa92a9014d000e0048625019a000c83381f7000a43cc0038e5f064e1eac3fb81af00065ae40568f2320ce022c81e81711f32002407d800521e6001c07486251cbe0c9c3d2885701ea43e405785b3166a43dc1ff8eed0239022e00290f30c4a001c72f83270f4a215c07a800921f202cc08281671e82022a056c00521e618940038e5f064e1e9442b80f520ce002487c80b302e602b481e90f7020a059c2d98b34800f03d483380090166038c791800702e605dc81e8f9905fa260a003c00521e643e40718f2301ea0024001906703ee430c3d887df000e050c7b796b91fce24d481e4007a1f2038c791800521e6430c3db87f701ce43ac004800320ce07dc066800681eb001487980090006419c0fb862521f203340b780f502de001487980090006419c0fb8625019a397c3d4832681eb039c07190eb1e4612fc86187b70f761fdc4488e6f220206d4003d33521e100160a68e5f01b2053472f80e31e46039c87580090006419c0fb862521f2033405980f502de05cc056903d21ee00144c184e1010e0e1c1cc8001000e416c87040f5829a397c0718f230012000c83381f721f260743fc889101ea05fc1fb83f921ea43dc25d8e2881eb43e48338009000607dcc0e87f30f66053472f80e31e46039c87580cd25d6021407a823389760fe487b41f7831e063487881431fcd05fe0718f2300121cb439980af1b2e00f401d909f1f3203ec70e414da0ce002439680b300ae05347f3818d02fe1dcc05387ab0f5e1fdc448941b02de08cc87b80ad1e4603940fb84c913ae070c05f8a58815b05dc0564233a1f2138435341f78012189405b8ef32ac603ec08285b31f3206c6740903c82ff419c0a68fe7031a015c023800921f2033444290f509c60e8c07290eb03624aa476b90e1039a05fc039806f21ee10e481e417f8012015c833888521ea0e8c07290eb008e05347f3818d21f2138c06681b125523b5c87081cd00061ccc059817f21e2077c88083931e120414aa781f68363015c053417f80ae419c44290f50746039487590f909c6011c78b87a5014d0536001800902023a7207ac009016a02bc12a825d04b2427c87081c31d82094a045c5b302fd001600487310e5a1ccc05a8d9704aa09640a64003801243e42a9800321e6022c72f98b10f4a1eac3d7886324f61fdc4488e5521ea15f47f380051bae43c481e8199020a03d4833417f966a43da07ad41b06de05bc7a090f68117000c87985530012189487c80cd0166039c071808b21d63c8c83390f500da12fc2b4857d21f63f9c024818d0c8e22e47cc910101ea1ed43db9287114e1fdc6eb859913c240f4295816f281e546207ac0090e5a43e46cb90c3280a05bc0b98259207a43847f0929e8117000c87980e31e4600fc87c84bf0aa6395443288750f661262001c55321f2000c05484e309c243d487b857d1fce022c1a780f521e20fdc0048625015e039c24683eb1d820e9a07ac0f520cd053647790e081eb397c05387a50f5649ec3fb88e91bae506c07583db2079029e72f86251c86109479180e513ad022e87c800309c643d444280a6800743e400190fb2482397c04590668007000c2c780a780121cb439980af014e16241fb8ec11dca48da053c0090e5a1ccc1a181010afa5bba002d067031a154c0048625019a39ec4748dd7063e001481e94c507ae3302001d06721e2029c72f80e707d6000a06cd24121f5000e0538e5f01ce) (q (ReplayFast.packedGroup 6 0x43e40038f9921e60034030818900c6397cc5880db0f561fdc05484e521fa068c8339377207902a687c8e5f31621ebc44885b521ee47c425b85190b15018e00093e680c3003487990f9000e3e64000906701be001472f98b10b6a1eac87b87f700f613d48f19813019616bc87f806302823f9c4f0817702e23c8c81e806120921842031ca010852039a030c4fb0fb100360038f9921e643e400090fb001a3f9c0769067031a20ac0bb8f232092185201fc49d01e90036b75906721e643ec0038f990a5e001c7cc9775146205c481e4007807e00340038fe701ee570408f4007a1f2001472f806301f240f403090f5000e43cc6cb817b3162139c3d2910124f64f742a98dd680c7001c879800d21f60004031845d08f6021a031c063207a0854833800721e6003401f800100721eac3fb8ddb1e4601d43ff8095023e047428d8eed13d9018e031800d0c25018e003800d007e1e0ca49811e807300e47904061800e43cc00690fb007e1184030852b0bbe152407e80631fce1564c1b88a310c649ec19497db1bae43f42fe90f680c701842ef8007001a152407e8fa30a5643cc1f890fb08c2212c0744061807e000403180611e461ffc0548fe701ee313409140a98002003487d800721e6118421a85590152125456840a9801a43ec2ac812700c23c8c21a800721e616142fd860303fa40f40da90f880c3018487c4063807e018c8e78fe680c7018c87b8001007e0254791800721e6003487d84610ab2038c0a14063800200fc04a8f23086a003487d80a91fce1564031813320ce03ecc4c903c81f73b346ed40a9807e473a031c03f001a43ec00390f308c215649db886923d622f46eb903d01f23d0409190fd033617cc2d98e2f06c205aa030c00d21f6001c8798461007e0004271819d01aa05ec2818e5f1116018c94a97e11fcd001e00680a9000e43d407d806121ee16fc30940fb800e43d400690fb08ce43e2003c0a90bc2151c3be803f07ee001c21881232e6e43fc00e80fa80c300040a184e9007e00040548fe91e46390c3d7889100c243e207dcd5b0245018606d80610566140a067c43f220102a60068614800f0fdc00690fb007e000407580f701f23f9c81e8193000e3c8c04a90f90066059409587dd11220184043c0691cbd018601f90f90002025400690fb01b612040fd4033800211742468e5f21fe036c0fd888b255201840e69642800f03dc7f380f9207a0fdc019848d1cbe43fc87c8007034900ce07b8fe701f240f40c980eb001a43ec0b2812b250e1fd4054400d807e365c0bf8321001a00cc879854507ee047c98f842b01f617843668de131ea186c8924033a1f200340bf800123a2397c0bd84e509c243f4c4a90f6801b021c000803f23a2397c1908f230066033c0bf845d0916017487c90ff21e61ebc954819d11220034083850b21d6440437d9700810f0c84791817f0002474472f825521f2021c22e848b1a7212fc8794087810e43dc87c817f000200fc8e88e5f23c662542cf90fd024a13940bd90f3263e07a49de4087a1f2095400091d11cbe0c847918033019a021a190c001007e02542f087ff02fe0c842d4859f0a8a3082190c001007e02542f087ff173e049217ecd97260905fe00091d11cbe43d40bf90f91c32138c06d817b21e6151417e84b70a06080c44542fd82f643cc06d803f000202542158f2307f2390c87b87af0976324a0bfd0f521f216a401f81252376117400091d11cbe138c06d817b21e643fc101888b0a06142472e84b70df61bf4875843122020a848a182da82f700fc0ce98b125fa47c201fc16f007e3c8c0bd9067207a062c0bf90f321f2037c0d782798fea4aa4c58821482ff178c0bf8e5f248218520bfc03f1e46419c0bd903d031605bc87c80df035e1fd495480011b2e05fcc2d909f04f20f820fdc4b7099207ea0bfc05705f900fe0b7803f21e605fc72f906721f20bf4145c0cf1c860a2c3d590fd0fee0c8217ec5e30c2a54d44428e18856343e472f84811c3215c487d41a5832600cc0678483058a390c25b84bb0f4a1ebc87b87df11223d7c2d995611d86137c8f0910082ff00fc87992412dd5022e0c689e10ab20ac43f8403f807e0344833403f82de000401f90fb034a3f9c0bf93e700ca43e487a845d09c6022a0bfc16f1cbe419c0bf89e0834b00fc87d816f000203dc97190fd00c6397c8338191035e05fe0bf87f4807f000417e8fe7007e069481e847b1c861eac3fb80a99bb6419a01fc2fd1fce05bc05490f508c20c9c01f8001058a06960318e5e8153419c17e8fe7007e05bc05484b7010a1edc3fb81af0322063c87e90f10afa0692054d067007e05bc19380850f621edc42b87f7035e02a40c890fd2aaa3f1c87b4327897e43e217ec16f05fa1edc86190f885fb05bc3fb89e120cd0b1672180cf27b50af614280ca856712ec79142b190c649ec21d801702550a2e06f80331c861e9c3d587b30fee0214a6d8ddb096e13b2137c19101be222c446868d25521fdc721806130b621b479182b3213e024c8754253a85e375a10ac0051cbd077e00081df051644046ff90f08407397c00092a91c86018479189d7039b085413c8202836b3b7472a419d800212dc25f80951e4505fe95492e921fd05962a9855708a613ec87e40f5b1621ebc44887ab115216641b7855301e905365728aeb0cf2) (ReplayFast.packedGroup 6 0x10642ce90f51fce0fbc04784f5283216047729014814f43e406f9066802f397c06d8016813f0a14bd2803104aa09240db824b21c2090c9e080e68113001c7cc83ef07f20ffc87990f50a5e11842aa809e810b001c7cc80698012419a01fc0071f3200260bb8008802f43ec87b80071f32397c01a90f90902139402e8ca50f4a218c01d801721e614bc71c803f21e900ee87b84f9019d005e87d90f91cbe120427280071f3200d402e87af1122140c25b95610b66397c87d90f90902001c7cc803500ba1e9493d97e51fce005c3d78891116e1394652803b21ea15543c585f0807702a487f4017800e3e640cf81b120cd00260038f9921f201a4004808501de40f403b80170076397c04490eb21fe275c241870516522cac5d1825504b2501c870841d1dde4b6a044c03b000e3e6404280ed1fce002403480a704aa022422e8e1905620fdcb238452811300ec08f8e5e8077001c7cc808501da3f9c077903d033e01a487c803b000243fc032845d01121bf4382910121d6238415090f7015a0b6a044d0f9001200040038f9900ca123487a84e3092243ec833845d007603f41198088802f01a403e8001213e005c12a825b04ba5c0c8754017a1f203540038f990076020c3da929521fe0024066808501de40f403b80170002019422e848d20ce43d497584e3087a063c0c883d921e237fc87e40cd80d203d407d80a79cbe001c7cc808501da3f9c077903d033e03ac004806900fa23dc22e8e1905620fdc22b8453295e1d7410595451db6241a042c0071f3200ec87c8009019a43ec0428087014e397c72187a70f96043c18081110a5623dc12a82c5096e01a407d97ff0c7a041c875825925b64382083c6c1000245d207dc25500fa000407a970304b5029e00480011ca2029a06cc3f91872162a053d0f90012033487d8085010e001c7cc803b21ea029c25b80d902221f243e887df115603ec87e85550b3103ee1fc80071f320b54c2a903d0b6638dc83340d9814e12dc87c90f50012033487d808507f201ec000852b086243fc06c85550ab243f47f384f7034e1b0430e80cb2ef243ac38280fd20cd036687c90ff01b21c148fc90ea81b343e487a84e30012033487d8085010e0354284888b114e1d942cd40a7a1f243d42718009019a43ec042808701aa001c7cc803b014d021e233808721e9021606690fb21f2001c7cc803b000243dc25d80d91cbe4d0c0038f99007643e487b84bb01aa02143dd889111b5036624082c4819b43e40038f99007603ec72f80d921ee12ec06682c481b303ec72f800901b2041c70c811fa0ce43e4145800881f74904004d0f9000e3e6401d90f32062430c72f87b5252a1f34004845f08e643d487d80fb02560444295800c801343e487990c30f6a1f3494a90311cbe001c7cc803b024e43ec004852b0a5a04ac087811f21ea03ec006411fa1861ed442e92950f6212fc036804d023e0fc472a8827082e1e543a781d50cee0ba494d412b800e3e6407680ef1fce40f44fe97750b9e43d2004d0c30f6a1f3406a803b0012005c0884127a1861ed43e680d50a5e4dec00b800880d343e406a80071f3200ec03490fb024e43cc239852f218600243da80170481049e03490fb0df643e40038f990076049c87b84bb09c211fc0444127824e021c87c800120ce0a2c7288e5e824f01a40038f99007643e487a84e321f61bec0008ca5028503f627180071f3200ec2338089097643dc25b80d511fe22343fb81af1bb6064481e82d521f901a637d90f9000e3e6401d80fd00d203ec87a811f248243ca08fc4e3023d03ee06a80071f3200ec24785690ae243f47f380fb01da1f543d987cb2186021408890f3096e14ac9c3406981fa1bec87c80d5000e3e6401d806921ea123c8f190f70976138404287bb1122141a034c6fb21f2001c7cc803b09c601a4879811f897e117c044406981fa0004248806881fb1bec87c80d5000e3e6401d8e5f206243cc07e8e43058a1ebc25d889121ee036408384db21e9041e24591e281fb43e40668e5e81f7001c7cc85530ae263547f340f59cbe427c8758e7d2dcd03a607484c9000202540038a1709920fe42188d970002132404b86cf07c20252074c4c907f2528a06cc0d908ba124472f80e921f103662a980071f32036404398950ae243f47f3819b210647ac3d58e432482397a06cd0f901b2000c72f40d981b203a683380071f3205dc14540d9a1ea119c06c8e18810f117400080f501d2021a07ac45d000243f407d806901e903ee22e83f923c603ec2c585b30b8643e42a980071f32139407e89651fcd03f622e80070ae2518c21540fb88ba478c2a98001096e132479180fb1fce01a415840fb800e3e640cd90830faa1ecc754906681eb397c074845d23c6154c0038f99006a40f407a84b7099243e41588f2301aa3f9c0ba8253010903d6a4391e30c46162c988948f08661df4a3d40e988ba625430f90fa81cf0a8415690eb21e2037606e933480c738e4b36937a801b00040068e51001a0fdc87c80071f32397c01a80db00c6114c06384df21fe120c64a80a881c712dc2154063a1f2397c06d80071f3200d4000845d0916017487f87ab0f5e00743fb889100c602a426f84e726ea1bdc88040a9803a00042848e5d0dfa43ac14b910080c7184c030c0071f32069c0d18fe720ce40f40b889e0801b))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc25c8062810b43f400a910109fe00ec878818f001243dc03980071f32000446287f1007e3c8c03a808502e240f40d180cb054243a48754085831e002487b807324b5005600a803f1e4501a60238068802b000c87d80150c3e003472f4015807643c414c818f001243dc03980071f32005472f8047006a035c034d2391e41005600a90f3007643c414c803921ea013487c818f001243dc039800101be3dd492d889100c305bc0fd809480731234aa54015807643c414c818f000643ec00490f700e6001c7cc852f0072397c00a804900163f9c0308f23001a018c25c90f880c7002487b83f3000e3e64020841510b2217c42b87cf094204442d9816f02e2578c81e4061897a3c2a00ac00921ee01cc00190fb007643c40c782990072397c0038f99002a003479180d1097a62e43df4015800643ec01d90f1002a017606f90f8802b002487b8073031e0a6401c8e5f07e6001c7cc852f0082219c3df943d0f9a217494c87f1082a12dc25e8f2326ca5e940b7825501ba4dec875801529e237e48704039808e11ec06b9239007100ee00190fb21fa002487b80071f32000487c803f01be3c8c03a8dff220200ec72f80350b6a12047908ca521e61e943d787011022224487581fb012e53c4170825521c2427c0dd8df88077000c87d90f9000243f401f8f2300ea37fc880800d01be00ec87a800921ee0fd487f86fd296a4a5444588fe8077000403a8dff220206a400490f709f6032c142829f21d604b4380888f1376230487986e307ee12349d7400d88ba552a001c00321fa003487a805d007643ca02ed0fd0006003487a9241035a397a001c0071f3243f40018e5f006a035c02e87af11221e943ef927b2552002487b800d21ea13a4026807321f200fc79180611fce03b40c68129118a018c0d181a9207a43c41d8935680c343f4042803f1e4601d487c806100d22b4400690f5001243dc27483f5000e3e640018e5f006a035c02e87a510c610f43a787af11224aa4026858f00e600046cb81a700c6062c0fb818f207a43c407f94af1bfe0d2c880930f0ca600c40db879501e203cc450851480c701d400490f709d20fd4431843d009a01cc00088c5050a077c06590eb09fe440410886d921c2018c282400380c2000a043d54b1cbd02168798061001243dc00690f509d2001c7cc90f901be12e42da85031cbe22243d98ea92a963c8a034c00d21ea002487b80071f32154c2b697db013e3f9a030c0071f320184879804108ba002487b800d21ea0fd427485af21f2037c25c850311164a5442e90ff104e105c325862d020239140a6406188ba002487b800d21ea0fd4274804d000e3e64000849121f2397c87f80df006a017400e82030f4a1fd4431843d07b237fc878818f1e024384007c0611301003600490f7110a43cc87c800d091e16d472f400d800e15a444284fb08a61004966800c8013001c7cc9067001e0024791400f801e13342658d970efd003e833800121f2037c00784f721fa02140c881af002f05bc04a400fa1f2419c00b90f3001e001c7cc808700d2154c2b4856d21ea3f9c271845f276e027e8f697bc80d3021c87c9067001e001c7cc8069013e43d42c591e32aaa16cc247903d1d02397a04fc087001e365c04f8e5f2f4a182ca3f409fa1f2005c87998b10f561fdc271804d010e419c06f807b000e3e64000806101960a1404f87d92079027e037818b02e20ef2043d06721f2037c00b90f321fa064404281af036605bc9b28e5f08ee09bc9654085802e09e48794069802e43cc22e845f23c643d2031c4b729e100ee23190fe802f001c7cc801700d23c8a00bc00f0002132404a809707f2178c1c49880801f001c0428f23002e00ec00790f30992123406c400f810e00ec0428f23001e40f487d80071f32000404a84c90aa243e487984730a5e018c2cc85530019018e0038f9901de22943e580a726f500ee0428f23007643f487d80071f32000487a855500c6025425b84c921f243cc72a98b72fa1018e01d90fd21f643d42aa8133000e3e64007903d01de0214791816f00c643cc07484c9032e16cc87f8ec307b219bc5804017807643f424f801721f100ee01d80851e46001c7cc90fb099243cc297804121f211cc25b800f207a03bc04f909f01524dec3e8886121fe18bc20c40a9800e3e64053c17120cd027e01d80851e46027c26582fc813f0214791803b099243cc00080870ffd02260ee8b5e807700ec87980851e46000404a808782de419c0038f9921f6003c81e80ef031620ac87c403b810a3c8c0008d97012e16fca3f400f810a3c8c03d80070002003c87e84f70b92068c065803b02de3d040b4802b020a5dc404a87ff289213341238dff053e3cac7fe403ba1f243ec0428f23001e43f427b85c92ac643cc0038f990a5e010401d8fe7220a419a01dc00f21fa068c2e484f700f6000407f816d27aa0bd41e48356801f43e40428f2321f6127c0038f99002e029c83381910112037c0d787f50ff24a1c44897e51fce067c07f800f21e613240438f79007601ec000809f0195003e06f8191035e1fe444887f50f9a1fc403d849f000e3e64000847326f63de4005800f00760af40a840a7810a3c8c24f90f9002e43ec272807b000e3e64000816f26ca12dc26490f3008214bc23980a70a06222c94a928710ba229c71c97e5082a) (q (ReplayFast.packedGroup 6 0x599421b840d113215743c588cd0bd617b4537863114d229ac02ec5d70d8e51ec2e64045810212dc024835b00c61e2c3c68069008a296452394dd0eee472c5b78a4f003e163c526905d14850116031878d0f1612dc024803b06b60d7c0428405151624fc58e801f008a0bc4853805d00c216e41f6406180c20c4478f406186b6088c11b98e71bbd011600f803b00420d6c18a83170136639c8e080611dc60c940224085896e00ec010835b29ba1ddc5b787710eaa101c043801f158a24e455e80852dfd021e25b8a8714fe29ec5448085886e103434485251e9e5b7c7a54069809200ec1ad81d3010a0d7c0ec80690ee21ca4c7b8a852ee62a22042c1d314b2295c5238b6f0ee214945cc87291486049448797732a820042034c04906b61014545893f003e0c54589873105e20bcc32240638092296c1b1835f16420d6c3bb8a8d003e2b2a030c02106b603dc8cb93d513bd0176010835b258661941f24049804231fa020c4751c0500ee02484050076010200ac0210029012601d85e300420d6c1f383ed2dd6549414f95350352032c7628f6301ca061c0c190b1008e5b3425885690ac6093c03f4047835223ca01fc02113d62a2c6f38aa2807702dc1ad805d0eee019402e835b00920f9c06485e3270202dc895803f004201741ad87710eaa01241f380c90e5a00ec47291a70eee53744eb8a49081201fa01fc02100ba0d6c3b8875500920f9c064872d007623942f1938116de1ddc0318047062a09c431f9312807701741ad87710eaa01241f3802129ba1ddc06480610076083c4eb81f1149200fcb6f822c808f00841ad820f008d01862f180610c21018e05b80c90bc6018c16e832328f9018eb46963b0865018602e835b00920f9c06380b7019202f48958db105bd0176010835b080a0f9c1f6953521521014a9a860109f6178c1ad83ed25620f9cb7580b7004201742d480610e7a54541778315312e639c13a866f092e4ecc3b0863f061d018620285e306b60fb4958805d004227ac5908061288e6102030d53509f6178c95880b72c8e01843a0969680c35bac2d485e318ee05640308497012e093ca104061af4a5e4a02ec0b706b65baca9a84fb0c0216c439d93f91996158c1f696eb0006019413b807f0a8a5082024c5e300420d6c39b94dd0eee472c5b786db0ee216343bf9535003e52ac0268ccb00910136aa597928093158c00f835b07da01fc1db86cf2c8d01061ad8021008201241e68f8307d9012602085e306b61dc439694dd270242b402483c107da54d41df860901ca057481740498bc600841e980c5215e09b2020c5e306b61dc439694dd00825aa41ce815504d9011e4eb971280830d6c1f3803b0ee2472c3bb8b6f0b1a537422c8021038e00fc49c8a48807f19a414d916908e23a5a01dc35b0eee019a01cc763004202441ae40338e6e1ef200bcb51086e2d1a00ad64909dd003e09f842e801b54c49c38c52800f54c42458c52800b00143c78006801729ac54281d714a5001e0028cb3070a001a004c5e10bc602fa003d659000e17fc0f990be800f3f7c002c2d9026207cc09c96592f05000e1f68b9d07cd000683380010006064487c803f01be3c8c00384b7012a05bc0d787f5000a00fc791800d21e6000400384b7012a025c00583f701c6245c2164007807e3c8c0058007008e021a003c00321f2037c00490f709d60644039800702a21e743f8933c800f00fc791800d21e6002c03a80030bd6001c0008d97050a003c7f38015000a005c880828d006643aa002c00b007e3c8c002954b1c31001695490f901be001c7cc80052e86397a00bc3f726ce13f4b1a875b0cba032c2b885790ffa1cd42c3813509ae3b040e182fe802b00fc791800d21e601d400190f901be06442f5800921ee001c7cc80010fea222c0d781b323a605bc0b882b50ffe3fa481e90eb04d609cc07f95e3168a55cc2e6400f800643e406f8191002a43ac00b80332202003c94387f52679003e0038f9901da0034879800b001e000a019c03f1e4600348798d970526438480594f0802f001c7cc80ed001a43cc00190f901be002487b84eb0322141c445888d250e1fdcbde81292fca36ec0d98553063e43ec87a83d70756414436d90f0802b001c7cc80ed001a43cc005800321f2037c00490f709d6064403983fd22020524283888b250e003ebde8dbb0aa6400c87a400d801600fc79190f9001243dc2da80868017000c87c80df001243dc27580071f32117400690f5001643cc02083f3097216d42818e5f1116123c42e97cf21f5002e00690f508ba00fc791800321f206440038f990002123472f800b0066005a006c45d007e3c8c00190f901be064400490f700020fd400a90f3001e43ec2aa893b10d24a543fb800c802b002487b90f90b6a0852007c45d007e3c8c00190f901be0644000849104061fd4006c88b00c206ba005c0351e424aaca0d4003801243dc00184e121f1000e00190fb0016187c72f803f001a3c8a005c015220200ec878818f21fa002487b8073000e3e64000800b1cbe00d406b8f2100d21eac14887f7001d002e0038f9921fa00548808001007643c402e800b010a0a444c081a3207a05c407781a71fce063c00190fb21f200fc4158f23011643cc01c90f48017000c87d800921ee001c7cc8049001601347f390f521f200fc791803921e6) (ReplayFast.packedGroup 6 0x2aa2061c0fb15ba1e3455c801f00662b54c228adb03ba537407f8a9301f62b743c68ab9003e00cc3c58ad90d7e611456d873707c22b540618ad70202177c2d5836b0a96143447580ee8203611456d80fb15ba1e2c56c80c315ae2b443c68ab9003e00cc07f8a9305ca1afc39b83e115aa2b3c1da850f135503fe56e878d15726114acb8ada81f7005cae940f3aa86117432840f184ce152a077d1dd01de293407f858f01f6292c07a803301e6294c907873f0eaa1d5c3ac8a55149e291430c82e50b225bac51140efa04a477439d80ff0b1e03ec525935914aa03bc2f3948881df03d40798a5301e203ba07fd1dd0202042c07a80ff12a2331a080d1dd002a03ec0798a53020225e45268539113a20ec07a8033060a2914acb8908820304044a891dc8203351c52c80fb01ea03fc092810101e24092080c0f5024a03cc8fa8a23149600cc5298a410016026c0408f1d0b521514524840f166103fe6a38a590e6e296c3c58ccb14ad03ee07d8a5a81fb1b44af540fb9a8e296439b878b0f7a295a07ad0251efa03d207bd4dd0a85037606e926681eb477481280f501e624241bd87712b3a476207ac0f5003e242207ac0f51a8e29641bd890881eb47742d491ca81e7296c00b8fec81e31b2c1e540ef8d7e0f2c316800b148212dc0198a4d12f2331caff83c481db0fec10940eb81762cca074c6271f81039e2e0868481431bd405040e38c460b3206fc37b0eee007a06ec3772d7a036ea6e802281b315341a4922f0d9e5e8c00640d588b612a474c82212211033eae591a71c79033634a918c818b3624b85810b028a3632056cfc908ee3efa054d7f305da0dd4bfa873d13f634440df813a814f0e148c5409f9f7214d2048cec7011e550a019d8c3012253e40198a8a812302a453f8a8d14fa53fc00b8a85014e2a1c04f8a81012202b453d85af0dce5bac521800b03e6297404d8a270cfa1d4a056cd652bd218c2054c0ad14fa253405440c38dd6144a056d4f90f862a2a054ca7b151a12dc00b85df150a029ca7c8a8715161d2430c86310cf6160c4638a810122234c21b89610cb629d40fc8a42814f53e454587552c160244acb8766813f2a14a7c8a8b0b4e29ec31888cf1136220c46388d3107a19ec3a4861914fe104c39b8915213616941ad8a430f1a29e490e8a750a4207e453b865b2912254c2f182e7144e2a0c52e84670ba102464f88a8c810f01642af4085876a214421b98a480c72af43c68afa802f14f400b8c7a80a30144242846f22d501462368e98808b2bacc1e8a3c802f113c30e86c7008a63bc39c8e2b0d7625ec37695b50c8253ac5d482e104d247e41e8937500a237048778b4305de175c2ef82610c1251948ff93f12002569ca4593a300425a2c19c879f20de10a458c8ba5223a005a028d5b50d8e187435d826929d65de4c7780b321de0b5c028801f02be26fa022c61d00c601140428087089656f2043d8ef010e022e05b80c70e8d021e36395e70969021611590ee80d30f041f440458c3a1b1c320861d0d8e190c034861d010a17ec7d0851f0089021665194eb269d01a630e95b518f6568465f94eb1945018e031898b03d2113cba740638c3a01a4031977280d363bc363801f0e1631ec2d1842680c763bc30e8b2f0d8e3fdca8a85d70d32177c3208ca304c2018cad396e327da1c4a031c01f0d8e54542eb8ff70c3a1a642ef864123fe059c92e871280c3450488d900d211a45ac6fa8eac802f38fc7168de51d1605cc00b405d979e2da45ad81dd16fd01567968bc11812075c61e400b921e002a027c78d1629012639383a080770e141a8401580420d6c0248015154653743bb91cb16de1dc43aa8aa515322a4c2c78a970e561ca439f8a9f086e143c01d855d24061e2c2f585ed0bde22644498aa1153621c446b889f0ac2011454e867b0c32195c24384890dc2196a022c5d70b9a1b1ca2d947a8077102c208840d153a63c454a4015809200ec1ad8045147a53743bb91cb16de1dc43aa8a3f146628b42c78a310e561cfc51c8437009e005451b84110aba17ac2f6945b1469005601d8049008a28f41ad87710e52013cc78840b002a1ddc51687551472537451984370e7e2dbc51891cb0b1e28fc3c5855d147617b443784af1469013e01d804506b6012451e8777145a1dc43aa8a3929ba28cc21b873f0e521cac5b78a312396163c51f8a2f2cca103444c878b0aba233451d85eb0bda18c451a805d146d01161ad8045009e53743bb91cb16de1dc43aa858f0e561ca439f8055159a2b9c5768ae115be0184031840b2b420dc2031cacd086e2b7c3c5855d15d217ac2f686c715c651ec08a406195ca19ec45640558a9e013e022804915d6178401f80630f16013c58e4045808a0154024835b080a567458e878b00c5015602284b706b61ddc5b7801508660154ace89a50d9653741ad87710eaa1ddc42d8713239201fa02ac045002a0d6c3b8873f2396163c3aa8b6f0eee537425b8563061a10cc0308069162e2c4402a8b0b086e17742eb841f22f101a60308af7162e015458f84371df5018625b8501234a43242ee917c802b0d6c3b8875523961ddca6e83690d9e00540318067069a4e04198959d0bae182c2b180c30bda5c6c1af8a50808b12dc024835b008a29c4a6e877723962dbc3b8875514e6299c531858f14ca1cac394873f14da))) (q (ReplayFast.packedGroup 6 0x1ac024891e80db005cb7f406b8f1a250a024c049002616bc00f806b0092004c2d7801f00da00cc00985af003e163c39b84c11a26242c458892e80db012400985ab125101ae26097108093287c02486bf02850126024897f00d6263450f897300da01c4a8a85df13ee0314410878b04ca284c0ec8017140d01ae18084c1009225fc049806b129e01bc039806d0efe344c2ef89ff0fd627da049c06d00e21cf43bc873b0e7226344fb8a07018a20844f3404980d6253c038831d0d8a27dc0628849012626c42fb824d01d6344c39e8049131a058c091810d1aa503ae4f9894f00de01cc03689ff0b7622d43f78179131a1a6486086170c3a074c50384130985024e035806f00da01c41c389ef071a0e3c4c683a505d61cf44d08d1306ea4fa4bfa8fdd07ca024c1348ef0818b01ac4a7806f00e601b43f688b302f216ec4c682bb13fd01ae08e81132e0e1c8c09f898d02760e942f1806b2b3a0b441ad8e5b028226c409a80c5021603ac79b80ca82831b1412687e2823b0474509413f827e044e4b9897f0226281c09d85e300da01c40ec814107da0d6c0a28a1305721a3c2788263131a20745d3821b119627dc26a89f2828b01bc0388b43291226340f98d7d243235ac1cb89b08283044c503897f03b201b403882af04c620744659021126e34f4038806d12fe0764157826310322114908881d119604ec14f83a50bc601bc0398a1305b61a3c07286332a6a060c38c871b0bd60e442de89b102ba27fa09dc5e300e601b403883e9055e04ec4c6873d174e25cc4fb814112fe044c9a98a0713e60764209887f04c5050e3c58a12828304ec4c6813f8e7a5c1a09dc13b136204fcb838727289104fe09d89b107ce0d6c1f482af00de01cc036807112fe25cc0eb825f051e206438e82e324225aa44ff96d70b7904ee038806f07ce0d6c90c897303b6044c5034135a8c227ba08ec78b143d0466177820c822f10a4010876b22621c5477b40e380664aec08040a7814e0be436280e312ce4fe408e40d38d6e3b4c35d40a792ce1d7c07191b9014e187436285170e76034c14089c4814f045c0538fa281c7259c28b8ded0c5218ac17681a10d8a04647e980e323ce02bc05c80bb050239c4084953d062634cca3340a78a4604dc17c875f026a04ec73980a7027e1884092413f827e5fca053c135026e1d7c09d94dd0a4600940158e7305f200b40538fd3027e56d421894dd014e1cf422640a7826e0be4015875f014e2cea09fc73d06262e6a09dc5a3026b148c016802520a610bcc15814f0e7604642f2868718b904c66ab877e80274d6409880130aa6019c16980c2826304c430a85d70026154c22191d08263004c2a986132d7a257a096c219301904aec0d95dd04f90416092809da4aa5e4a04ac5a12cf9004e0779359239604b41bd810503e60254095809d08ba0d6c90e89e5002504160968105012a04ac04e96eb23960dec1ad921d026104ce33e823a826311740198a3316022b8457f80130cfa38d44ee8a66825b005c095830c820b5ba404e409582560274b75921d24aa025409691a72b96083caee80b50209025690787291086413404a412da39604ac04e845d2dd60dec1ad921d025a024c9a7801396022bfc33e8012825b472c04e96eb06f604b4122812b2dd6472c1bd921d024a00cc54c8a3316022bfc57781f903b604347c2412da4aa5bac118401380662a645808aff00262c0a095c5a7013904a60ed81d717e104568d38f51191d02764a2809c820b1ffc3b78094813b472c1bd835b243a2b44580803315321d440fc812b020a04a408a81bd2dbe027208ad21d23960d6c54c8b010ea20dec01981f9025604140948ad1025a019c08a4129874a2a648d38f51160e0e6c094412da3960d6c1bd80332dd6487454c812b060a20dc4668b010ea207e40828ad10d12102c31a8aff0f72472c033921d15322b441bd9121025a37f42378f9a825b0e94b18811d160e03e41d98ebf020104ae8e596eb1466042c1bd8033021a2544577412987660402093c1db08260c1c41b8839119a1372009c1f905ca1d4430c81db2a3e231c468883d11a6203c195832d0cb20ebc11c819905321b5c15f8012823f07e41af8000822b0b1c326847b08de442a088d7f31861043e3c48595216d036e1bb960b01b5041e4b480ee820b0b944184101820a0404553878d156d04060778107155e2adc3c58ab3021e2ac408085af2d92169c30986e712be2a3c00a8a6100ae5742080c107155e043c558867d0186007c019810103b62aaca4d918d11a22ab441d909b133e0de4547410f820e2abc8b996bd0066040406194dd03b62aac34a918d155904060808aaf020f005c559878b156d04060808105956a1e2455b410180662adc3c68aa70b5625849ac8a8f156203bc30c899f03b619f477b40fd943a0002078c6bf018603c4a6e8a6701fa29b442d867b086e03bc316830103b607cc86a40fd81e2005439b830101861d549ac8f070b1e2994487953707c22892078c73701fa449c2ef862d0f8616ac18080f081fb03bc31680c301fa10cc86486cb0602076c34a82cb2392537486781ef270258ccb1a807e81ff043407dc1db0616129426c88388187248cc228adb0e6e03ec56a8add0f161e3456c8ab90d7e007c1f080330186298ca3f831d2bd6254c1738567159e0ed43288ad31f4a) (q (ReplayFast.packedGroup 6 0xae02487be801f003c00f968b192d003e033800f005601fa007c00f2d161e12007c00f0e7a005c018811b063100c6033802b002e202c46f400f802e00c490f833f05da1cf4987800e8063014417680650062151418d403180ca014401882ed06360ddc2d8875f05da1cf49d5853d1c410196033802b11bd014601883770056007c032875f00a2510439e81d10b621ef47bb96a480a307a431f803106ee01943ae833d06721d7c033801f002e0b64028803106ee01943af85b10a8255b2028c02b003e0454028406585da1cf4037863d0e6a01bc00f80a70212019c018806506ee02840158e27098d029e032806f0c7e18f417682a306b102860f3863d05da108c05083592a0202ec68887fc8143079c176873d02120dca037c73d00ce00ac037938301da237a037c73d05da4eac987811e80cb0bb439e806527560194015806f01d207b2037c06500de0bb439e81e31eda3d72037c027304e3c0c0f6406585da019432494b880cb18f40159795040e19ac31f806500f201ec05e80172775019631e802b00620ddc0338b2f098d00c6033802b004241ba015c06f005601941fb801f014e02840848030814301941fb801f05da5664050802b00de02c40898455014e1cf41ac83530cc2258c09381e531de4eaa093c3f709261152058c0a707ee5664176873d2011029e1fb80a12b320bb400f873d004a029c0e496df2c6a02dc64d835906a619841bb970f203210bc249988b0162538a053c0a107ee5664176801f014e044e0648c9b08a226f2053c3f70e7a54bc01282ed08aa186c85a851c80df01941fb959905da1cf4037919d024e15e46f6406f8e5e019405083f72b320bb400f873d00de0724b6f9635024e326c3cc861b2e1a60ac1bb891b288101be397802b00ca0fdcacc82ed003e1cf409b811308aa01bc0848e1680df15c4032802b026e044c1fb84550c360bb439e872f0f32019cacc801f00de04aca52861b0e5e029c5ed81351fa6620a09ad77d17d104ae176873d2755044e1fb91e68057019403380a107ee5664176801f0e7a009c01581130c4e072c78281c5039e115c22a93ab28a2032405b80c71936029c3ff82d706ae0ddc0be89691481049e0e480c70279044e01383f705da044c22a8453034204aa089c027016e031c27a852912621b0c9c240a1814218ac0938251071502864b883f70e7a044cc1d813510f654bc80c81c901424e1a09ad83b07ee188c30e81ab0a3a627ca95412b8056597c0c2842e824f25c41fb82ed0e7a115422982f7040a145c2bc960d085e0ddc12b8784823f3db4216411392e200c2032c113005e00b4176802908021cf48b084030a4e116405b806529564fdc3ac833708f216c2089c12702260bb439e811f016e115422985650ad24ff400f837704f6510208fc11f003e042409583c909fa0f1c0898377003e1cf43c287112c6644ac3bf412b824e007c08f8c9b08a61154176873d0c46361a08fc067066e047c22980c702260ddcacc873d0b6204ac48989210fc104ae0898377023e16c422980bd08ae5664176873d06b21e641028d10823f566417681270ae215941ac811f0e7a115406484a6824f019c19b411f85da1cf42b88d870cc2628a08ec57d0ae2183a08ac4290089044e033811280df0bb439e946700de0d42089c021230d03e620981db002a049c38d871d0c6e57a429b40f5ab9604aa075c55f1f9503360ed80cc819f1e2c58740c58f1a2c3a04dc5af0025024e2d5801280df15e43cc406997720084638835f186d01861e0815500d2060cbf894f1073d0116590984131ca2b240228033002e2c4c03780ef007e018402c8101256e20dc466881f00e21b9c53840718d7e408458c90230dd622ba037c0171626011401981db14b1018635f804500662a8c69e8b19313a03bc1c0811e80b719f4afb404596426314590804516321e2c69e8b1c808b2c8407a864b008a5fcc3c58b1d00b638d416880cf0a75016e0378b1300e20114bf98aa3164203d433e878b163a040417587490e7a29c402d81d915f24a6c28894890bae2c32022c06f162603d433e809315d62c8449f81d32936233c46888831046016c57c8413013629c403087db0f1628f40228b1d2c0a099424f823f13a1026e0378b1301262bac07a867d03a6526c02d8af90826233c44d861916421d2403881010f162c745e88b0d288e1444bcd86d311aa042cbfa8aa281272c84666984080e70bb41ba875f104a403a038d843199a01bc58980f500e229c40ec805b15f22bac209984305de2c843c68ac900c2026c022908106ea2a8c69e8b19022a07e47898bab1e4901c6c218b210f1a1b9c564406f802e610a030cb210e7a178ca44984080b72c843c68bbb1591014602d8061018601442378e852abd01ae268902f030e03e4127404980921e44062806b01d6044c049804900de01c435f811d0abe021c0108789136648644c797f306ea5fd40399514818b044c024806b018a074c03580490f125fcc08e898f03b601243c489768247076c52b4113802e03aa049c0eb022601ac024806f00e2048c0108789131e25dc00b809303b6486404389b28247005c02480c500d504760758017012503ae024878901d5044e02487891f4e03ae3c78a188127024c02440c58abe024e3c48a0a80e701bc03885e31fba5674989904680d701243c489ca8093) (ReplayFast.packedGroup 6 0x1a2c35884d30056122c6d340258036004439c8737187634c46d48dcd1b3608743838a568037004439c87370ef21cf40128c3b2a1a34c46d4801b1b2209f411389b90271006e00887390ef21cf40df801a804b00c401c80250e721cf40f9806e807300e401887390e7a199c6988dcd1baa1c0452b82271a563642012c0311a6200c46e380390062192c00887791b9a635c06184971a760a0c6c88d2d006e00946e59333261900e601880111b5100c639c873d1a5600e400880311a4e35fc1178a568073004401887031b4900c6325803100721bfc3828dcf0cce370c23880c3092e34ec11a801131a21ce439b87790e7a362c01b94391b9234b46a2828304ba202409c4039806208d452b40319a5e1c1452b82291a76348a015c7390e6e1cec61d8bbf1762112462340278e461de421482ab1fc5009611397ca803b0044112821f1a4d006e7fe81f28023007400d80110e721cdc34886eb0cbd0076008801d1411006e00e80110e721cdc00d86911411006e008801b0e461de46cf9616803b006c008801d23c61dec3bc802500221ce439d8433004d007600880c300361cdc39d801d1b8e11bc402401d8e760044061801b0e6e1214238801c804f0044061801b0e6e1cec68085b11b7e11f46e84025b15e134a00ec5b11b8900460158727215a02ec05c80af00ea009403c802700ee006c39d873d286a5df4831831f003a0f8cc5491f9027a04846ac8d4f1a42352c008814b1a99007603c802700ea50d439390ad2efa418c010801d1b6d00ae01c808d00561cdc39e803f0e721c8c3bc803b1b6e5de40658031011619fa01dc039011a00ac39b873d007e117400d87210e4e0e141c083e3085201246bc88f511f220cc406803b06b2014499180e300620bea01dc7370e7a0e141f18db907020c7c00d8739067604f46cd91f3052a47e46c88d3101ae4faa01cc73b011a1cdc39e845d0ef61de401d803907020f8c21480491af223e4406804b024a171402881a70c21014639b873d07020c7c01f82af0e421c9c6b483592b5207d411e80ee80971cdc39e8381009223e440688f5106610a46bc831f00760f8c01f82af0ef61c84393873b00c2012cb3a819f1ad20d640fa80ef01c656a411e404b8e6e1cf41c08429007600fc39c806523e6054c644806e80731cdc39e803f1b6e0f9c21481a92a6a00e2018c77b088e4ac4b0b402b8e6e02cc05b8031059e00ac022873d0e72014439b873d007e36446c0803d88520e02018c7370e7a00fc39c83851b6e01140778693162a1e34561401b81d2006a015c7390e7a251c77e81f2803700f4390801b00561dec391811d0ce1006e01e801b006200ac390872706aa0f8cc51403d803607d418f803107ae154c1578737007a0f8c19d804b1b7235e46b4818f008a03bc0978049250e23e43fa880d10da08f2025c01b0e6e045201ec01b0e6e04546db40398ef61ce439b873b0ef21cf40928090803700c400d873901d6023200dc7370e7a0e0439c873d003607cc39b80a080631cf439b9659006200f400d877b2d9600e201ec03b0e7a1cdc1bf96590e7207cc6c083cf00ba5b5402a83ad1b5500ee7fc82a480631c8439387370e7a00c414f829d007500c6058802100561ce439b873d000a3d0ca6782550062008432585530e6e1cec39e845d08920e1450a8d371aea36cc6d784e3127a11046b38865026e1ecc09090371a5100e639b87390e7a00c632f98c88057029c39c8737187603b40748db71af20f8c6dc818f0e6e00e458c80a70e461de40818255059200ac06391c3014a0a9c6ea950d1c9e028c6cd8d491b22012c32a803d01a2371c1ff80310dae1b7c68f40318532031c2a987d7006212dc46184b50b66181c4818dd2805703b401c8103059209540748db71af20f8c6dc818f014e01ec3bd87230e4e1de477e84df014a5124060950d1c9e028c6cd8d492a8e36440258295007a03440b4802b1ae21ecc0b9808282071ce439b873d066503b607480a70e721cdc39e8c3b319103a639b873d007d00e6053803929c9028e39c873d04d207ca01cc739014e3f2c39180a70ef25de405285530cf200e46ea86f909fa13e46e684df1b8e372c1fa80a310ca21d425184bb1c9e3522051cdc72fb611748e498d680731cec053873719ee00e433c8743014662ac5a040a3814623d402487c10775028e33c87790e465de405280a304d236443c787370e7a048ca9640a3919219e401c87370e7a03a4a9688d9014503a639c873d0daa01544fa40398e6e1cf401080390abe1b54612407b8e461de403c807b0d7502f609c8d508123024409840b180361ce439e81f3001634d2053c737008a006c053873d0e7207cc2148d9100361ce439e8050814f1cdc39e803f0e7207cc1c080a19b02014409c408d8e6e0112039c7390e7a01be0058d9080cb47cc0ab40598f1a2b02028c78900a90126bc3911f0dce005c0288049085200843c480590b3e168c007841b00aa07cc81a80652a6a17ec3008603020651747868e31011a0582032c125138e3e4a02cc051002e1d7cb75836b017e0164039851717b50166010841a80a3043c02c8021085201443c4876b0e8a12ac618811703b62eda02cc0210852014400b8789021e1dac39f874517fe01640888c3105da0dd497f87db2eb501660ee811680a3005cbc2404980b25e1a018c0490f8d)))) (q (q (ReplayFast.packedGroup 6 0x10620680c2805f00bc0208017163d01062d780c30b4a2c5407780cd160d00be2d780c3005e1034576402f802a16bc06185a50b56163c0778aed160e1a6c280966522ee22640ca8881098a01f4017810b2842271a017c0fb2a762c540e981d7175e29ca014c0290c2217843be95350b4a16ac22e8015230e01fc2a18125008200bc201864101e60182017c07f005218443be802f0b4a117422b8c5b08a5018609280412a86331c0f79611006500be3b68015230d00a62d285ab08ba182c00a918700fe150c3b694ad312a4e3427d8401005e00a40028081011600ec3628088805311742d28015230e150c2d5807f271a00cc014802f0806100427d9895295a10d43b685eb0b1e565c03080ef02020234038822d00da2bec04881ef162a076c34a8411219d0246ada84f303d501b61d48abf157a1d2c208806d158501c619781a900e21822046c45d00fe4e34af88041005a100427d89c722523a541d48609035208b2045c2ef23b657c4b7a8180811302240f59662811307cc09280412a86331c005869521b6395c23b90ce8083022448680411c1102260568e0e800b00141044083800a0e52040c005078501ee002868680f300144a94077800a200203ac0051a3501ce0028cca80e300141a3406f800a2442035c0050f7901a6002988e80cb00141f04061800a3d5202fc00527ed016600291e480af1e4c58f4053870216da028c0890585012e2ed8010807b1e4401e403f8de6030a01ed86b0abe5e1201dc0050efd00ae002806b07c100960029706803300548ab82251d1500460028011018a00640678ccb1955004600280250022004c01d801f003200ac06185a50b562a6c0198af101de2bf4b32889d1076586cb838a68804b0094571402b8022565c015403b80225b1c00c4039800a449a01bc75501ba5b3a01ac681018500c600297ee8047003c0114025800a5fbc00cc0190055007620880c280330064008c0110089006e00291b48033565c067801b004a0064685808f1a090066012801d003600640088d07003631c4172800516a633c408686e71802077418488371072233444d80270f7a3372013c41320f614da00cc011004a007400d8d071eee006c6388019180207740348bb92c1e20dc466881f03ba01c2012c01b0022009a00ec0190036004461b401b803200cc06780130b4a16ac04d80c30b1e006c6348b4f19da33fc1728015002e41dc2088cfc8037033c009809b0b1e006c51a8a9b16160b9400b8eaf16120774078401b802616ac5784019803a00c401a801b00320dec00985ad21021cb4b474019806200d4b5e801d161e006401b801b006a00c40128015018a31446548be52cf607e44cb8133086a015c2d7849a806f5a2c01a401b806a00c42d78013003600dc01a80310b4e16bc165861323f2257a01bc0352d7a00c201ac011177200d4157803718020ae49a78d0a806f004458796c5002203143738cac806b00440628cad006a1b9c686403580222d4c00e8d0700622c3c600878b1a162ee40ec821b129a34f466e8cf116320204209892a8063007c015c059161d009e00b8d0a803b004458780172d8a007400b899b00350096587878d1719007600b801f00372c3c06296b680331e3465340118f122c3a002c0050e721de439e801103e650a40e0827e8023004408580190e6e1cec39e8ec7000a4954a104011800a1dec39d873d020a1de4008801b0506006439c87370e7a02f200cc73b0e7a00643c48025138d006600c877b0ef2009400e85c50e6e1cf401e40258e7600143bd873d0139006e92a8004803303a439c873b1b6600640618db708ea11a46d6931f1b5d00666db845d002236846d980e10036001439c87370e0a629c24784911b5e36b427183b90a1200044458019252a3604413862f0c96009c68a40058036001200ec73b0e7a049200dc0112021001600d80110e721cdc012864b000a007452b802b1a4e36746ca98d1252649b43d280310d2e36a2018c0110e721cec39e935500be35fc01a91f302423552015c737003a295c00280250c96006c00887390ef21cf401881f323e609547fe81b70056634401c8d99051262ec956926d10521e9416083d7006e1a5c6e640398022634439e87790e7207cc7fe81b704aa47cc52b864b0ef61cec382910300720f5c01d805f006a04842e2403b8f4a1eb4936882d31760b041438d928073440c39b873d0ef2004439c81f31ffa06dc8f9864b2cb200dc3d2926d31760e1400040378e761cf402f8035024234a2015c01d0072295a00ec01b003a00dc015401d8022006c6ca801d1b5100de11a821d1b3500ae692801d1a61001600281c128510016012864b0036004439c87230e421cdc39d802b14ae00c46d28d271afe365401b81b90ce200146d482550cbe1a5c6da81e1088a1e94317926d1b4607fc24580ab0862369c25b856e8063006c0158a57006200e669787051a6100c600d802b14ae00c46cc87051b3500c60128737003600ac52b8031006e192c39c98bd24da1e9498d845d0d2e635c6e68797317d00c66c587051b2100ae01580311a4608746bd4031844e014a015c0111a4e35fc10b8d94800b0094325801b00221ce439187210e6e19b4338896914ae01cc34b80050e0a34bc6cc8d8b31a20804c5e40058e6e1ce432f8a570e7a0014008877b0ef235fc09c80e70836) (q (ReplayFast.packedGroup 6 0x7cc049800b024a000c7c94025801200b400281f30126002c092837900260d6c04b802500ba49044ba802b1f2628a4aa18095144900ae0048051000a00b4049800b024a03bc1bc806d005608d49618f8680bb00b4049800b024a03bc7c6806d219d01460168093001604940778dfb00da395a012c009001600141bc835b012e004c2c7802d00ba00bc76a8b22801700240018051004a026c009800529ba03bc006837906b6025c2c7800b154229bc58f8b0305ca0c140eb874d0a1e20ec04f871f0816010400e861715d263c4588400b8012001404d8067004a000ca6e80ef06f200b404980172d1a10cc0f9800b004e3e348678e4d2be2020c04482250b26394c850405180ca1afc01dc00d01262bda006c00d01264682017c097005a024c028400d8012004c04b802d0f1600bc00d80030f1629cc004800501de1e2c009835b012e163c0eb830b1072226c299850f29ba2c1a003c009000a0de4049800d001200141bc800700250016004809b0012499c00487710eae001401680930006005409280108053317c07c8c72800b00141f6802905c200b404985f8800b00941f383ed053e02649158005012600a404e843307da0264b2383e720e200b400a803b0122114caf89420813b002404c83e707da00a40029071005a004c04e8c332841027600487d30ee100a6004809b00510266004968d0012005400b8093000a10cc933801307da4724a9a94ad007500a6004802d005257aa04bc02d0065024600485a50025022e70080911f59020e01680932cfd01de84d800880eb15cc015c12d005501b6036807f16b2005caa1406980a65b7c745805322ae022c8a9401f803e003c1e64061a4ce0022000c0090eee000402fc02d0042003c0e34001800200b606f8008800300240108001079a1ddc0074001804200b4000923323f203540774021ad160022000c02d01de002400a9133006e572c0108000805b58740044019a9ba0022007c0ef00ce002400a800f00be1d5c2a1875501fa00b4029801880bf002402f806101b65dc2030c00906261dc202fc00901ee47a2016c00901ee002484d800905de0c54bb8801f001e04644b8805f0eaa116422b96df0192031c01688e52916026413898792a29017e02f807700de58d4063906d20ad01668e5800880ab3c1c004404d907e013201dc0470075014e029808901423a32029c0a71d1d011e0238e8901224532023c0a3011a3a2a022c015061500ee8a78e8d013a454a013c045102500467d880111f565b7c7d680a11f5d004603d8fae8007000c002c09b0011000e00286e7000a005c001809300d610cc00f81f30016331caa1807f008a433a002c093003e23f4001d5350216178c0c094210076000c05a80b701ca0fa41f680090b4a0de40234003821601cc00880092842178c001809b003e178c01d80670b4a54946ff802528420f8c1bc876d00ca009c0838bd300d20aa403a872f000a575a013c1f30d9a025a008c10b00e600ec2f1818103460094a9283e707d20abcb2382db053a0a8403280530eda026c2d296bf1ffe4feca568027002203bc02a806100b200d40368b1680c318ec0f9405980b23c1400540599406436c04890d480ab01cc08594211c9e1af2029c09300e600941f482db0216178c0c081a32c8e0194150829d2842393c01d83e712ba549477f80550b464fec00880530e521af2029c10b0302068c1f4964727f600442e38e4f00c2014c35e8731063618ec02c808280c30d6439886bc80ab25740d183830b6215ac02a835905f2018201dc0130011000e1f6803b01ca09dc00140938126002201ac0350102295a054c78d1635029e048915c814b16c42c687708147117c06140a188d2030a04ec4650185024623580c2811f11bc061408d88ee030a045c4830185022623880c2810f11ec06140818d12030a03fc695018501ee23a80c280f3118c061407188fa030a036c69b018501862d992288023172400840558bf60042026c0151add012600a87a2808b18b4328403d80fe030a015cdfb044a3e12013c15b0021002600480448043087c8a540098f12002400b950480131e2458a8009004e00840154027804e0c7400440278012009c015c025011d009e01e804911ea23242148027001200ac26a81d3004a02fa015c02b004e0eea01ed041005700ac3b18ca10852012447a88c9007a074c01584d50f22009c888403d8012009c01c80be8057009c0ab804911ea20cc0e9802b007a1e240438c44807b002416883de8057074c00484ab0012009c214804911ea5ecc20988331192021c38b949b19164adc6134027803600263c4802b0abe012447a8833004218b4004808717c6009c02a92b717b1009e013802b00121afc2af804911ea2324214862d2fe6074c4ca86eb2936302a004c0270056157c31680092fe65a8c0f69313038a1afc10d807901a50026015855f0852008402488f511b2009c40d88c90c5a07cc02a841b0012526c31c8c3f08165a74b2e9022804f303c015855f0852008402488f511b22254464862d0ec61e243c7952d14365fccbfa8a5703a65a8c08590211a3a086c03d8ce90152009c67c402b997600ac35f8ff7007a10a4010804d2be6236464e403d8c5a00f2026c62d11ea012401e402b811e012447a88c90f2232ec69e878906d900a600980c30efa024c015804d0051) (ReplayFast.packedGroup 5 0x11e33e86190091010e000808680830014000c055129a0002003c77d000d00b688495dd2b96010a011c78d0daa014c3698ed88003008c0004015802a03fa014c0152a75007e00a83028037008400f4013805a0002008c015004201040328029012a0cd2006c017010900060068059010601dc00d80a5002a016400d8001008e00444e380330f1a0242008c0590106019c00080590036011c09280111f5201dc041809308b2022c00940118002016400d8047024a01dc0418057002a004202bc9c714520eb40488032808f01640418067002a011c02c801b00ee020c0528068808f004c02c8015003601dc0418047014a52b4a9a402380f6008c04b403780ae0142004c0dd0011000e0018037001102660788008812f000c256409580060d12049c0030db502460019128811f000c0e3408d80060f3a044c0030c09021e0018c9e810b000cb7f40838b5e002203dc757001101e63aa800880eb000c59f407180062af2036c003167901ae0018b8880cb000c593406380062aea030c003158501760018a2a80a7000c563405180062b2a020c00316d500ee0018ac4806b000c658402f80062a42016c00306f900ae0018b908053000c5c140278012169c4af4025ad7a0022009c01500121ddc009915b004a454c04780671d19009600480250026009c74695130379009e00480250026456c043914f2a265b7a012c0090eea004e03080252a6a52b400940258012018484d8027229e006c0128faf00020214b6f9152804f006c0128faf000223f4004909b003600947d78001002e499c01380852c2a52b48a940258036002400095f124ce0024009909b08ad006e2d580088027454c0338052801b5244004400ba6b20022003d6bb0011001603180038012026c00180050dce00ea002c0030dce006c29e8009000a006c00980030d9e019c012802d0126002c0068b59024a03bc1bc835b012e163c00380f500ea074c427804118be338c01a8f3480370024012800d000a0d6c04b80130b1e006c01482e520ee010400e8cde805300240168093001600340028b5901de0de401480968037006c00140258016003451d4003801600340018017004a00ec51d800901de0034002837906b6025c009858f20ee213c17281d717bd0096016809300160034001801716b20494012808d00e23f22012c009005a024c005800d000a000c00b8b59004a04941bc94dd00ce0144707922f01b201e422b8e04804b102c001801701de003404b809303a6075cc3b8bfb00822fca001c0ef001a025c012800303b600bc0eb8041180a01ac0944003804a00b40f9809300160494077800300da01ec7c74003805a))) (q (ReplayFast.packedGroup 4 0xc00780212b66040451f8aa5056e211c539814700962702002c023008d0006054800d0086005c0778003001e008400c878d0022004c00280010099003605480850006003c010808f002e0054001801b01de0204006801d22cd003604080030036019c010800d03f200b2006c00300422a72001c00d010a01cc0014001800200fa00cc001011100560008432802700046334011800233ca002c0011919000e00080110066000c0098005021a007404280150016163c01481dd0131005600f80a8802726d40014011809e000e00880350006004c018800280270054041836a802334f404240038006007c012803a8007021400f80030b1e002c01d4003800210cc01a8071003a00cc0398011000601ac009806c802300040198071011a02440144003806a1b2c008801500f2000c00c870b05ea2624378806f007900560008071003a007c019802b00ea004e03f80148023000401a80710066024400980f9002100d6042801f1a7a00d200fc01f006e021400b8b14806f1e340068061003f010400f8033008a03bc08595cd009229cc01c80368093014433e86190f8a01f4a10401f806603bc02480310f1a076c02d88d11076007c38e88cf1136018c20986a50a6101260198045021a1e3402e4045806603bc02d803301de076c468883b0089) (q (ReplayFast.packedGroup 1 0x40428003001e008400b8009001a03bc030803b02020144002802e801b017c001400180020026004800280030004054808501de005c3c68b150d92) (ReplayFast.packedGroup 0 0x21400080070e2647e400080830002002c01386128003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40911 : (runProg 6 (evenMask 217) (s40911,get4 s40911 0) p40911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h66 h76 h80 h84 h94 h104 h112 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,Z7265,(R u1 Z3 1)⟩,⟨Z942,Z4676,Z942,Z942⟩,⟨(R u65 Z1700 65),Z5290,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2432 112),Z6738,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z267,Z3675,(R (R Z7463 u80 80) u104 104),Z267⟩,⟨(R Z1127 u94 94),(R (R Z4790 u12 12) u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1836,Z5509,Z1836,Z1836⟩,⟨Z2672,Z6832,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z427 65),Z3868,Z7596,(R u65 Z427 65)⟩,⟨Z1288,(R (R Z4871 u12 12) u76 76),Z1288,Z1288⟩,⟨Z2042,Z5794,Z2042,Z2042⟩,⟨Z2888,(R Z6933 u80 80),Z2888,Z2888⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4251 u127 127),(R Z7815 u116 116),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5101 u84 84) u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2235,Z6362,Z2235,Z2235⟩,⟨(R u64 Z3219 64),(R (R Z7077 u80 80) u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3533,(R Z7295 u80 80),(R u65 Z26 65)⟩,⟨Z978,(R Z4732 u127 127),Z978,Z978⟩,⟨Z1744,Z5349,Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z6761,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3722,Z7494,(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),(R (R Z4810 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1893,Z5615,Z1893,Z1893⟩,⟨Z2691,Z6859,Z2691,Z2691⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R (R Z4002 u12 12) u76 76),(R Z7628 u116 116),(R (R Z490 u66 66) u76 76)⟩,⟨Z1346,(R (R (R Z4903 u12 12) u76 76) u127 127),Z1346,Z1346⟩,⟨(R u121 Z2123 121),Z5958,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2949 121),Z6960,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4363,(R Z7851 u116 116),(R u71 Z745 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5133 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2271,Z6494,Z2271,Z2271⟩,⟨Z3337,Z7120,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,Z7325,(R u1 Z44 1)⟩,⟨Z1044,(R (R (R Z4751 u12 12) u76 76) u84 84),Z1044,Z1044⟩,⟨Z1790,Z5415,Z1790,Z1790⟩,⟨(R Z2607 u116 116),(R (R Z6791 u80 80) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3756,Z7532,(R u71 Z328 71)⟩,⟨Z1203,(R (R Z4830 u12 12) u76 76),Z1203,Z1203⟩,⟨(R (R Z1948 u46 46) u54 54),Z5661,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6885,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4046 u12 12) u76 76) u127 127),(R Z7716 u116 116),(R Z544 u76 76)⟩,⟨Z1378,Z4988,Z1378,Z1378⟩,⟨Z2173,Z6070,Z2173,Z2173⟩,⟨(R u57 Z3019 57),Z7003,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4450,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1582,(R (R Z5182 u84 84) u127 127),Z1582,Z1582⟩,⟨Z2325,(R Z6622 u116 116),Z2325,Z2325⟩,⟨Z3385,(R Z7153 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3641,(R Z7393 u116 116),(R Z166 u12 12)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4770 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1820,Z5462,Z1820,Z1820⟩,⟨Z2655,Z6809,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z344 7),Z3822,Z7568,(R u7 Z344 7)⟩,⟨(R Z1234 u84 84),(R (R Z4850 u12 12) u76 76),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5742 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2843,Z6901,Z2843,Z2843⟩⟩,⟨⟨Z641,(R Z4144 u84 84),(R Z7766 u116 116),Z641⟩,⟨Z1398,(R Z5067 u84 84),Z1398,Z1398⟩,⟨Z2213,Z6158,Z2213,Z2213⟩,⟨(R Z3069 u127 127),(R Z7051 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z887,Z4494,Z887,Z887⟩,⟨(R u64 Z1626 64),(R Z5221 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6719,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3443,Z7203,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3506,(R Z7273 u104 104),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),Z4688,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1706,(R Z5302 u127 127),Z1706,Z1706⟩,⟨(R Z2453 u127 127),(R Z6743 u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z271,Z3690,(R Z7468 u80 80),Z271⟩,⟨(R u7 Z1135 7),(R (R Z4796 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1842,(R Z5531 u127 127),Z1842,Z1842⟩,⟨Z2676,Z6840,Z2676,Z2676⟩⟩,⟨⟨Z436,(R (R Z3974 u12 12) u76 76),(R Z7603 u116 116),Z436⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z4877 u12 12) u76 76),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2055 u48 48),(R Z5827 u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2908,(R Z6937 u80 80),Z2908,Z2908⟩⟩,⟨⟨Z705,Z4264,(R Z7823 u104 104),Z705⟩,⟨Z1461,(R Z5116 u84 84),Z1461,Z1461⟩,⟨Z2239,Z6378,Z2239,Z2239⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7085,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R (R Z7302 u80 80) u104 104),(R u65 Z30 65)⟩,⟨Z983,(R (R Z4736 u12 12) u76 76),Z983,Z983⟩,⟨Z1755,Z5371,Z1755,Z1755⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6766,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3729,Z7500,(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R (R Z4814 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1899,Z5627,Z1899,Z1899⟩,⟨(R u117 Z2752 117),Z6865,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4011 u12 12) u76 76),(R Z7641 u116 116),(R Z514 u12 12)⟩,⟨Z1361,(R Z4915 u84 84),Z1361,Z1361⟩,⟨Z2131,Z5990,Z2131,Z2131⟩,⟨(R u121 Z2955 121),Z6973,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4392,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1557,(R Z5138 u84 84),Z1557,Z1557⟩,⟨(R u112 Z2279 112),(R Z6526 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3353,Z7128,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3595,Z7337,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1053 117),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1799,Z5421,Z1799,Z1799⟩,⟨(R Z2612 u116 116),Z6796,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3776,Z7539,(R u71 Z332 71)⟩,⟨Z1210,(R (R Z4836 u12 12) u76 76),Z1210,Z1210⟩,⟨Z1957,Z5693,Z1957,Z1957⟩,⟨(R u126 Z2812 126),Z6889,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z615,Z4064,Z7737,Z615⟩,⟨Z1385,(R Z5001 u127 127),Z1385,Z1385⟩,⟨Z2183,(R Z6094 u116 116),Z2183,Z2183⟩,⟨(R u57 Z3029 57),Z7012,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4466 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1591,(R Z5190 u84 84),Z1591,Z1591⟩,⟨Z2336,(R Z6654 u104 104),Z2336,Z2336⟩,⟨Z3412,(R (R Z7165 u104 104) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),Z3647,(R (R Z7418 u80 80) u104 104),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨Z1103,(R (R Z4776 u12 12) u76 76),Z1103,Z1103⟩,⟨Z1824,Z5473,Z1824,Z1824⟩,⟨Z2659,Z6814,Z2659,Z2659⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z3830,(R Z7576 u116 116),(R (R Z386 u80 80) u104 104)⟩,⟨(R u57 Z1244 57),(R (R Z4856 u12 12) u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1990 7),(R Z5751 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2851 u53 53),(R Z6912 u104 104),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z649,(R Z4168 u84 84),(R Z7777 u104 104),Z649⟩,⟨Z1405,(R Z5073 u84 84),Z1405,Z1405⟩,⟨Z2220,(R Z6226 u116 116),Z2220,Z2220⟩,⟨Z3091,Z7058,Z3091,Z3091⟩⟩,⟨⟨Z908,Z4508,Z908,Z908⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5245,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2394 126),Z6723,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3449,Z7218,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3517,(R Z7281 u116 116),(R u1 Z13 1)⟩,⟨Z969,(R Z4708 u127 127),Z969,Z969⟩,⟨Z1726,(R Z5312 u127 127),Z1726,Z1726⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),Z6748,(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩⟩,⟨⟨Z293,Z3696,(R (R Z7477 u80 80) u116 116),Z293⟩,⟨(R u7 Z1143 7),(R (R Z4800 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1859,(R Z5586 u127 127),Z1859,Z1859⟩,⟨Z2680,Z6848,Z2680,Z2680⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z3980 u12 12) u76 76) u84 84),Z7609,(R Z462 u12 12)⟩,⟨Z1322,(R (R Z4891 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u57 Z2089 57),Z5855,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z6944 u80 80) u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4312 u127 127),(R Z7830 u116 116),(R u7 Z714 7)⟩,⟨(R Z1473 u61 61),(R Z5122 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2244,(R Z6394 u116 116),Z2244,Z2244⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7092,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3563,Z7308,(R (R u65 Z34 65) u66 66)⟩,⟨Z987,(R (R Z4741 u12 12) u76 76),Z987,Z987⟩,⟨(R Z1763 u66 66),(R Z5389 u127 127),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6772,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z3737,Z7512,(R u71 Z319 71)⟩,⟨Z1184,(R (R Z4821 u12 12) u76 76),Z1184,Z1184⟩,⟨(R u117 Z1911 117),Z5638,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2761 117),(R Z6872 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z519,(R (R Z4027 u12 12) u76 76),(R Z7683 u116 116),Z519⟩,⟨Z1369,Z4931,Z1369,Z1369⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6022 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z6984,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z782 u48 48),Z4415,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1564,(R Z5151 u84 84),Z1564,Z1564⟩,⟨(R Z2292 u76 76),Z6546,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3372,(R Z7135 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3611,Z7367,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1067 117),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1808,Z5435,Z1808,Z1808⟩,⟨Z2623,Z6800,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z336 7),Z3783,(R Z7547 u104 104),(R u7 Z336 7)⟩,⟨Z1223,(R (R Z4840 u12 12) u76 76),Z1223,Z1223⟩,⟨Z1969,(R Z5701 u127 127),Z1969,Z1969⟩,⟨(R u126 Z2818 126),Z6893,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z625,(R Z4124 u84 84),(R Z7746 u116 116),Z625⟩,⟨Z1389,Z5027,Z1389,Z1389⟩,⟨Z2188,Z6114,Z2188,Z2188⟩,⟨(R u57 Z3033 57),Z7026,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z859,Z4474,Z859,Z859⟩,⟨(R Z1603 u127 127),Z5195,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2345 u125 125),(R Z6694 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3420,Z7174,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3656,(R (R Z7439 u80 80) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1109,(R (R Z4782 u12 12) u76 76),Z1109,Z1109⟩,⟨Z1828,Z5486,Z1828,Z1828⟩,⟨(R Z2663 u116 116),Z6818,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z395 1),Z3841,Z7588,(R u1 Z395 1)⟩,⟨(R u121 Z1270 121),(R (R Z4860 u12 12) u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1996 7),Z5766,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2857,Z6920,Z2857,Z2857⟩⟩,⟨⟨Z653,(R Z4180 u84 84),(R Z7794 u116 116),Z653⟩,⟨(R Z1415 u12 12),(R Z5082 u84 84),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2224,(R Z6286 u116 116),Z2224,Z2224⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7063 u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z915 u66 66),Z4543,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u1 Z1663 1),Z5262,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2422 u48 48),Z6728,(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3469,Z7241,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3527,(R Z7290 u116 116),(R u1 Z17 1)⟩,⟨Z974,(R Z4727 u127 127),Z974,Z974⟩,⟨Z1738,Z5324,Z1738,Z1738⟩,⟨(R u57 Z2509 57),Z6756,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z297,Z3712,(R (R Z7488 u80 80) u116 116),Z297⟩,⟨(R u7 Z1149 7),(R (R Z4804 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1868 u116 116),(R Z5597 u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2684,(R Z6854 u116 116),Z2684,Z2684⟩⟩,⟨⟨Z476,(R (R Z3992 u12 12) u76 76),Z7615,Z476⟩,⟨Z1338,(R (R Z4896 u12 12) u76 76),Z1338,Z1338⟩,⟨(R u121 Z2115 121),(R Z5862 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2945 57),Z6950,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4340,(R Z7838 u116 116),(R u7 Z722 7)⟩,⟨Z1490,(R Z5127 u84 84),Z1490,Z1490⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6430 u104 104),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3322,Z7097,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3569,(R Z7318 u116 116),(R u1 Z39 1)⟩,⟨Z992,(R (R Z4746 u12 12) u76 76),Z992,Z992⟩,⟨Z1782,Z5405,Z1782,Z1782⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6780 u80 80),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),Z3752,Z7518,(R u71 Z324 71)⟩,⟨Z1195,(R (R Z4826 u12 12) u76 76),Z1195,Z1195⟩,⟨Z1925,Z5650,Z1925,Z1925⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6879 u116 116),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z538,(R (R Z4032 u12 12) u76 76),(R Z7703 u116 116),Z538⟩,⟨Z1374,(R Z4978 u127 127),Z1374,Z1374⟩,⟨(R (R Z2162 u46 46) u58 58),Z6046,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6991,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4427,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1578,(R Z5170 u84 84),Z1578,Z1578⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6594 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3378,Z7145,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z160,Z3632,(R Z7375 u116 116),Z160⟩,⟨Z1079,(R (R (R Z4766 u12 12) u76 76) u84 84),Z1079,Z1079⟩,⟨Z1816,Z5443,Z1816,Z1816⟩,⟨Z2635,Z6805,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z340 7),Z3792,(R Z7558 u104 104),(R u7 Z340 7)⟩,⟨(R Z1230 u84 84),(R (R Z4846 u12 12) u76 76),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z1974 u104 104),(R Z5716 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2832,Z6897,Z2832,Z2832⟩⟩,⟨⟨Z631,(R Z4136 u84 84),Z7753,Z631⟩,⟨Z1393,(R Z5056 u127 127),Z1393,Z1393⟩,⟨Z2198,Z6134,Z2198,Z2198⟩,⟨(R u121 Z3048 121),(R Z7036 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z877,Z4482,Z877,Z877⟩,⟨Z1611,(R Z5207 u127 127),Z1611,Z1611⟩,⟨(R u126 Z2380 126),Z6714,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,(R Z7186 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3666,(R (R Z7456 u80 80) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R (R Z4786 u12 12) u76 76),Z1121,Z1121⟩,⟨Z1832,(R Z5502 u127 127),Z1832,Z1832⟩,⟨Z2668,Z6823,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z418 65),Z3862,(R Z7592 u104 104),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R (R Z4866 u12 12) u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2019 71),(R Z5787 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2876 u127 127),Z6925,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4188 u84 84) u127 127),(R Z7801 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨Z1427,(R Z5088 u84 84),Z1427,Z1427⟩,⟨Z2230,(R (R Z6342 u80 80) u116 116),Z2230,Z2230⟩,⟨(R u126 Z3204 126),(R Z7072 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z926,Z4592,Z926,Z926⟩,⟨(R u65 Z1692 65),Z5271,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2427,(R Z6733 u80 80),Z2427,Z2427⟩,⟨Z3475,Z7258,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z7266,(R u1 Z4 1)⟩,⟨Z943,Z4683,Z943,Z943⟩,⟨(R u65 Z1701 65),(R Z5291 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u112 Z2434 112),Z6740,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z268,Z3677,(R Z7464 u80 80),Z268⟩,⟨(R Z1128 u94 94),(R (R Z4791 u12 12) u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1837,Z5511,Z1837,Z1837⟩,⟨Z2673,Z6835,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z428 65),Z3875,Z7598,(R u65 Z428 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z4873 u12 12) u76 76),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2052 u48 48),(R Z5806 u127 127),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u64 Z2895 64),(R Z6934 u80 80),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4252 u127 127),(R Z7818 u104 104),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5102 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2236,Z6366,Z2236,Z2236⟩,⟨(R u64 Z3220 64),(R (R Z7080 u80 80) u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3534,(R Z7297 u80 80),(R u65 Z27 65)⟩,⟨Z979,(R (R (R Z4733 u12 12) u76 76) u84 84),Z979,Z979⟩,⟨Z1746,Z5350,Z1746,Z1746⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6762 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3725,Z7497,(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),(R (R Z4811 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1894 u53 53),(R Z5616 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2746 117),Z6860,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R Z491 u66 66),(R (R Z4004 u12 12) u76 76),(R Z7632 u116 116),(R Z491 u66 66)⟩,⟨Z1347,(R Z4904 u84 84),Z1347,Z1347⟩,⟨(R u121 Z2125 121),Z5974,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2951 121),Z6961,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4372,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1499 u125 125),(R Z5135 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u112 Z2273 112),Z6502,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3339,Z7122,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,Z7326,(R u1 Z45 1)⟩,⟨(R Z1046 u53 53),(R (R (R Z4752 u12 12) u76 76) u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1791,(R Z5416 u127 127),Z1791,Z1791⟩,⟨(R Z2608 u116 116),Z6793,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3757,Z7533,(R u71 Z329 71)⟩,⟨Z1205,(R (R Z4832 u12 12) u76 76),Z1205,Z1205⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5662 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6886 u80 80),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z545,(R (R (R Z4047 u12 12) u76 76) u127 127),(R (R Z7725 u104 104) u116 116),Z545⟩,⟨Z1379,Z4989,Z1379,Z1379⟩,⟨Z2175,Z6078,Z2175,Z2175⟩,⟨(R u57 Z3020 57),(R Z7004 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4452,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1584,(R Z5184 u84 84),Z1584,Z1584⟩,⟨Z2330,(R Z6634 u104 104),Z2330,Z2330⟩,⟨Z3386,Z7154,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z3642,(R Z7399 u80 80),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R Z1099 u54 54),(R (R Z4772 u12 12) u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1821,(R Z5463 u127 127),Z1821,Z1821⟩,⟨Z2656,Z6810,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z361 71),Z3823,Z7569,(R u71 Z361 71)⟩,⟨Z1235,(R (R Z4851 u12 12) u76 76),Z1235,Z1235⟩,⟨(R u7 Z1984 7),Z5744,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2848 u53 53),Z6904,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z644,(R Z4148 u84 84),Z7769,Z644⟩,⟨Z1399,(R Z5070 u84 84),Z1399,Z1399⟩,⟨Z2216,(R Z6162 u116 116),Z2216,Z2216⟩,⟨Z3071,Z7054,Z3071,Z3071⟩⟩,⟨⟨Z895,Z4503,Z895,Z895⟩,⟨Z1637,(R Z5234 u127 127),Z1637,Z1637⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6720,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3445,Z7204,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3509,Z7275,(R u1 Z9 1)⟩,⟨(R Z966 u84 84),(R Z4691 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1712,(R Z5306 u127 127),Z1712,Z1712⟩,⟨(R u112 Z2481 112),Z6744,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z287,Z3691,(R (R Z7469 u80 80) u104 104),Z287⟩,⟨(R u7 Z1137 7),(R (R Z4797 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1846,Z5537,Z1846,Z1846⟩,⟨Z2677,Z6841,Z2677,Z2677⟩⟩,⟨⟨Z440,(R (R Z3975 u12 12) u76 76),Z7605,Z440⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z4880 u12 12) u76 76),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2056 u48 48),Z5835,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6939 u80 80),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4303,(R Z7824 u104 104),(R u7 Z707 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5117 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2240,(R Z6382 u104 104),Z2240,Z2240⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7086,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3548,(R Z7304 u80 80),(R u65 Z31 65)⟩,⟨Z984,(R (R Z4738 u12 12) u76 76),Z984,Z984⟩,⟨(R Z1760 u66 66),(R Z5372 u127 127),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6767,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3732,Z7501,(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R (R Z4816 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u117 Z1900 117),Z5629,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2755 117),Z6866,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4012 u12 12) u76 76),(R Z7668 u104 104),(R Z515 u12 12)⟩,⟨Z1363,(R Z4918 u84 84),Z1363,Z1363⟩,⟨Z2136,Z5998,Z2136,Z2136⟩,⟨(R u121 Z2956 121),Z6976,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z754 u80 80),Z4400,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1558,(R Z5142 u84 84),Z1558,Z1558⟩,⟨(R u112 Z2280 112),Z6534,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3355,Z7129,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3606,(R Z7341 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1056 117),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1802,Z5429,Z1802,Z1802⟩,⟨Z2613,Z6797,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z333 71),Z3778,(R Z7541 u104 104),(R u71 Z333 71)⟩,⟨Z1212,(R (R (R Z4837 u12 12) u76 76) u127 127),Z1212,Z1212⟩,⟨Z1959,Z5695,Z1959,Z1959⟩,⟨(R u126 Z2813 126),Z6890,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z620,Z4076,(R Z7739 u116 116),Z620⟩,⟨Z1386,Z5009,Z1386,Z1386⟩,⟨Z2185,Z6102,Z2185,Z2185⟩,⟨(R u57 Z3030 57),(R Z7014 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4467 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1600,(R (R Z5191 u84 84) u127 127),Z1600,Z1600⟩,⟨Z2339,(R Z6666 u116 116),Z2339,Z2339⟩,⟨Z3413,(R Z7166 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z194,Z3649,(R (R Z7421 u80 80) u116 116),Z194⟩,⟨Z1105,(R (R Z4778 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1825,Z5476,Z1825,Z1825⟩,⟨(R Z2660 u116 116),Z6815,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z387,Z3833,Z7578,Z387⟩,⟨(R u57 Z1248 57),(R (R Z4857 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1992 7),(R Z5752 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2852 117),(R Z6915 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z650,(R Z4172 u84 84),(R Z7780 u116 116),Z650⟩,⟨Z1407,(R Z5075 u84 84),Z1407,Z1407⟩,⟨Z2221,Z6238,Z2221,Z2221⟩,⟨(R Z3095 u58 58),Z7059,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R Z4510 u127 127),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5246 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2401,Z6724,Z2401,Z2401⟩,⟨Z3451,Z7220,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3519,(R (R Z7285 u104 104) u116 116),(R u1 Z14 1)⟩,⟨Z971,Z4723,Z971,Z971⟩,⟨Z1729,Z5314,Z1729,Z1729⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),Z6751,(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩⟩,⟨⟨(R Z294 u66 66),Z3707,(R (R (R Z7481 u80 80) u104 104) u116 116),(R Z294 u66 66)⟩,⟨(R u7 Z1145 7),(R (R Z4801 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5588,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2681,Z6849,Z2681,Z2681⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z3986 u12 12) u76 76),(R Z7610 u116 116),(R Z466 u12 12)⟩,⟨Z1328,(R (R Z4892 u12 12) u76 76),Z1328,Z1328⟩,⟨(R u57 Z2095 57),(R Z5856 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6946,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4316,(R Z7832 u116 116),(R u7 Z716 7)⟩,⟨Z1484,(R Z5124 u84 84),Z1484,Z1484⟩,⟨Z2245,Z6402,Z2245,Z2245⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7093 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,Z7309,(R u1 Z36 1)⟩,⟨Z988,(R (R Z4742 u12 12) u76 76),Z988,Z988⟩,⟨(R Z1764 u66 66),Z5391,(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6773,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z3739,Z7513,(R u71 Z320 71)⟩,⟨Z1187,(R (R Z4823 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u117 Z1914 117),Z5640,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2764 117),(R Z6874 u104 104),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z531,(R (R Z4028 u12 12) u76 76),Z7688,Z531⟩,⟨Z1370,(R Z4936 u127 127),Z1370,Z1370⟩,⟨(R (R Z2159 u46 46) u58 58),Z6030,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z6986,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z4419 u127 127),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1566,(R (R Z5156 u84 84) u127 127),Z1566,Z1566⟩,⟨Z2295,(R Z6550 u104 104),Z2295,Z2295⟩,⟨Z3373,Z7137,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3612,(R Z7368 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R (R (R Z4762 u12 12) u76 76) u84 84),Z1070,Z1070⟩,⟨Z1813,Z5440,Z1813,Z1813⟩,⟨Z2625,Z6802,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z337 7),Z3784,Z7549,(R u7 Z337 7)⟩,⟨Z1224,(R (R Z4841 u12 12) u76 76),Z1224,Z1224⟩,⟨(R Z1971 u104 104),Z5705,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2825,Z6894,Z2825,Z2825⟩⟩,⟨⟨Z626,(R Z4130 u84 84),(R Z7749 u104 104),Z626⟩,⟨Z1390,Z5034,Z1390,Z1390⟩,⟨Z2189,Z6122,Z2189,Z2189⟩,⟨(R u57 Z3034 57),(R (R Z7029 u104 104) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z864,Z4475,Z864,Z864⟩,⟨(R Z1604 u127 127),Z5200,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2346 u125 125),(R Z6702 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3422,Z7175,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3661,(R (R Z7442 u80 80) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R (R (R Z4783 u12 12) u76 76) u127 127),Z1114,Z1114⟩,⟨Z1829,Z5496,Z1829,Z1829⟩,⟨(R Z2664 u116 116),Z6820,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z396 1),Z3854,Z7589,(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),(R (R Z4862 u12 12) u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1997 7),(R Z5778 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2858,Z6921,Z2858,Z2858⟩⟩,⟨⟨Z654,(R Z4183 u84 84),(R Z7798 u104 104),Z654⟩,⟨(R Z1419 u12 12),(R Z5085 u84 84),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2225,(R Z6294 u80 80),Z2225,Z2225⟩,⟨(R Z3120 u128 128),(R Z7068 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z916 u66 66) u84 84),Z4547,(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R u1 Z1666 1),Z5265,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2423 u48 48),(R Z6729 u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3470,(R Z7246 u116 116),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R Z7292 u116 116),(R u1 Z18 1)⟩,⟨Z975,(R Z4728 u127 127),Z975,Z975⟩,⟨Z1740,(R Z5326 u127 127),Z1740,Z1740⟩,⟨(R u121 Z2535 121),Z6757,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z298 u66 66),Z3713,Z7489,(R Z298 u66 66)⟩,⟨(R u71 Z1158 71),(R (R Z4805 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5606,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2685,Z6856,Z2685,Z2685⟩⟩,⟨⟨Z485,(R (R Z3996 u12 12) u76 76),(R Z7616 u116 116),Z485⟩,⟨(R Z1339 u94 94),(R (R (R Z4897 u12 12) u76 76) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2117 121),Z5866,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2946 57),Z6951,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4346,(R (R Z7844 u104 104) u116 116),(R u7 Z723 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5128 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6442 u116 116),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3323,Z7100,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3570,Z7320,(R u1 Z40 1)⟩,⟨Z994,(R (R Z4748 u12 12) u76 76),Z994,Z994⟩,⟨Z1787,Z5406,Z1787,Z1787⟩,⟨Z2593,(R Z6781 u80 80),Z2593,Z2593⟩⟩,⟨⟨(R u71 Z325 71),Z3753,(R Z7520 u116 116),(R u71 Z325 71)⟩,⟨Z1197,(R (R Z4827 u12 12) u76 76),Z1197,Z1197⟩,⟨Z1928,(R Z5651 u127 127),Z1928,Z1928⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6881 u116 116),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4038 u12 12) u76 76),Z7708,(R Z540 u76 76)⟩,⟨Z1375,Z4979,Z1375,Z1375⟩,⟨Z2164,Z6050,Z2164,Z2164⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6992,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4434,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1579,(R Z5178 u84 84),Z1579,Z1579⟩,⟨(R (R Z2320 u46 46) u61 61),Z6602,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3380,(R Z7147 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3633,(R Z7378 u104 104),(R Z162 u12 12)⟩,⟨Z1082,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z1082,Z1082⟩,⟨Z1817,Z5452,Z1817,Z1817⟩,⟨Z2637,Z6806,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z341 7),Z3795,(R (R Z7559 u104 104) u116 116),(R u7 Z341 7)⟩,⟨(R Z1231 u84 84),(R (R Z4847 u12 12) u76 76),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z1975,(R Z5724 u127 127),Z1975,Z1975⟩,⟨Z2833,Z6898,Z2833,Z2833⟩⟩,⟨⟨Z632,(R Z4140 u84 84),(R Z7759 u104 104),Z632⟩,⟨Z1394,(R Z5058 u84 84),Z1394,Z1394⟩,⟨Z2207,Z6138,Z2207,Z2207⟩,⟨(R u121 Z3058 121),Z7037,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z879,Z4484,Z879,Z879⟩,⟨Z1612,Z5210,Z1612,Z1612⟩,⟨(R u126 Z2382 126),Z6715,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,(R Z7193 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3668,(R (R Z7459 u80 80) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z4787 u12 12) u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1833,Z5506,Z1833,Z1833⟩,⟨Z2669,Z6826,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z421 65),Z3863,Z7593,(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2021 71),(R Z5788 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,Z6926,Z2878,Z2878⟩⟩,⟨⟨Z683,Z4211,(R Z7808 u104 104),Z683⟩,⟨Z1433,(R Z5089 u84 84),Z1433,Z1433⟩,⟨Z2232,Z6350,Z2232,Z2232⟩,⟨(R u126 Z3205 126),(R Z7073 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z935,Z4614,Z935,Z935⟩,⟨(R u65 Z1694 65),Z5274,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2428 112),Z6734,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3489,(R Z7260 u104 104),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R Z7267 u104 104),(R u1 Z5 1)⟩,⟨Z958,Z4684,Z958,Z958⟩,⟨(R u65 Z1703 65),Z5300,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2438,Z6741,Z2438,Z2438⟩⟩,⟨⟨Z269,Z3679,(R Z7465 u80 80),Z269⟩,⟨Z1129,(R (R Z4793 u12 12) u76 76),Z1129,Z1129⟩,⟨Z1838,Z5519,Z1838,Z1838⟩,⟨Z2674,(R Z6837 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z430 65),Z3881,Z7599,(R u65 Z430 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z4874 u12 12) u76 76),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2053,Z5825,Z2053,Z2053⟩,⟨Z2897,(R Z6935 u80 80),Z2897,Z2897⟩⟩,⟨⟨(R Z703 u94 94),Z4254,Z7820,(R Z703 u94 94)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5114 u84 84) u127 127),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2237,Z6370,Z2237,Z2237⟩,⟨(R u64 Z3221 64),Z7082,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,(R Z7298 u80 80),(R u65 Z28 65)⟩,⟨Z980,(R (R Z4734 u12 12) u76 76),Z980,Z980⟩,⟨Z1749,(R Z5351 u127 127),Z1749,Z1749⟩,⟨(R u121 Z2547 121),(R Z6764 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3726,Z7498,(R u7 Z310 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1895 u53 53),Z5617,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2748 117),(R Z6861 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z492 u66 66) u76 76),(R (R Z4006 u12 12) u76 76),Z7634,(R (R Z492 u66 66) u76 76)⟩,⟨Z1349,(R Z4905 u84 84),Z1349,Z1349⟩,⟨(R u121 Z2126 121),Z5978,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2952 121),Z6963,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4376,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,(R Z5136 u84 84),Z1553,Z1553⟩,⟨(R u112 Z2274 112),(R Z6514 u104 104),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3351,(R Z7123 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7329,Z88⟩,⟨(R Z1049 u53 53),(R (R (R Z4753 u12 12) u76 76) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1794,(R Z5417 u127 127),Z1794,Z1794⟩,⟨(R Z2610 u116 116),Z6794,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3763,Z7536,(R u71 Z330 71)⟩,⟨Z1206,(R (R Z4833 u12 12) u76 76),Z1206,Z1206⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5671 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6887,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z599,(R (R (R Z4048 u12 12) u76 76) u127 127),(R Z7728 u116 116),Z599⟩,⟨Z1381,(R Z4990 u127 127),Z1381,Z1381⟩,⟨Z2177,(R Z6082 u104 104),Z2177,Z2177⟩,⟨(R u57 Z3021 57),(R Z7007 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z847 65),Z4462,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1585,(R Z5185 u84 84),Z1585,Z1585⟩,⟨Z2332,Z6638,Z2332,Z2332⟩,⟨Z3388,(R Z7156 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3644,(R Z7412 u80 80),(R (R Z190 u66 66) u84 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4774 u12 12) u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1822,Z5471,Z1822,Z1822⟩,⟨Z2657,Z6811,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z363 71),Z3824,Z7572,(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R Z4853 u12 12) u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1986 7),(R Z5746 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2849 u53 53),Z6909,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z646,(R Z4154 u84 84),(R Z7771 u104 104),Z646⟩,⟨Z1401,(R Z5071 u84 84),Z1401,Z1401⟩,⟨Z2217,Z6166,Z2217,Z2217⟩,⟨(R u64 Z3088 64),Z7055,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z897,Z4506,Z897,Z897⟩,⟨(R (R Z1654 u94 94) u128 128),Z5239,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2391 126),Z6721,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,Z7212,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3512,(R Z7276 u116 116),(R u1 Z11 1)⟩,⟨(R Z967 u84 84),(R Z4692 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1723,Z5310,Z1723,Z1723⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z6745,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩⟩,⟨⟨Z288,Z3692,(R (R Z7472 u80 80) u116 116),Z288⟩,⟨(R u7 Z1139 7),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1848,(R Z5550 u127 127),Z1848,Z1848⟩,⟨Z2678,(R Z6843 u104 104),Z2678,Z2678⟩⟩,⟨⟨Z459,(R (R Z3976 u12 12) u76 76),(R Z7607 u104 104),Z459⟩,⟨Z1316,(R (R Z4881 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2083,(R Z5837 u127 127),Z2083,Z2083⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6940 u80 80),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4307,(R (R Z7825 u104 104) u116 116),(R u7 Z710 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5119 u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2241,Z6386,Z2241,Z2241⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7087,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,(R (R Z7305 u80 80) u116 116),(R u65 Z32 65)⟩,⟨Z985,(R (R Z4739 u12 12) u76 76),Z985,Z985⟩,⟨(R Z1761 u66 66),Z5376,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2560,Z6769,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z317 7),Z3733,Z7503,(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R (R Z4817 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u117 Z1903 117),Z5630,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2757 117),(R Z6867 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4014 u12 12) u76 76),(R Z7671 u116 116),(R Z517 u12 12)⟩,⟨Z1365,(R Z4919 u84 84),Z1365,Z1365⟩,⟨Z2145,Z6002,Z2145,Z2145⟩,⟨(R u121 Z2957 121),(R Z6980 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z779 u12 12),Z4404,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1560,(R Z5146 u84 84),Z1560,Z1560⟩,⟨Z2282,Z6538,Z2282,Z2282⟩,⟨Z3357,Z7130,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3609,(R Z7351 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1058 117),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1803,Z5431,Z1803,Z1803⟩,⟨Z2619,Z6798,Z2619,Z2619⟩⟩,⟨⟨Z334,Z3780,Z7542,Z334⟩,⟨Z1217,(R (R Z4838 u12 12) u76 76),Z1217,Z1217⟩,⟨Z1960,Z5696,Z1960,Z1960⟩,⟨(R u126 Z2815 126),Z6891,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z621,Z4104,Z7741,Z621⟩,⟨Z1387,(R Z5020 u127 127),Z1387,Z1387⟩,⟨Z2186,Z6106,Z2186,Z2186⟩,⟨(R u57 Z3031 57),(R Z7017 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4470,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1601 u127 127),(R (R Z5192 u84 84) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2342 u125 125),(R (R Z6682 u104 104) u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3415,(R Z7168 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3651,(R (R Z7429 u80 80) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,(R (R Z4779 u12 12) u76 76),Z1106,Z1106⟩,⟨Z1826,Z5479,Z1826,Z1826⟩,⟨(R Z2661 u116 116),(R Z6816 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3835,Z7584,(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1993 7),Z5753,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2854 117),Z6918,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z651,(R Z4177 u84 84),(R (R Z7789 u104 104) u116 116),Z651⟩,⟨Z1409,(R Z5077 u84 84),Z1409,Z1409⟩,⟨Z2222,Z6254,Z2222,Z2222⟩,⟨Z3107,Z7061,Z3107,Z3107⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z4530,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5253,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2413,Z6725,Z2413,Z2413⟩,⟨Z3456,(R Z7225 u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R Z7286 u104 104),(R u1 Z15 1)⟩,⟨Z972,Z4724,Z972,Z972⟩,⟨Z1734,Z5316,Z1734,Z1734⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z6752,(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩⟩,⟨⟨(R Z295 u66 66),Z3708,(R (R Z7482 u80 80) u104 104),(R Z295 u66 66)⟩,⟨(R u7 Z1146 7),(R (R Z4802 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1866 u104 104),Z5590,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2682,Z6850,Z2682,Z2682⟩⟩,⟨⟨Z472,(R (R Z3988 u12 12) u76 76),(R Z7613 u104 104),Z472⟩,⟨(R Z1336 u94 94),(R (R (R Z4893 u12 12) u76 76) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u57 Z2099 57),Z5860,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2939 57),Z6947,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4318,(R Z7834 u104 104),(R u7 Z719 7)⟩,⟨Z1485,(R Z5125 u84 84),Z1485,Z1485⟩,⟨Z2250,Z6406,Z2250,Z2250⟩,⟨Z3317,Z7094,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,Z7311,(R u1 Z37 1)⟩,⟨Z989,(R (R Z4743 u12 12) u76 76),Z989,Z989⟩,⟨Z1765,Z5392,Z1765,Z1765⟩,⟨(R Z2584 u58 58),(R Z6774 u104 104),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z3741,Z7515,(R u71 Z321 71)⟩,⟨Z1191,(R (R Z4824 u12 12) u76 76),Z1191,Z1191⟩,⟨Z1919,(R Z5642 u127 127),Z1919,Z1919⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6875 u104 104),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z532,(R (R Z4030 u12 12) u76 76),(R Z7695 u116 116),Z532⟩,⟨Z1372,Z4946,Z1372,Z1372⟩,⟨(R Z2160 u58 58),Z6038,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6987 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R Z4420 u127 127),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1574,(R Z5159 u84 84),Z1574,Z1574⟩,⟨Z2310,Z6558,Z2310,Z2310⟩,⟨Z3375,(R Z7140 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3613,Z7370,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R (R (R Z4763 u12 12) u76 76) u84 84),Z1076,Z1076⟩,⟨Z1814,Z5441,Z1814,Z1814⟩,⟨Z2632,Z6803,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z338 7),Z3786,(R Z7550 u116 116),(R u7 Z338 7)⟩,⟨Z1228,(R (R Z4843 u12 12) u76 76),Z1228,Z1228⟩,⟨(R Z1972 u104 104),(R Z5706 u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2830,Z6895,Z2830,Z2830⟩⟩,⟨⟨Z628,(R Z4131 u84 84),Z7751,Z628⟩,⟨Z1391,(R Z5046 u127 127),Z1391,Z1391⟩,⟨Z2194,Z6126,Z2194,Z2194⟩,⟨(R u121 Z3046 121),(R Z7030 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z873,Z4477,Z873,Z873⟩,⟨(R Z1605 u127 127),Z5205,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2347 u125 125),(R Z6710 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3424,Z7179,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3663,(R (R Z7451 u80 80) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R (R Z4784 u12 12) u76 76),Z1115,Z1115⟩,⟨Z1830,(R Z5498 u127 127),Z1830,Z1830⟩,⟨Z2665,Z6821,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z398 1),Z3859,Z7590,(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R (R Z4863 u12 12) u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2016 71),(R Z5782 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2863 117),Z6922,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z657,(R Z4184 u84 84),Z7799,Z657⟩,⟨Z1421,(R Z5086 u84 84),Z1421,Z1421⟩,⟨Z2226,(R Z6310 u80 80),Z2226,Z2226⟩,⟨(R Z3121 u116 116),(R Z7069 u80 80),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z917,Z4579,Z917,Z917⟩,⟨(R u1 Z1672 1),Z5266,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2425 u48 48),Z6731,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3471,Z7250,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3530,(R Z7293 u80 80),(R u65 Z24 65)⟩,⟨Z976,(R Z4730 u127 127),Z976,Z976⟩,⟨Z1741,(R Z5339 u127 127),Z1741,Z1741⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6758,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3715,Z7490,(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R (R Z4807 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5607 u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2686,Z6857,Z2686,Z2686⟩⟩,⟨⟨(R (R Z487 u66 66) u76 76),(R (R Z3997 u12 12) u76 76),(R Z7623 u104 104),(R (R Z487 u66 66) u76 76)⟩,⟨(R Z1340 u94 94),(R (R Z4901 u12 12) u76 76),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u121 Z2119 121),(R Z5867 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),Z6955,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4348,(R (R Z7846 u104 104) u116 116),(R u7 Z725 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5129 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2268 u12 12) u48 48),Z6450,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3326,(R Z7105 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,Z7322,(R u1 Z41 1)⟩,⟨Z995,(R (R Z4749 u12 12) u76 76),Z995,Z995⟩,⟨Z1788,(R Z5407 u127 127),Z1788,Z1788⟩,⟨Z2596,(R Z6782 u80 80),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z326 71),Z3754,Z7524,(R u71 Z326 71)⟩,⟨Z1200,(R (R Z4828 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1931,(R Z5652 u127 127),Z1931,Z1931⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6883 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4042 u12 12) u76 76),(R Z7710 u116 116),(R Z541 u76 76)⟩,⟨Z1376,Z4980,Z1376,Z1376⟩,⟨Z2166,Z6054,Z2166,Z2166⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6999 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4440,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1580,(R Z5180 u84 84),Z1580,Z1580⟩,⟨(R Z2321 u61 61),(R Z6610 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3382,Z7148,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3635,(R Z7381 u116 116),(R Z163 u12 12)⟩,⟨Z1088,(R (R Z4768 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1818,(R Z5453 u127 127),Z1818,Z1818⟩,⟨Z2651,Z6807,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z342 7),Z3799,(R Z7562 u116 116),(R u7 Z342 7)⟩,⟨Z1232,(R (R (R Z4848 u12 12) u76 76) u127 127),Z1232,Z1232⟩,⟨(R Z1976 u104 104),Z5730,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2834,(R Z6899 u116 116),Z2834,Z2834⟩⟩,⟨⟨Z635,(R Z4142 u84 84),(R (R Z7761 u104 104) u116 116),Z635⟩,⟨Z1395,(R Z5060 u84 84),Z1395,Z1395⟩,⟨Z2210,Z6146,Z2210,Z2210⟩,⟨(R u121 Z3059 121),Z7046,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z882,Z4490,Z882,Z882⟩,⟨Z1614,Z5216,Z1614,Z1614⟩,⟨(R u126 Z2384 126),(R Z6716 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,(R Z7199 u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z247,Z3670,(R Z7461 u80 80),Z247⟩,⟨(R Z1124 u94 94),(R (R Z4788 u12 12) u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1834,(R Z5507 u127 127),Z1834,Z1834⟩,⟨Z2670,Z6829,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z422 65),Z3864,Z7594,(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R Z4868 u12 12) u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2022 71),Z5790,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2884,(R Z6927 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z685,Z4243,(R (R Z7810 u104 104) u116 116),Z685⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5091 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2233,Z6354,Z2233,Z2233⟩,⟨(R u126 Z3207 126),(R Z7075 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z938,Z4639,Z938,Z938⟩,⟨(R u65 Z1695 65),(R Z5276 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u112 Z2429 112),Z6735,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3495,Z7262,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R Z7270 u116 116),(R u1 Z6 1)⟩,⟨Z961,Z4687,Z961,Z961⟩,⟨(R u65 Z1704 65),Z5301,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2440,Z6742,Z2440,Z2440⟩⟩,⟨⟨Z270,Z3689,(R (R Z7466 u80 80) u116 116),Z270⟩,⟨(R u7 Z1132 7),(R (R Z4794 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1839,(R Z5520 u127 127),Z1839,Z1839⟩,⟨Z2675,Z6839,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z431 65),Z3922,Z7602,(R u65 Z431 65)⟩,⟨(R Z1312 u58 58),(R (R (R Z4875 u12 12) u76 76) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2054 u48 48),Z5826,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u64 Z2898 64),(R Z6936 u80 80),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4260,(R Z7821 u116 116),(R (R Z704 u80 80) u94 94)⟩,⟨Z1447,(R Z5115 u84 84),Z1447,Z1447⟩,⟨Z2238,Z6374,Z2238,Z2238⟩,⟨Z3231,Z7084,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R Z7300 u80 80),(R u65 Z29 65)⟩,⟨Z982,(R (R Z4735 u12 12) u76 76),Z982,Z982⟩,⟨Z1750,Z5368,Z1750,Z1750⟩,⟨(R u121 Z2548 121),Z6765,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3727,(R Z7499 u116 116),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R (R Z4813 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1897 u53 53),Z5626,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2749 117),(R Z6864 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z493,(R (R Z4010 u12 12) u76 76),Z7636,Z493⟩,⟨Z1358,(R Z4908 u84 84),Z1358,Z1358⟩,⟨(R u121 Z2128 121),Z5986,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2953 121),(R Z6969 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4384,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1554,(R (R Z5137 u84 84) u127 127),Z1554,Z1554⟩,⟨Z2276,Z6518,Z2276,Z2276⟩,⟨Z3352,(R Z7126 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3591,Z7333,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,(R (R (R Z4755 u12 12) u76 76) u84 84),Z1051,Z1051⟩,⟨Z1797,Z5419,Z1797,Z1797⟩,⟨Z2611,Z6795,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z331 71),Z3775,(R Z7537 u116 116),(R u71 Z331 71)⟩,⟨Z1207,(R (R Z4835 u12 12) u76 76),Z1207,Z1207⟩,⟨Z1955,(R Z5686 u127 127),Z1955,Z1955⟩,⟨(R u126 Z2809 126),Z6888,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z609,(R Z4052 u84 84),Z7734,Z609⟩,⟨Z1384,Z5000,Z1384,Z1384⟩,⟨Z2180,Z6090,Z2180,Z2180⟩,⟨(R u57 Z3022 57),(R Z7011 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4464,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1590,(R (R Z5186 u84 84) u127 127),Z1590,Z1590⟩,⟨Z2334,(R Z6646 u116 116),Z2334,Z2334⟩,⟨Z3390,(R Z7158 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z3645,(R Z7413 u80 80),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4775 u12 12) u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1823,(R Z5472 u127 127),Z1823,Z1823⟩,⟨Z2658,(R Z6813 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z366 71),Z3825,Z7575,(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R (R Z4854 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1987 7),Z5750,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2850,Z6911,Z2850,Z2850⟩⟩,⟨⟨Z647,(R Z4160 u84 84),(R Z7774 u116 116),Z647⟩,⟨Z1403,(R (R Z5072 u84 84) u127 127),Z1403,Z1403⟩,⟨Z2219,Z6194,Z2219,Z2219⟩,⟨(R u64 Z3089 64),Z7056,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z899,Z4507,Z899,Z899⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5241,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2393 126),Z6722,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,Z7217,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3515,(R Z7278 u104 104),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),Z4704,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1724,(R Z5311 u127 127),Z1724,Z1724⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R Z6746 u116 116),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩⟩,⟨⟨Z289,Z3694,(R (R Z7474 u80 80) u104 104),Z289⟩,⟨(R u7 Z1141 7),(R (R Z4799 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1853,(R Z5580 u127 127),Z1853,Z1853⟩,⟨Z2679,(R Z6846 u116 116),Z2679,Z2679⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7608,(R Z461 u12 12)⟩,⟨Z1317,(R (R (R Z4882 u12 12) u76 76) u127 127),Z1317,Z1317⟩,⟨(R u57 Z2086 57),Z5854,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z6941 u80 80) u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4311 u127 127),(R Z7828 u116 116),(R u7 Z713 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5121 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2242,Z6390,Z2242,Z2242⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7090 u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3551,Z7307,(R u65 Z33 65)⟩,⟨Z986,(R (R Z4740 u12 12) u76 76),Z986,Z986⟩,⟨(R Z1762 u66 66),(R Z5381 u127 127),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2576,Z6771,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z318 71),Z3735,(R Z7510 u116 116),(R u71 Z318 71)⟩,⟨Z1182,(R (R Z4820 u12 12) u76 76),Z1182,Z1182⟩,⟨(R u117 Z1905 117),(R Z5631 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2758 117),Z6871,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4019 u12 12) u76 76),(R (R Z7680 u104 104) u116 116),(R Z518 u12 12)⟩,⟨Z1368,Z4921,Z1368,Z1368⟩,⟨Z2151,(R Z6010 u104 104),Z2151,Z2151⟩,⟨(R u121 Z2961 121),Z6983,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z4411,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1563,(R (R Z5147 u84 84) u127 127),Z1563,Z1563⟩,⟨(R u112 Z2285 112),Z6542,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3359,(R Z7132 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3610,Z7363,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1064 117),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1805,Z5433,Z1805,Z1805⟩,⟨Z2620,Z6799,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z335 7),Z3782,(R Z7544 u116 116),(R u7 Z335 7)⟩,⟨Z1222,(R (R Z4839 u12 12) u76 76),Z1222,Z1222⟩,⟨Z1968,Z5700,Z1968,Z1968⟩,⟨(R u126 Z2816 126),Z6892,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z623,Z4115,(R Z7743 u104 104),Z623⟩,⟨Z1388,Z5021,Z1388,Z1388⟩,⟨Z2187,(R Z6110 u80 80),Z2187,Z2187⟩,⟨(R u57 Z3032 57),(R Z7020 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z856 65),Z4472,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1602 u127 127),Z5193,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2344 u125 125),(R Z6686 u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3417,(R Z7173 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3653,(R Z7438 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R (R Z4781 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1827,(R Z5480 u127 127),Z1827,Z1827⟩,⟨(R Z2662 u116 116),Z6817,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3840,(R Z7586 u116 116),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R (R Z4859 u12 12) u76 76),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1995 7),Z5759,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2855 117),Z6919,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z652,(R Z4179 u84 84),(R Z7792 u116 116),Z652⟩,⟨Z1412,(R Z5080 u84 84),Z1412,Z1412⟩,⟨Z2223,Z6266,Z2223,Z2223⟩,⟨(R (R Z3118 u116 116) u128 128),Z7062,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z914 u66 66) u84 84),Z4531,(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z1659,Z5256,Z1659,Z1659⟩,⟨Z2420,(R Z6726 u104 104),Z2420,Z2420⟩,⟨Z3458,(R Z7236 u116 116),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R Z7288 u116 116),(R u1 Z16 1)⟩,⟨Z973,(R Z4726 u127 127),Z973,Z973⟩,⟨Z1735,Z5321,Z1735,Z1735⟩,⟨Z2507,Z6755,Z2507,Z2507⟩⟩,⟨⟨(R Z296 u66 66),Z3710,(R (R Z7484 u80 80) u116 116),(R Z296 u66 66)⟩,⟨(R u7 Z1148 7),(R (R Z4803 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5596,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2683,(R Z6851 u104 104),Z2683,Z2683⟩⟩,⟨⟨Z473,(R (R Z3990 u12 12) u76 76),Z7614,Z473⟩,⟨(R Z1337 u94 94),(R (R Z4895 u12 12) u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u121 Z2112 121),(R Z5861 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2941 57),Z6948,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4334,(R (R Z7835 u104 104) u116 116),(R u7 Z720 7)⟩,⟨Z1487,(R (R Z5126 u84 84) u127 127),Z1487,Z1487⟩,⟨Z2256,Z6410,Z2256,Z2256⟩,⟨Z3318,Z7096,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3568,Z7314,(R u1 Z38 1)⟩,⟨Z990,(R (R Z4745 u12 12) u76 76),Z990,Z990⟩,⟨Z1773,Z5395,Z1773,Z1773⟩,⟨(R (R Z2585 u54 54) u58 58),Z6776,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3750,Z7516,(R u71 Z322 71)⟩,⟨Z1193,(R (R (R Z4825 u12 12) u76 76) u127 127),Z1193,Z1193⟩,⟨Z1924,(R Z5646 u127 127),Z1924,Z1924⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z6876 u104 104) u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z535,(R (R Z4031 u12 12) u76 76),Z7698,Z535⟩,⟨Z1373,(R Z4951 u127 127),Z1373,Z1373⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6042 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6990 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z811,Z4422,Z811,Z811⟩,⟨Z1575,(R (R Z5164 u84 84) u127 127),Z1575,Z1575⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6562 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3376,(R Z7143 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z7373,Z141⟩,⟨Z1077,(R (R (R Z4765 u12 12) u76 76) u84 84),Z1077,Z1077⟩,⟨Z1815,(R Z5442 u127 127),Z1815,Z1815⟩,⟨Z2634,(R Z6804 u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z339 7),Z3789,Z7556,(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),(R (R Z4844 u12 12) u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z1973 u104 104),(R Z5707 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2831,(R Z6896 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z629,(R Z4132 u84 84),(R Z7752 u116 116),Z629⟩,⟨Z1392,Z5054,Z1392,Z1392⟩,⟨Z2196,Z6130,Z2196,Z2196⟩,⟨(R u121 Z3047 121),(R Z7032 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z875,Z4478,Z875,Z875⟩,⟨Z1606,Z5206,Z1606,Z1606⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6713,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3425,Z7185,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3665,(R Z7455 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R (R Z4785 u12 12) u76 76),Z1118,Z1118⟩,⟨Z1831,Z5501,Z1831,Z1831⟩,⟨Z2667,Z6822,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z415 65),Z3861,Z7591,(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R (R Z4865 u12 12) u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2018 71),Z5786,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2864 117),Z6923,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z663,(R (R Z4187 u84 84) u127 127),Z7800,Z663⟩,⟨Z1424,(R (R Z5087 u84 84) u127 127),Z1424,Z1424⟩,⟨Z2228,(R Z6318 u80 80),Z2228,Z2228⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7070 u80 80),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z924,Z4583,Z924,Z924⟩,⟨(R u65 Z1689 65),(R Z5267 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2426 u48 48),Z6732,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3472,(R Z7255 u116 116),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R Z7294 u80 80),(R u65 Z25 65)⟩,⟨Z977,(R Z4731 u127 127),Z977,Z977⟩,⟨Z1743,Z5346,Z1743,Z1743⟩,⟨(R u121 Z2541 121),(R Z6759 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3716,Z7491,(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R (R Z4808 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1871,Z5614,Z1871,Z1871⟩,⟨Z2689,(R Z6858 u104 104),Z2689,Z2689⟩⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R (R Z3999 u12 12) u76 76),(R (R Z7625 u104 104) u116 116),(R (R Z488 u66 66) u76 76)⟩,⟨Z1341,(R (R (R Z4902 u12 12) u76 76) u127 127),Z1341,Z1341⟩,⟨(R u121 Z2121 121),(R Z5872 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6957 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z742 71),Z4362,(R (R Z7848 u104 104) u116 116),(R u71 Z742 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5132 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u112 Z2269 112),Z6454,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3328,Z7119,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,Z7323,(R u1 Z42 1)⟩,⟨Z1023,(R (R (R Z4750 u12 12) u76 76) u127 127),Z1023,Z1023⟩,⟨Z1789,(R Z5411 u127 127),Z1789,Z1789⟩,⟨Z2605,(R Z6783 u80 80),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z327 71),Z3755,(R Z7529 u116 116),(R u71 Z327 71)⟩,⟨Z1201,(R (R Z4829 u12 12) u76 76),Z1201,Z1201⟩,⟨Z1937,Z5658,Z1937,Z1937⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6884,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4044 u12 12) u76 76),(R Z7713 u104 104),(R Z543 u76 76)⟩,⟨Z1377,Z4986,Z1377,Z1377⟩,⟨Z2171,Z6062,Z2171,Z2171⟩,⟨Z3018,Z7001,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z840 65),Z4448,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1581,(R Z5181 u84 84),Z1581,Z1581⟩,⟨Z2323,Z6614,Z2323,Z2323⟩,⟨Z3384,(R Z7150 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z164,Z3637,(R (R Z7390 u104 104) u116 116),Z164⟩,⟨(R Z1097 u30 30),(R (R Z4769 u12 12) u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1819,Z5461,Z1819,Z1819⟩,⟨Z2652,Z6808,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z343 7),Z3818,(R Z7566 u116 116),(R u7 Z343 7)⟩,⟨(R Z1233 u84 84),(R (R Z4849 u12 12) u76 76),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z1977,Z5740,Z1977,Z1977⟩,⟨Z2842,Z6900,Z2842,Z2842⟩⟩,⟨⟨Z637,(R Z4143 u84 84),(R Z7764 u116 116),Z637⟩,⟨Z1396,(R Z5063 u84 84),Z1396,Z1396⟩,⟨Z2212,(R Z6150 u104 104),Z2212,Z2212⟩,⟨(R u121 Z3060 121),(R Z7048 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z885,Z4491,Z885,Z885⟩,⟨Z1623,Z5219,Z1623,Z1623⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6718,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3441,(R (R Z7200 u80 80) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z261,Z3674,(R Z7462 u80 80),Z261⟩,⟨(R Z1126 u94 94),(R (R Z4789 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1835,(R Z5508 u127 127),Z1835,Z1835⟩,⟨Z2671,Z6830,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z424 65),Z3866,(R Z7595 u116 116),(R u65 Z424 65)⟩,⟨Z1282,(R (R Z4870 u12 12) u76 76),Z1282,Z1282⟩,⟨(R u71 Z2023 71),Z5793,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2885,(R Z6932 u80 80),Z2885,Z2885⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4247,(R Z7813 u116 116),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1442 u84 84),(R Z5096 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2234,Z6358,Z2234,Z2234⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7076 u80 80),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z940,Z4643,Z940,Z940⟩,⟨(R u65 Z1698 65),(R Z5284 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2431 112),Z6737,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3498,(R Z7263 u116 116),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40911 ok40911)
