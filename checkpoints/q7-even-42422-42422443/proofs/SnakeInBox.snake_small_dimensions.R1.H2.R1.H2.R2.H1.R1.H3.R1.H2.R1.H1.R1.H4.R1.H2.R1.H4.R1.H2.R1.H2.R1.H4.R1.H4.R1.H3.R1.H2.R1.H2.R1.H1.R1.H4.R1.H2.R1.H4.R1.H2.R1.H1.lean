import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s37816 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 747678908178284564) (lf 57349)) (node (lf 1319067) (lf 100065222246416) (lf 9002983993249698086980) (lf 1319067)) (node (lf 127008023109831) (lf 927841584031531062) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974503) (lf 1099000916973879352) (lf 1974503) (lf 1974503))) (node (node (lf 1188989885118226436) (lf 3211609) (lf 9002776810074652622884) (lf 1188989885118226436)) (node (lf 11208532105) (lf 119857237147676) (lf 11208532105) (lf 11208532105)) (node (lf 8781650092566125265038) (lf 8265123242996786741326) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 1004421478118785104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 9664225296) (lf 7674728331454972461094) (lf 1187857)) (node (lf 133602945163411) (lf 105564659580992) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426781003799) (lf 882810539720867852) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072701) (lf 7674647250169005228040) (lf 2072701) (lf 2072701))) (node (node (lf 12416376981) (lf 105564055601216) (lf 972875382221635634) (lf 12416376981)) (node (lf 1423172670715281436) (lf 8855401021365870575662) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1827031) (lf 945860936114782244) (lf 1827031) (lf 1827031)) (node (lf 17248821441) (lf 7674593209172499939340) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597575) (lf 3440961) (lf 7969822183543728963604) (lf 1597575)) (node (lf 2214830097) (lf 864770298124697616) (lf 936859779342139466) (lf 2214830097)) (node (lf 48933703852041) (lf 927847081589669952) (lf 48933703852041) (lf 48933703852041)) (node (lf 15772246187) (lf 909834889686761540) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 3440993) (lf 828752497564123172) (lf 11476770955)) (node (lf 129204361732267) (lf 927827290380369948) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396716473473078771728) (lf 9298239996915272777818) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023543) (lf 1098997064119607384) (lf 2023543) (lf 2023543))) (node (node (lf 720655664502898824) (lf 107215270019136) (lf 1098969576328888358) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 1008919577772163150) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 738671709124853780) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609606975676) (lf 7748479262460251439112) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 972878685320429716) (lf 1008919577168183374) (lf 7674737348549831868472) (lf 972878685320429716)) (node (lf 1135011022429847708) (lf 136351656640566) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 876645) (lf 882810541465698342) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 7674674273965792755724) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3375433) (lf 7453376399873705295892) (lf 4630814725)) (node (lf 15101075617) (lf 8265069165716397735952) (lf 1098997064119582808) (lf 15101075617)) (node (lf 15772246155) (lf 9298122889031309770816) (lf 15772246155) (lf 15772246155)) (node (lf 16175194343) (lf 1098986069003329604) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720907) (lf 3342701) (lf 7453376408669798318116) (lf 86321394720907)) (node (lf 103915460010125) (lf 9298239962830412316700) (lf 103915460010125) (lf 103915460010125)) (node (lf 12470404365078690807826) (lf 860278797419986952) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9150697582724241866934) (lf 6789068426640514777096) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013723795) (lf 878307492130979886) (lf 9002893906963499352106) (lf 12013723795)) (node (lf 12953526455) (lf 102266258800686) (lf 12953526455) (lf 12953526455)) (node (lf 16711950553) (lf 936830092729516052) (lf 16711950553) (lf 16711950553)) (node (lf 2105567) (lf 7969930263337716285448) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 774704907478597648) (lf 9002956965054864048184) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 13825065032) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 1099000915765919782) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 9002902897670079692812) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3178833) (lf 9002956945263654748180) (lf 9597689991)) (node (lf 15369347237) (lf 9298275985030361579536) (lf 15369347237) (lf 15369347237)) (node (lf 61028197556295) (lf 981902372551442504) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 936859779543466058) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 3539321) (lf 945846087875969060) (lf 1171471)) (node (lf 1071961176664260750) (lf 1409096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564352149) (lf 972882532000006152) (lf 14564352149) (lf 14564352149)) (node (lf 17249018073) (lf 738665111853760520) (lf 17249018073) (lf 17249018073))) (node (node (lf 1286293) (lf 16107044899) (lf 7231970451485188653106) (lf 1286293)) (node (lf 103916399648923) (lf 7084387489496965791790) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057755) (lf 860285396368900132) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067521) (lf 7748299120674179547148) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736230924) (lf 94567664254992) (lf 9002947960054632546364) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 136354072559706) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1004410480989077554) (lf 16443547813) (lf 16443547813)) (node (lf 3227943) (lf 6567779561946705330196) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 90119) (lf 3211577) (lf 7231889370199221420052) (lf 90119)) (node (lf 1826977) (lf 113259361976336) (lf 7748569368537659473990) (lf 1826977)) (node (lf 1035941177349128326) (lf 8265105215404137693238) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040049) (lf 1004411581171810364) (lf 2040049) (lf 2040049))) (node (node (lf 1122437) (lf 3359067) (lf 7674647265562168016932) (lf 1122437)) (node (lf 1368201) (lf 138548935098396) (lf 1368201) (lf 1368201)) (node (lf 62127843434569) (lf 9150593980134220103758) (lf 62127843434569) (lf 62127843434569)) (node (lf 1675407239156768882) (lf 1099000918584492112) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 44531361882121) (lf 1008895936393117712) (lf 7674737338654227218470) (lf 44531361882121)) (node (lf 1089971177395601554) (lf 1008911881190768704) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804250415315) (lf 1004411577950584844) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615709) (lf 7231952413996934955016) (lf 8389615709) (lf 8389615709))) (node (node (lf 14564139159) (lf 963875884313002048) (lf 7305757431078695960632) (lf 14564139159)) (node (lf 106115557187741) (lf 8855446057362144362542) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555800609) (lf 972867685841567780) (lf 53332555800609) (lf 53332555800609)) (node (lf 3219847) (lf 6789167508031340363788) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3178821) (lf 7305757411287486660628) (lf 1597587)) (node (lf 6509830161) (lf 8265006115321614434320) (lf 9002956974950468698186) (lf 6509830161)) (node (lf 12101460473106039078920) (lf 1080969471201968192) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1639378441600843876) (lf 936856487451033668) (lf 1639378441600843876) (lf 1639378441600843876))) (node (node (lf 11476885643) (lf 3539297) (lf 7674692301558441803812) (lf 11476885643)) (node (lf 102816082649227) (lf 1134992876326420508) (lf 102816082649227) (lf 102816082649227)) (node (lf 14027448465) (lf 9298276029010826690656) (lf 14027448465) (lf 14027448465)) (node (lf 8121147447) (lf 5460866824533992112136) (lf 8121147447) (lf 8121147447))) (node (node (lf 936836693155233928) (lf 117660831809622) (lf 7231952432688632627242) (lf 936836693155233928)) (node (lf 135801968418983) (lf 1008923975818674262) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549291054346977352) (lf 1004393986301149204) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 140754468896956) (lf 7305793433487435923464) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1269787) (lf 1008923975214694486) (lf 9002902921859335503928) (lf 1269787)) (node (lf 516155) (lf 123157785346106) (lf 516155) (lf 516155)) (node (lf 942183) (lf 909818390569893926) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 9002839847275296391180) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 891794096254402580) (lf 13221568645)) (node (lf 417827) (lf 8043744265628499492880) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 8855446067257749012544) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 936857580520210502) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537246859) (lf 3178869) (lf 891802892347424804) (lf 10537246859)) (node (lf 103365704237196) (lf 837765199745728558) (lf 103365704237196) (lf 103365704237196)) (node (lf 14698602707) (lf 860290892048072712) (lf 14698602707) (lf 14698602707)) (node (lf 113643749955258445950812216) (lf 7674512142180183867400) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161436819) (lf 1116988376039227438) (lf 9002902914162754109482) (lf 14161436819)) (node (lf 16711622839) (lf 117659421818926) (lf 16711622839) (lf 16711622839)) (node (lf 51133398212635) (lf 972882532805312532) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056415) (lf 945830694713180168) (lf 2056415) (lf 2056415))) (node (node (lf 1286173) (lf 702640711539064848) (lf 7305793462074738245692) (lf 1286173)) (node (lf 9445602264933595545760) (lf 16107044936) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8929278100447367282850) (lf 1004410480452206634) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 9002920912068589207564) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3293521) (lf 6789149506826970382372) (lf 13355835527)) (node (lf 10846928735012479320070) (lf 927836091707932700) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912858300615) (lf 1080983764853276744) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986896947) (lf 972888576562495562) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301723143) (lf 3416479) (lf 1098968476817260580) (lf 5301723143)) (node (lf 7583834159) (lf 15033794656) (lf 7583834159) (lf 7583834159)) (node (lf 16443449541) (lf 122604674056200) (lf 16443449541) (lf 16443449541)) (node (lf 8389615707) (lf 7674593206973476683784) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691175943) (lf 16643981347) (lf 7969876243231931924530) (lf 3691175943)) (node (lf 102816351084699) (lf 8265006131814288850990) (lf 102816351084699) (lf 102816351084699)) (node (lf 1567320846489067610) (lf 860290893927120932) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8657969249) (lf 6125057699778824273932) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914654638221) (lf 1008900884195442704) (lf 7969885260326791331908) (lf 103914654638221)) (node (lf 11953940559313576148996) (lf 138553498501216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798631) (lf 122607492628530) (lf 7986798631) (lf 7986798631)) (node (lf 3162411) (lf 7305649324896429572116) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 7969795161945964691476) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 131951059927056) (lf 7969939304621831503942) (lf 1826971)) (node (lf 48933166964805) (lf 7600923351756606799930) (lf 48933166964805) (lf 48933166964805)) (node (lf 1007723) (lf 972880879981101116) (lf 1007723) (lf 1007723))) (node (node (lf 1812045835) (lf 3195229) (lf 9002812838871671652388) (lf 1812045835)) (node (lf 101166211170440) (lf 9150422815860589019164) (lf 101166211170440) (lf 101166211170440)) (node (lf 62127843434513) (lf 8855419057754612645974) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104933028083) (lf 115455097012306) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5435957257) (lf 1116982327450206224) (lf 9002920926362240368678) (lf 5435957257)) (node (lf 31339772796967) (lf 113261241024584) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 945832893937762316) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566557) (lf 7748461248061741924360) (lf 8389566557) (lf 8389566557))) (node (node (lf 12416360585) (lf 1080971125838446656) (lf 846777891189915704) (lf 12416360585)) (node (lf 139100906021021) (lf 9298239972726016966702) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471083827036192) (lf 122606553104420) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293443) (lf 7453286323483111211020) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 7969840197942238478356) (lf 1409359877)) (node (lf 10805813393) (lf 963849490866438160) (lf 7969939310119389642832) (lf 10805813393)) (node (lf 12175328513094792527882) (lf 8043708263219759530048) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 200119438671972) (lf 945863680263340100) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 1155085) (lf 3260771) (lf 9002857874867945439268) (lf 1155085)) (node (lf 6862972516324592599178) (lf 9298122869240100470812) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16175079633) (lf 860264503768612872) (lf 16175079633) (lf 16175079633)) (node (lf 16712130791) (lf 7231754255613330292744) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 131954482970736) (lf 828755796099006506) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 1008926174841929818) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885015) (lf 882810540257738772) (lf 16711885015) (lf 16711885015)) (node (lf 1056863) (lf 9002893888271801679880) (lf 1056863) (lf 1056863))) (node (node (lf 3959644171) (lf 1117010368419266646) (lf 909828285973217336) (lf 3959644171)) (node (lf 1564859) (lf 12885491776) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 972882534013272102) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 9002857861673805905932) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3293515) (lf 7969903248337021779988) (lf 11074183301)) (node (lf 1466531) (lf 8265123208911926280208) (lf 1466531) (lf 1466531)) (node (lf 14027366541) (lf 9298239982621621616704) (lf 14027366541) (lf 14027366541)) (node (lf 8855513644349823500462) (lf 972886383981690950) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940485) (lf 3309941) (lf 7969903257133114802212) (lf 9731940485)) (node (lf 3154436111) (lf 981880387821846574) (lf 3154436111) (lf 3154436111)) (node (lf 14698569875) (lf 1004410478170505224) (lf 14698569875) (lf 14698569875)) (node (lf 16712130805) (lf 6272631650169745866760) (lf 16712130805) (lf 16712130805))) (node (node (lf 151734483853330) (lf 12886237248) (lf 936842187156095018) (lf 151734483853330)) (node (lf 2039993) (lf 136351119769646) (lf 2039993) (lf 2039993)) (node (lf 104576584825608357357895706) (lf 122605479362580) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023615) (lf 1098953083654471688) (lf 2023615) (lf 2023615))) (node (node (lf 33537050976269) (lf 8264843985735028801552) (lf 9002893916859104002108) (lf 33537050976269)) (node (lf 565315) (lf 131955220676686) (lf 565315) (lf 565315)) (node (lf 827429) (lf 972882534281707562) (lf 827429) (lf 827429)) (node (lf 3178789) (lf 9002947933666353479692) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3277139) (lf 7674593222366639472676) (lf 7305658333200028598407)) (node (lf 12282355879) (lf 8264925057125391384604) (lf 12282355879) (lf 12282355879)) (node (lf 114912858267791) (lf 1135030259721961544) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846332147) (lf 1098989367538040895) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745239183) (lf 3441023) (lf 7231952430489609371686) (lf 11745239183)) (node (lf 167133283991568) (lf 864791195556511798) (lf 167133283991568) (lf 167133283991568)) (node (lf 134154915823812) (lf 666609717040283660) (lf 134154915823812) (lf 134154915823812)) (node (lf 16980599019) (lf 6936741458422261956616) (lf 16980599019) (lf 16980599019))) (node (node (lf 1499287) (lf 16912769148) (lf 7969885250431186681906) (lf 1499287)) (node (lf 9224227824150620029082) (lf 927837185985019950) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1567320846489067548) (lf 891817740586237988) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 17249050865) (lf 7305649320498383061004) (lf 17249050865) (lf 17249050865))) (node (node (lf 846764701413228692) (lf 95667175669776) (lf 9002920942854914785348) (lf 846764701413228692)) (node (lf 1630279) (lf 7084387493895012302902) (lf 1630279) (lf 1630279)) (node (lf 1892551) (lf 1099000916571226162) (lf 1892551) (lf 1892551)) (node (lf 3326251) (lf 7969732111551181389844) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 7305739396888977145876) (lf 1597573)) (node (lf 1564815) (lf 819734301850910736) (lf 9002983994349209714758) (lf 1564815)) (node (lf 48933166964745) (lf 9298023806540972556346) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 1099000917242314812) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885902347) (lf 3342685) (lf 7453313358275015016484) (lf 2885902347)) (node (lf 10994736874783047434250) (lf 8043645193033766928412) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192721) (lf 9298276023513268551766) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980582645) (lf 118760074346584) (lf 16980582645) (lf 16980582645))) (node (node (lf 114908697059469) (lf 1409187) (lf 9002947947960004640806) (lf 114908697059469)) (node (lf 65424767508519) (lf 131952938975304) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 122604942491660) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658288700) (lf 7231970428395444469768) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14564139169) (lf 123158389325896) (lf 7969876246530466807864) (lf 14564139169)) (node (lf 139100905906333) (lf 12214403126) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564909216) (lf 860280998456541222) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178761) (lf 6936804511016068513804) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 7674728321559367811092) (lf 2483134469)) (node (lf 1581217) (lf 1116971880478736400) (lf 9002983999846767853648) (lf 1581217)) (node (lf 15772278987) (lf 9298086860234290741312) (lf 15772278987) (lf 15772278987)) (node (lf 7584210991) (lf 107764958068804) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206973497100812292) (lf 3195245) (lf 7748515306650433257508) (lf 1206973497100812292)) (node (lf 8633913991695749628042) (lf 8855446047466539712540) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1080987069898670224) (lf 1004384089891045384) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577880247) (lf 7969624018563054534664) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 13087653934) (lf 7674728333653995716650) (lf 10134659219)) (node (lf 171528109367350) (lf 1117024660526923888) (lf 171528109367350) (lf 171528109367350)) (node (lf 16711885015) (lf 1004411578487455764) (lf 16711885015) (lf 16711885015)) (node (lf 115457138689183988937637950) (lf 7969903241739952013320) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 1080987066810892384) (lf 936849883737489464) (lf 12550643867)) (node (lf 4362575929) (lf 123158187999296) (lf 4362575929) (lf 4362575929)) (node (lf 1925351) (lf 91265841201190) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 7674737324360576057356) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3440975) (lf 7969930269934786052116) (lf 1105927)) (node (lf 1315106069256880132) (lf 9150593946049359642640) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13557596300) (lf 1008919572671742024) (lf 13557596300) (lf 13557596300)) (node (lf 925777) (lf 122608834805830) (lf 925777) (lf 925777))) (node (node (lf 10537246853) (lf 3424633) (lf 7969930278730879074340) (lf 10537246853)) (node (lf 131403384971407) (lf 1135002775152721966) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361344659) (lf 1004413776705437704) (lf 133605361344659) (lf 133605361344659)) (node (lf 17249018101) (lf 7231862342004387381256) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537312403) (lf 14362894422) (lf 6936804531906789441586) (lf 10537312403)) (node (lf 94902964506261946789871642) (lf 8264961095818015064110) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 999919527894007962) (lf 860278799299035172) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105473) (lf 7231790286609372577804) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 783720902826508304) (lf 7969903270327254335548) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 131955757547606) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 122606955757610) (lf 2007269) (lf 2007269)) (node (lf 3309861) (lf 9002983962463372509196) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205138888510980100) (lf 3424599) (lf 9002758795676143108132) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 105563585773596) (lf 15503646887) (lf 15503646887)) (node (lf 131405532717199) (lf 8043744299713359953998) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 945870277333106768) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 107213927612432) (lf 828753597075750950) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 1008906383632629814) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134154513055892) (lf 860278797688422412) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846315707) (lf 6789203534629336137736) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 1080963977066709046) (lf 7748569357542543196210) (lf 12282159239)) (node (lf 35738222026781) (lf 1116988373153153070) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 909817291058266148) (lf 778327) (lf 778327)) (node (lf 17249018081) (lf 7969732107153134878732) (lf 17249018081) (lf 17249018081))) (node (node (lf 270359) (lf 7895990169053459496976) (lf 9002947964452679057476) (lf 270359)) (node (lf 98530627489893313900199942) (lf 8265006136212335362102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781959) (lf 909828286174543928) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 6936723450620822208532) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 9002758786880050085908) (lf 90117)) (node (lf 1319063) (lf 102264245534736) (lf 1098986069003305028) (lf 1319063)) (node (lf 118211393151111) (lf 1008906378532159542) (lf 118211393151111) (lf 118211393151111)) (node (lf 2040039) (lf 882810542942093372) (lf 2040039) (lf 2040039))) (node (node (lf 9731907719) (lf 3227993) (lf 6936777502612443775012) (lf 9731907719)) (node (lf 1368229) (lf 123155772080156) (lf 1368229) (lf 1368229)) (node (lf 8781650092016033906830) (lf 8855419053356566134862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 114355585384528) (lf 2007157) (lf 2007157))) (node (node (lf 1140973581) (lf 13087408144) (lf 7969876236634862157862) (lf 1140973581)) (node (lf 133603213598867) (lf 927847087897952320) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215151126) (lf 882782499154460684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615733) (lf 7969795155348894924808) (lf 8389615733) (lf 8389615733))) (node (node (lf 14563860629) (lf 107215269199936) (lf 9002983983354093436978) (lf 14563860629)) (node (lf 1423205656265465914) (lf 9150548926545760272430) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1827023) (lf 945846088077295652) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 7748380185467472363532) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3506497) (lf 828743701471100948) (lf 1204363)) (node (lf 4362346525) (lf 7600923328666862616592) (lf 9002947967751213940810) (lf 4362346525)) (node (lf 12101460473106039095364) (lf 963875879145504832) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1126030764498567338) (lf 909834883244310596) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13624254603) (lf 3473761) (lf 9002839860469435924516) (lf 13624254603)) (node (lf 102815948431499) (lf 963856087936204828) (lf 102815948431499) (lf 102815948431499)) (node (lf 12396716473473078722576) (lf 9298276025712291807322) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8121147507) (lf 1099000919121363032) (lf 8121147507) (lf 8121147507))) (node (node (lf 7674566190327676371080) (lf 11544059976) (lf 7674647268860702900266) (lf 7674566190327676371080)) (node (lf 93696104730989123407757334) (lf 1080977171810222158) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882121) (lf 1004392886789505044) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153060609606975676) (lf 7969840191345168711688) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 972878684649324680) (lf 1008919579315667022) (lf 7748524324844804292664) (lf 972878684649324680)) (node (lf 1135012671898615964) (lf 138550679928886) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 942181) (lf 882796792805621798) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 7748461250260765179916) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3424585) (lf 7674737328758622568468) (lf 9463472261)) (node (lf 303139) (lf 8855364976076177129488) (lf 303139) (lf 303139)) (node (lf 129207314800843) (lf 8265123235300205346880) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 1099000917779185732) (lf 16175194319) (lf 16175194319))) (node (node (lf 95117487743115) (lf 3285391) (lf 7674737337554715590692) (lf 95117487743115)) (node (lf 846771849111306380) (lf 9298275991627431346204) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12470512451469747699730) (lf 1004393985495842824) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2039929) (lf 6936642379230459625480) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 107214061240366) (lf 7674737340853250474026) (lf 14161207443)) (node (lf 12953526455) (lf 105564793733166) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 1004417076045676564) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 936823495458422792) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 85771570872336) (lf 972878680756518968) (lf 14698111115)) (node (lf 141300197728417) (lf 14362001480) (lf 141300197728417) (lf 141300197728417)) (node (lf 1925315) (lf 860290894329774122) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 7748542315054057996300) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3211601) (lf 972858889547218964) (lf 10134560903)) (node (lf 1026915284114751620) (lf 11544002588) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100949364644900102929465358) (lf 1008923970718318664) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255348851) (lf 945866978798223434) (lf 8255348851) (lf 8255348851))) (node (node (lf 3154255887) (lf 3187075) (lf 9002956954059747770404) (lf 3154255887)) (node (lf 1071961176664227982) (lf 13825835086) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443400389) (lf 972852292678778888) (lf 16443400389) (lf 16443400389)) (node (lf 17249018041) (lf 9002749773083725561864) (lf 17249018041) (lf 17249018041))) (node (node (lf 1220741) (lf 16107462768) (lf 7674692309255023198258) (lf 1220741)) (node (lf 138001394393267) (lf 9150422825756193669166) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555816989) (lf 1004400584444756004) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034801) (lf 7969660049559096819724) (lf 8658034801) (lf 8658034801))) (node (node (lf 86322065875085) (lf 927836090902626320) (lf 972880879779774524) (lf 86322065875085)) (node (lf 1459221259681833026) (lf 138553095848026) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15369543845) (lf 1004411580500721714) (lf 15369543845) (lf 15369543845)) (node (lf 3260711) (lf 6789140490831622602772) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155655) (lf 3277113) (lf 7674611227969055965204) (lf 155655)) (node (lf 1269911) (lf 117657408552976) (lf 7969930297422576746566) (lf 1269911)) (node (lf 1035945575395639430) (lf 8855401025763917086774) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549855972) (lf 909830485197799484) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1187977) (lf 3391835) (lf 7748434241857140441124) (lf 1187977)) (node (lf 1515685) (lf 7084369465202851627036) (lf 1515685) (lf 1515685)) (node (lf 44535523123217) (lf 9298167932724164952142) (lf 44535523123217) (lf 44535523123217)) (node (lf 1675405039932162148) (lf 972892981051457618) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 2214731789) (lf 1008913528579162128) (lf 7969885243834116915238) (lf 2214731789)) (node (lf 1089973376418857106) (lf 1080969475228827712) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804250415303) (lf 909804096918732812) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615677) (lf 7305739390291907379208) (lf 8389615677) (lf 8389615677))) (node (node (lf 10805747849) (lf 963877535526600768) (lf 7453331383668640809016) (lf 10805747849)) (node (lf 139101174472891) (lf 9150593962542034059310) (lf 139101174472891) (lf 139101174472891)) (node (lf 106389051217826615441096736) (lf 1004421475165995044) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3227907) (lf 7674611223571009454092) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7453331363877431509012) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 9150449830861283524624) (lf 972888576361168970) (lf 6510092321)) (node (lf 1663051) (lf 1116998268757803072) (lf 1663051) (lf 1663051)) (node (lf 200118633316452) (lf 936856481008582724) (lf 200118633316452) (lf 200118633316452))) (node (node (lf 13624369291) (lf 3162467) (lf 7748479277853414228004) (lf 13624369291)) (node (lf 129205167055019) (lf 8265069172313467502620) (lf 129205167055019) (lf 129205167055019)) (node (lf 132506252353743) (lf 9298276037806919712880) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986798647) (lf 6051162634893771505672) (lf 7986798647) (lf 7986798647))) (node (node (lf 936836693155217544) (lf 123156846370912) (lf 7453313361573549899818) (lf 936836693155217544)) (node (lf 7010591510958326464662) (lf 1080981569856733270) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248956297302) (lf 1004396185324437524) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1056891) (lf 7674728314962298044424) (lf 1056891) (lf 1056891))) (node (node (lf 3959660571) (lf 1008923977362178134) (lf 7674755362948341383224) (lf 3959660571)) (node (lf 516151) (lf 131953878499386) (lf 516151) (lf 516151)) (node (lf 942187) (lf 945860936248999974) (lf 942187) (lf 942187)) (node (lf 3260685) (lf 7674692288364302270476) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 9002902902068126203924) (lf 10000375941)) (node (lf 1351843) (lf 8265105194513416765456) (lf 1351843) (lf 1351843)) (node (lf 14027415749) (lf 9150593972437638709312) (lf 14027415749) (lf 14027415749)) (node (lf 16040911055) (lf 1004417079401119814) (lf 16040911055) (lf 16040911055))) (node (node (lf 11610988683) (lf 3195253) (lf 9002902910864219226148) (lf 11610988683)) (node (lf 103365704188044) (lf 864786797510000686) (lf 103365704188044) (lf 103365704188044)) (node (lf 16309215443) (lf 1004406080123928584) (lf 16309215443) (lf 16309215443)) (node (lf 13872496543863466033208) (lf 7748299118475156291592) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7748434236364146507923) (lf 1116999921649516590) (lf 7674755355251759988778) (lf 7748434236364146507923)) (node (lf 1581241) (lf 119858445107246) (lf 1581241) (lf 1581241)) (node (lf 67626072629275) (lf 972858889748545556) (lf 67626072629275) (lf 67626072629275)) (node (lf 2056383) (lf 9002956938666584981512) (lf 2056383) (lf 2056383))) (node (node (lf 51129237069837) (lf 7600761199080276983824) (lf 7674728343549600366652) (lf 51129237069837)) (node (lf 1153027620231151776) (lf 16643981384) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876069) (lf 891806191083634730) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 7748569336651822268428) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 6936723459416915230756) (lf 11208417415)) (node (lf 10847144912193109418018) (lf 1135001674567352348) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 131405666967755) (lf 1135026961187029064) (lf 131405666967755) (lf 131405666967755)) (node (lf 7718199347) (lf 1004421477716131914) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 3359103) (lf 7674647266661679644710) (lf 5301985295)) (node (lf 7583686673) (lf 16107536496) (lf 7583686673) (lf 7583686673)) (node (lf 14564237461) (lf 1098983321566609416) (lf 14564237461) (lf 14564237461)) (node (lf 8389615675) (lf 7969741112153366380552) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 16644333688) (lf 882803389674061874) (lf 5838921751)) (node (lf 138001260109995) (lf 8855301942174068244526) (lf 138001260109995) (lf 138001260109995)) (node (lf 1567305453124927516) (lf 882810541331480612) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8657969217) (lf 6567779557548658819084) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386137229) (lf 1080958478233501712) (lf 7674755369545411149892) (lf 103914386137229)) (node (lf 1459221259480481796) (lf 136355548954736) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6912794663) (lf 1098976173398417458) (lf 6912794663) (lf 6912794663)) (node (lf 3195179) (lf 7453223277486374420500) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 9002812830075578630164) (lf 1106053)) (node (lf 1237135) (lf 136349106503696) (lf 945864779573641286) (lf 1237135)) (node (lf 40136939708425) (lf 7896071256936496496698) (lf 40136939708425) (lf 40136939708425)) (node (lf 876619) (lf 105015977672764) (lf 876619) (lf 876619))) (node (node (lf 2885787659) (lf 3244381) (lf 6936804524210208047140) (lf 2885787659)) (node (lf 1400875) (lf 864776895194464284) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 9298140915524447191126) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712114419) (lf 122609640112210) (lf 16712114419) (lf 16712114419))) (node (node (lf 5436088337) (lf 1116999919636250640) (lf 7748569350945473429542) (lf 5436088337)) (node (lf 31339772796951) (lf 117659287601224) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571270) (lf 972882532268441612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566525) (lf 7969822176946659196936) (lf 8389566525) (lf 8389566525))) (node (node (lf 14563844233) (lf 1116999922857476160) (lf 9002857885863061717048) (lf 14563844233)) (node (lf 106115557073053) (lf 9298276001523035996206) (lf 106115557073053) (lf 106115557073053)) (node (lf 123709622460577) (lf 1098983323445657636) (lf 123709622460577) (lf 123709622460577)) (node (lf 3318163) (lf 7674647252368028483596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 846758099980615700) (lf 2483101701)) (node (lf 12953329821) (lf 981863889644355600) (lf 945870277131780176) (lf 12953329821)) (node (lf 12175328519691862294538) (lf 8265069192104676802624) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 1004418178778546244) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 3309923) (lf 7305793448880598712356) (lf 15944059559947)) (node (lf 8633913991695816810658) (lf 8265123215508996046876) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15101206673) (lf 630578720997998600) (lf 15101206673) (lf 15101206673)) (node (lf 16712130775) (lf 7305541231908302716936) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 136350985904248) (lf 9002839863767970807850) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 1080987067414872160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777879) (lf 882786897200971796) (lf 1777879) (lf 1777879)) (node (lf 1007727) (lf 7674737322161552801800) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 1008926174237950042) (lf 9002920936257845018680) (lf 6107389979)) (node (lf 1564855) (lf 113262583201856) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 972868785353195558) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 7674728317161321299980) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 909808494763917332) (lf 13221666949)) (node (lf 1351717) (lf 9150566924451595370512) (lf 1351717) (lf 1351717)) (node (lf 13960298692) (lf 9298276011418640646208) (lf 13960298692) (lf 13960298692)) (node (lf 1974385) (lf 972886377539240006) (lf 1974385) (lf 1974385))) (node (node (lf 10537279629) (lf 3342709) (lf 909817290856939556) (lf 10537279629)) (node (lf 7449468967) (lf 1008901985586118702) (lf 7449468967) (lf 7449468967)) (node (lf 16309182611) (lf 891787499385962504) (lf 16309182611) (lf 16309182611)) (node (lf 136905775554777) (lf 6567779555349635563528) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 151734014066692) (lf 13087801408) (lf 9002947950159027896362) (lf 151734014066692)) (node (lf 1531963) (lf 138550143057966) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1098983322371915796) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958111) (lf 6051198665889813790732) (lf 1958111) (lf 1958111))) (node (node (lf 51129237020685) (lf 8855139796094808195088) (lf 7674737350748855124028) (lf 51129237020685)) (node (lf 581699) (lf 136353267253326) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1004421475568648234) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 945832893736435724) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3293523) (lf 7748380198661611896868) (lf 1122313)) (node (lf 11745419399) (lf 9150368772665060474908) (lf 11745419399) (lf 11745419399)) (node (lf 131405666967695) (lf 1117024657037197384) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662547) (lf 1098989367538212938) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892722831) (lf 3506559) (lf 7453313359374526644262) (lf 13892722831)) (node (lf 167133284139024) (lf 100067101442102) (lf 167133284139024) (lf 167133284139024)) (node (lf 118761350267028) (lf 860277698176778252) (lf 118761350267028) (lf 118761350267028)) (node (lf 16980599003) (lf 7674611221371986198536) (lf 16980599003) (lf 16980599003))) (node (node (lf 1761431) (lf 16913031292) (lf 9002902918560800620594) (lf 1761431)) (node (lf 9224227824150619963546) (lf 963865983540854830) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 891802892548751396) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 7453223273088327909388) (lf 17249050849) (lf 17249050849))) (node (node (lf 846764701413228684) (lf 6715398548333900709904) (lf 7748569367438147846212) (lf 846764701413228684)) (node (lf 47834058006599) (lf 864791188845625398) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892519) (lf 882810542673657912) (lf 1892519) (lf 1892519)) (node (lf 3211569) (lf 738671708923527188) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 7453313349478921994260) (lf 1138823)) (node (lf 1826959) (lf 7896026197850478526480) (lf 1098987168514932806) (lf 1826959)) (node (lf 48933703852101) (lf 8265123232001670463546) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943787) (lf 891820491177246788) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 3318163) (lf 7674674287159932289060) (lf 5033517067)) (node (lf 10994736881380117200906) (lf 8265006121918684200988) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12396716473473078771784) (lf 8855446081551400173658) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16712114405) (lf 118753631895640) (lf 16712114405) (lf 16712114405))) (node (node (lf 88520417976457) (lf 1409091) (lf 945847187387596838) (lf 88520417976457)) (node (lf 65424767508503) (lf 136350985551944) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 1098955282677751820) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245757) (lf 7305757404690416893960) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14564139145) (lf 131952334995528) (lf 882806688208945208) (lf 14564139145)) (node (lf 864795044787617948) (lf 117659958689846) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1153045214564843680) (lf 860285396503117862) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211529) (lf 7231952416195958210572) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 7748515297854340235284) (lf 4630618117)) (node (lf 1843361) (lf 1134986279256653840) (lf 1098992666073071696) (lf 1843361)) (node (lf 13893197963) (lf 8265105220901695832128) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 107758515617860) (lf 7449927727) (lf 7449927727))) (node (node (lf 1206980094371930122) (lf 3244397) (lf 7969876235535350530084) (lf 1206980094371930122)) (node (lf 103915460059301) (lf 9150593952646429409308) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 860277697908342792) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 630578720796672008) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 878301994572759086) (lf 7748515309948968140842) (lf 10403094675)) (node (lf 1405189058732695606) (lf 1135039059036438640) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16711950553) (lf 909808493555867668) (lf 16711950553) (lf 16711950553)) (node (lf 2105595) (lf 909801897694150664) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 1117015863829921888) (lf 9002947957855609290808) (lf 14698127515)) (node (lf 4362575905) (lf 131954281152576) (lf 4362575905) (lf 4362575905)) (node (lf 1990887) (lf 122606687322150) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 7748524300655548481548) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 936830092528189460) (lf 2617319431)) (node (lf 1315106069256880132) (lf 9298167898639304491024) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13960249484) (lf 1080977167783411784) (lf 13960249484) (lf 13960249484)) (node (lf 16175194321) (lf 1098987173548294214) (lf 16175194321) (lf 16175194321))) (node (node (lf 11610988677) (lf 3449251) (lf 936838888621211684) (lf 11610988677)) (node (lf 131403384938639) (lf 12215222326) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056095482002) (lf 1004417075240370184) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283609) (lf 7305649318299359805448) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1220755) (lf 14631329882) (lf 7231952437086679138354) (lf 1220755)) (node (lf 94905178124558541550665754) (lf 8855256906177794457646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331868826) (lf 1004393987374891044) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658067577) (lf 7305577262904345001996) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127537679366701088780) (lf 11543904272) (lf 7748569363040101335100) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 138552827412566) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 1099000916034355242) (lf 1876165) (lf 1876165)) (node (lf 3326245) (lf 1098955282677727244) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205138888510980100) (lf 3473751) (lf 7231889378995314442276) (lf 9740205138888510980100)) (node (lf 15503515783) (lf 10469572636) (lf 15503515783) (lf 15503515783)) (node (lf 8781650092566125297862) (lf 8265105228598277226574) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315731) (lf 972891874627551295) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 878297594512916496) (lf 7674692302657953431590) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 1080963977670688822) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134154915709076) (lf 747674510333100044) (lf 134154915709076) (lf 134154915709076)) (node (lf 16846250203) (lf 6936777487219280986120) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 1116992774085738550) (lf 7969930286427460468786) (lf 14429642887)) (node (lf 68723839311931) (lf 8265069182209072152622) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 1004413778584485924) (lf 778319) (lf 778319)) (node (lf 17249018049) (lf 738667310877016076) (lf 17249018049) (lf 17249018049))) (node (node (lf 778267) (lf 8264925050528321617936) (lf 7969939303522319876164) (lf 778267)) (node (lf 98531217785703672605851654) (lf 8855301946572114755638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 972882535221231672) (lf 16577781927) (lf 16577781927)) (node (lf 3195187) (lf 7453232284685629177876) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 6789167512429386874900) (lf 155653)) (node (lf 1319055) (lf 105562780467216) (lf 7969903275824812474438) (lf 1319055)) (node (lf 1035945575865442498) (lf 1135007169977581622) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1974501) (lf 882808887433527356) (lf 1974501) (lf 1974501))) (node (node (lf 9731907719) (lf 3277145) (lf 7231925407792333471780) (lf 9731907719)) (node (lf 12416508041) (lf 131951865233436) (lf 12416508041) (lf 12416508041)) (node (lf 1712209) (lf 9298140911126400680014) (lf 1712209) (lf 1712209)) (node (lf 13724936103172250681444) (lf 122609505894480) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1140973577) (lf 878307490117713936) (lf 882796792604295206) (lf 1140973577)) (node (lf 837769598262853778) (lf 963875884916981824) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215052822) (lf 1004410478438940684) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084829) (lf 9002812823478508863496) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12416376969) (lf 927847087293972544) (lf 1098976173398655026) (lf 12416376969)) (node (lf 1423205656064114716) (lf 8265123225404600696878) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1843297) (lf 1004418176631062564) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 747674510131773452) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3522881) (lf 9002839851673342902292) (lf 1597579)) (node (lf 6509830173) (lf 7896071233846752313360) (lf 7969939306820854759498) (lf 6509830173)) (node (lf 12101460469257547055112) (lf 981890277923422272) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8389533797) (lf 1004413780731969604) (lf 8389533797) (lf 8389533797))) (node (node (lf 11476787339) (lf 3490145) (lf 7231970443788607258660) (lf 11476787339)) (node (lf 129205167038635) (lf 981870486714122268) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101206735) (lf 9150666047623862812768) (lf 15101206735) (lf 15101206735)) (node (lf 8121147495) (lf 134148203995228) (lf 8121147495) (lf 8121147495))) (node (node (lf 936828446616682632) (lf 13087637576) (lf 9002812842170206535722) (lf 936828446616682632)) (node (lf 135802102669491) (lf 1117005968829251662) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769417) (lf 860278798225293332) (lf 66526963769417) (lf 66526963769417)) (node (lf 140754468946108) (lf 846751502910849032) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 972878685320429704) (lf 1080977171206242382) (lf 7969885253729721565240) (lf 972878685320429704)) (node (lf 1564735) (lf 105565599039546) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 1004410480183771174) (lf 827427) (lf 827427)) (node (lf 3178765) (lf 7969822179145682452492) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 7748524305053594992660) (lf 10000343173)) (node (lf 319523) (lf 9150512881256066826256) (lf 319523) (lf 319523)) (node (lf 129206509461643) (lf 9150566950839874437184) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194287) (lf 909835982755938374) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940491) (lf 3482023) (lf 7748524313849688014884) (lf 9731940491)) (node (lf 103365704237220) (lf 11678351406) (lf 103365704237220) (lf 103365704237220)) (node (lf 12470512453668770955282) (lf 1004396184519131144) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528305946681) (lf 7231790284410349322248) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013756563) (lf 1008913530592428078) (lf 7969885246033140170794) (lf 12013756563)) (node (lf 1515703) (lf 11677532206) (lf 1515703) (lf 1515703)) (node (lf 51133398278219) (lf 945837291984273428) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 9002947931467330224136) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 6715317483540607893520) (lf 9002983986652628320312) (lf 14698373275)) (node (lf 869299194305118368) (lf 14630469704) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990851) (lf 882810541734133802) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 7969903243938975268876) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3244369) (lf 9002983966861419020308) (lf 13355786375)) (node (lf 1368103) (lf 864785696924631068) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 1135024762163740744) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679251) (lf 1004418179181199434) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 3219847) (lf 972867685640241188) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 14362706006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14161584277) (lf 1004421473286946824) (lf 14161584277) (lf 14161584277)) (node (lf 16711884985) (lf 6789149491433807593480) (lf 16711884985) (lf 16711884985))) (node (node (lf 10537312389) (lf 16107044931) (lf 9002857882564526833714) (lf 10537312389)) (node (lf 103916399583387) (lf 864786790799114286) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 860288694903832612) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034785) (lf 666609716838957068) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914386186381) (lf 963864887921655824) (lf 7453376426261984362564) (lf 103914386186381)) (node (lf 1459205866317692932) (lf 131956428636256) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1892455) (lf 1004418177570586674) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 6936714443421567451156) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3309881) (lf 7969759133148945661972) (lf 155659)) (node (lf 1269903) (lf 119856431841296) (lf 936857580318883910) (lf 1269903)) (node (lf 8486466157489704943750) (lf 8855446061760190873654) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 1004418178241675324) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3490139) (lf 7969795170742057713700) (lf 1138699)) (node (lf 1351817) (lf 819740898920677404) (lf 1351817) (lf 1351817)) (node (lf 62128917192783) (lf 9150666037728258162766) (lf 62128917192783) (lf 62128917192783)) (node (lf 1675407238955417700) (lf 972892974609006674) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5435957261) (lf 1080953530431176720) (lf 9002902911963730853926) (lf 5435957261)) (node (lf 8929061901273685835922) (lf 1116998272247857216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441649815) (lf 936825694683004940) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889558109) (lf 7453313342881852227592) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12416458901) (lf 1008911880586788928) (lf 7674692312553558081592) (lf 12416458901)) (node (lf 103916399599773) (lf 9298167915131978907694) (lf 103916399599773) (lf 103916399599773)) (node (lf 106390194929471084095537184) (lf 105014367060004) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3260675) (lf 9002776796880513089548) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3227973) (lf 7674692292762348781588) (lf 1089541)) (node (lf 10625756967207516209168) (lf 9298023783451228373008) (lf 9002983996548232970314) (lf 10625756967207516209168)) (node (lf 12175328519692063694914) (lf 1135012667535720512) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 200119438671978) (lf 1004417079266902084) (lf 200119438671978) (lf 200119438671978))) (node (node (lf 13624500363) (lf 3195235) (lf 7969840206738331500580) (lf 13624500363)) (node (lf 129204361715851) (lf 9298086840443081441308) (lf 129204361715851) (lf 129204361715851)) (node (lf 123709085573265) (lf 107764958093380) (lf 123709085573265) (lf 123709085573265)) (node (lf 7986667575) (lf 6789032397843495747592) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 123158389948512) (lf 7674674290458467172394) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1117010366875762774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549304248486510664) (lf 1004400583371014164) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1056887) (lf 7969876220142187741192) (lf 1056887) (lf 1056887))) (node (node (lf 6107144219) (lf 1080981569252753494) (lf 7748542339243313807416) (lf 6107144219)) (node (lf 516143) (lf 136351925076026) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 945847187588923430) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 7969840193544191967244) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3244363) (lf 7674755343157132083220) (lf 11074117765)) (node (lf 1368227) (lf 8855401004873196158992) (lf 1368227) (lf 1368227)) (node (lf 14027415693) (lf 9298167925027583557696) (lf 14027415693) (lf 14027415693)) (node (lf 16040911023) (lf 945864779774967878) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720901) (lf 3228021) (lf 7674755351953225105444) (lf 86321394720901)) (node (lf 1433647) (lf 95669054930990) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 882810539452432392) (lf 14430134419) (lf 14430134419)) (node (lf 13872528070710259286072) (lf 666607517815701512) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1220629) (lf 13087719478) (lf 7748569353144496685098) (lf 1220629)) (node (lf 16711688377) (lf 123156980039726) (lf 16711688377) (lf 16711688377)) (node (lf 104575551798932480008470554) (lf 1004421474092253204) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023663) (lf 972852292477452296) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569883) (lf 7895909104260166680592) (lf 7969876248729490063420) (lf 51131384569883)) (node (lf 1153027620231119008) (lf 16912449608) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 958565) (lf 1004411579963850794) (lf 958565) (lf 958565)) (node (lf 3522847) (lf 7969930265536739541004) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 7231871364596804927524) (lf 13355901063)) (node (lf 10847144907794593103878) (lf 95667980976156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912858300559) (lf 1080987063388209224) (lf 114912858300559) (lf 114912858300559)) (node (lf 111830139851395719213236274) (lf 111057050501194) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9731956875) (lf 3383707) (lf 9002812839971183280166) (lf 9731956875)) (node (lf 7583834129) (lf 16644407416) (lf 7583834129) (lf 7583834129)) (node (lf 16443449493) (lf 1098953083654496264) (lf 16443449493) (lf 16443449493)) (node (lf 8255135803) (lf 747672311108517896) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237139) (lf 16643981379) (lf 9002893911361545863218) (lf 1237139)) (node (lf 7010609527555859234970) (lf 9150449847353957941294) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492374438441861148) (lf 882795693293994020) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8657838145) (lf 6789140486433576091660) (lf 8657838145) (lf 8657838145))) (node (node (lf 6936696433977169445004) (lf 1116987275252531216) (lf 7969903274725300846660) (lf 6936696433977169445004)) (node (lf 1876165) (lf 138554572243056) (lf 1876165) (lf 1876165)) (node (lf 1958119) (lf 1098983324385181746) (lf 1958119) (lf 1958119)) (node (lf 3244331) (lf 7674584206371291693076) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 6936804515414115024916) (lf 1138821)) (node (lf 1564823) (lf 138548129792016) (lf 9002956972751445442630) (lf 1564823)) (node (lf 48933703852103) (lf 8265006138411358617658) (lf 48933703852103) (lf 48933703852103)) (node (lf 876587) (lf 103360469106748) (lf 876587) (lf 876587))) (node (node (lf 5033271307) (lf 3277149) (lf 7231952429390097743908) (lf 5033271307)) (node (lf 58827831861259) (lf 7600923335263932383260) (lf 58827831861259) (lf 58827831861259)) (node (lf 53331750363153) (lf 8855446079352376918102) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980549875) (lf 1098993765584724050) (lf 16980549875) (lf 16980549875))) (node (node (lf 82209907356971112272592904) (lf 13087506460) (lf 7969930279830390702118) (lf 82209907356971112272592904)) (node (lf 65424767508531) (lf 119858310889544) (lf 65424767508531) (lf 65424767508531)) (node (lf 8191327264458147414166) (lf 972854491702034444) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329235005) (lf 828737104401334280) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14564139157) (lf 117660831105096) (lf 7305793459875714990136) (lf 14564139157)) (node (lf 139101174472877) (lf 102266795671606) (lf 139101174472877) (lf 139101174472877)) (node (lf 1153045214564909264) (lf 1098968476817285156) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326211) (lf 801717705660317708) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 9002857866071852417044) (lf 4630585349)) (node (lf 15100813469) (lf 1008885487811231760) (lf 9002956978249003581520) (lf 15100813469)) (node (lf 99740291233317385788735498) (lf 8855365002464456196160) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211047) (lf 972885278027612228) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559941) (lf 3342691) (lf 7453367401470543560740) (lf 15944059559941)) (node (lf 8633859947400709554314) (lf 8855419025868775440412) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174948497) (lf 1004379691844468744) (lf 16174948497) (lf 16174948497)) (node (lf 16712130743) (lf 7674476113383164837896) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 136352529481848) (lf 7231970447087142141994) (lf 5570256915)) (node (lf 1515577) (lf 1117015864433901664) (lf 1515577) (lf 1515577)) (node (lf 136904298930391) (lf 1004410478975811604) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007711) (lf 7969885227341442498568) (lf 1007711) (lf 1007711))) (node (node (lf 10537361555) (lf 1008926176385433690) (lf 7748569360841078079544) (lf 10537361555)) (node (lf 1564847) (lf 117660629778496) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 1004421475300212774) (lf 1876163) (lf 1876163)) (node (lf 3195157) (lf 7969876222341210996748) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 9002920916466635718676) (lf 13221798021)) (node (lf 160531180961796) (lf 9298140877041540218896) (lf 160531180961796) (lf 160531180961796)) (node (lf 114362766885004) (lf 963883575726948424) (lf 114362766885004) (lf 114362766885004)) (node (lf 925807) (lf 1004421477447696454) (lf 925807) (lf 925807))) (node (node (lf 11611021453) (lf 3252619) (lf 9002920925262728740900) (lf 11611021453)) (node (lf 96218744414351) (lf 1080959579624177710) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361377491) (lf 1004411577682149384) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130777) (lf 6789140484234552836104) (lf 16712130777) (lf 16712130777))) (node (node (lf 1243008891726479364) (lf 1597512) (lf 972870984175124522) (lf 1243008891726479364)) (node (lf 33539064487979) (lf 6863008546213539004462) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407790235) (lf 1098959680724262932) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958079) (lf 6789068428839538032652) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569877) (lf 9150287701274697891856) (lf 7969885255928744820796) (lf 51131384569877)) (node (lf 614467) (lf 138552290541646) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 105014769713194) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 9002956940865608237068) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133315338245) (lf 3342675) (lf 7969741127546529169444) (lf 40133315338245)) (node (lf 15503581351) (lf 100066027552796) (lf 15503581351) (lf 15503581351)) (node (lf 131405532717255) (lf 1135039055815114824) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 1099000918181838922) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 3539327) (lf 7674674288259443916838) (lf 11745222795)) (node (lf 1466419) (lf 927841590339813430) (lf 1466419) (lf 1466419)) (node (lf 134154915823764) (lf 738667311078342668) (lf 134154915823764) (lf 134154915823764)) (node (lf 16980598971) (lf 7969759126551875895304) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 864791194952532022) (lf 909824987438334002) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 1008901980485648430) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 1004411579561197604) (lf 794719) (lf 794719)) (node (lf 17249050817) (lf 7674584201973245181964) (lf 17249050817) (lf 17249050817))) (node (node (lf 846763051944411276) (lf 7084333429808762830864) (lf 7969930296323065118788) (lf 846763051944411276)) (node (lf 56630151028807) (lf 7600923349557583544374) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911047) (lf 1004410481391730744) (lf 16040911047) (lf 16040911047)) (node (lf 3244337) (lf 9002749779680795328532) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 7674674278363839266836) (lf 1204359)) (node (lf 8191210140627507527822) (lf 8855256889685120040976) (lf 7748569370736682729546) (lf 8191210140627507527822)) (node (lf 44535120437257) (lf 9298167921729048674362) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846250187) (lf 891820484734795844) (lf 16846250187) (lf 16846250187))) (node (node (lf 9597722763) (lf 3375457) (lf 7748461263454904713252) (lf 9597722763)) (node (lf 102816082665643) (lf 9150449837458353291292) (lf 102816082665643) (lf 102816082665643)) (node (lf 12396644407632502259728) (lf 9150593986731289870426) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16980549861) (lf 122610042765400) (lf 16980549861) (lf 16980549861))) (node (node (lf 114908697043081) (lf 1597612) (lf 972868785151868966) (lf 114908697043081)) (node (lf 30239992635415) (lf 138550008840264) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 1099000914021089292) (lf 1777753) (lf 1777753)) (node (lf 141304224719037) (lf 7453331357280361742344) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 828750302433935496) (lf 136350381572168) (lf 9002893914660080746552) (lf 828750302433935496)) (node (lf 1135012671898730668) (lf 123157516910646) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 9445746397715736690848) (lf 860288695038050342) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3227913) (lf 7305739392490930634764) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 882786896999645204) (lf 2483200005)) (node (lf 12953329809) (lf 7896134284241535614992) (lf 9002984000946279481426) (lf 12953329809)) (node (lf 15772377291) (lf 8855401031261475225664) (lf 15772377291) (lf 15772377291)) (node (lf 7449731119) (lf 122608700588100) (lf 7449731119) (lf 7449731119))) (node (node (lf 1206980094170578948) (lf 3260781) (lf 882795693092667428) (lf 1206980094170578948)) (node (lf 95119232770189) (lf 9298167905236374257692) (lf 95119232770189) (lf 95119232770189)) (node (lf 63228026183699) (lf 738665112055087112) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781943) (lf 9002641686692668473352) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 878304193596047406) (lf 7969876238833885413418) (lf 12013707411)) (node (lf 171531867463734) (lf 1135043457082949752) (lf 171531867463734) (lf 171531867463734)) (node (lf 1843417) (lf 909808494965243924) (lf 1843417) (lf 1843417)) (node (lf 2105591) (lf 9002920909869565952008) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 1117015865977405536) (lf 7969939296925250109496) (lf 12550627475)) (node (lf 4362543137) (lf 136352327729216) (lf 4362543137) (lf 4362543137)) (node (lf 1892547) (lf 1098983323579875366) (lf 1892547) (lf 1892547)) (node (lf 3326229) (lf 7969885229540465754124) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 9002947938064399990804) (lf 4764803079)) (node (lf 1315106069256880132) (lf 9150666003643397701648) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1695823) (lf 1117005965339246664) (lf 1695823) (lf 1695823)) (node (lf 17248952529) (lf 1098987168514957382) (lf 17248952529) (lf 17248952529))) (node (node (lf 11611119757) (lf 3473785) (lf 9002947946860493013028) (lf 11611119757)) (node (lf 855780147877691534) (lf 12483657786) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564352197) (lf 945830694914506760) (lf 14564352197) (lf 14564352197)) (node (lf 16712114393) (lf 7674584199774221926408) (lf 16712114393) (lf 16712114393))) (node (node (lf 10537312403) (lf 15033720928) (lf 7674674294856513683506) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 9150404811357684154414) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331803290) (lf 860280998322323492) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8658067569) (lf 7453151215494289850380) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280084) (lf 819749699845537808) (lf 7969930291925018607676) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 123159932829786) (lf 1663171) (lf 1663171)) (node (lf 1876133) (lf 882810542271004722) (lf 1876133) (lf 1876133)) (node (lf 3162407) (lf 6125057704176870785044) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188989884648439812) (lf 3490135) (lf 7453250307880231714852) (lf 1188989884648439812)) (node (lf 8486322024707295297670) (lf 113260167282716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8191291231262545068174) (lf 8855401038958056620110) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315699) (lf 972891881539829840) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 9663963152) (lf 7305793449980110340134) (lf 13892968591)) (node (lf 102816619585683) (lf 1116992774689718326) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 860285394758287372) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 7231925392399170682888) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 981891933633462330) (lf 936846585202606130) (lf 14429905047)) (node (lf 68723570860061) (lf 9150512897748741242926) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 936853736860024868) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 9002749775282748817420) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 9150368766067990708240) (lf 945863680062013508) (lf 188431)) (node (lf 98531217821732469624815622) (lf 9150449851752004452406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 1004421476508172344) (lf 15503777959) (lf 15503777959)) (node (lf 3277107) (lf 7674593213570546450452) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 286725) (lf 3178809) (lf 6936741465019331723284) (lf 286725)) (node (lf 1564833) (lf 9664266256) (lf 9002920943954426413126) (lf 1564833)) (node (lf 963883583311200390) (lf 8265069186607118663734) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2040037) (lf 891816086688284732) (lf 2040037) (lf 2040037))) (node (node (lf 1122439) (lf 3342681) (lf 7453286336677250744356) (lf 1122439)) (node (lf 1515687) (lf 136349911810076) (lf 1515687) (lf 1515687)) (node (lf 53331750412361) (lf 8855446074954330406990) (lf 53331750412361) (lf 53331750412361)) (node (lf 13724936103172250681444) (lf 1098992666073096272) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1140957193) (lf 927831143100301328) (lf 9002893904764476096550) (lf 1140957193)) (node (lf 1089973376620322978) (lf 981890283426496576) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 119311441748167) (lf 891789698409218060) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732084797) (lf 6936804508817045258248) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14563860617) (lf 927848738507571264) (lf 7231970454783723536440) (lf 14563860617)) (node (lf 106115557187757) (lf 9150566940944269787182) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332555800657) (lf 972882533879054372) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195139) (lf 9002758782482003574796) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3547567) (lf 7231970434992514236436) (lf 1335443)) (node (lf 4362346513) (lf 8043645186436697161744) (lf 945866978596896842) (lf 4362346513)) (node (lf 12101460473106039095304) (lf 1008911876090298432) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1639378441600843876) (lf 936856480001851455) (lf 1639378441600843876) (lf 1639378441600843876))) (node (node (lf 13624270987) (lf 3514795) (lf 7305757420083579682852) (lf 13624270987)) (node (lf 129204227498123) (lf 1008892084880998428) (lf 129204227498123) (lf 129204227498123)) (node (lf 16174948559) (lf 9298240000213807661152) (lf 16174948559) (lf 16174948559)) (node (lf 8121147479) (lf 134155384815708) (lf 8121147479) (lf 8121147479))) (node (node (lf 936836693155233932) (lf 113261241720910) (lf 6936804527508742930474) (lf 936836693155233932)) (node (lf 100617327796375) (lf 981902378054402134) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900407449987498056) (lf 747678908379611156) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 139105000128700) (lf 9002857859474782650376) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 972878685320413320) (lf 1117005968225271886) (lf 891813887463702584) (lf 972878685320413320)) (node (lf 532543) (lf 12482838586) (lf 532543) (lf 532543)) (node (lf 876647) (lf 1004411579695415334) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 828739303424589836) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3490121) (lf 7969885233938512265236) (lf 11074084997)) (node (lf 352291) (lf 9298086833846011674640) (lf 352291) (lf 352291)) (node (lf 129207314768011) (lf 9298140903429819285568) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943823) (lf 1004413780866187334) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293049483) (lf 3391859) (lf 7969885242734605287460) (lf 95118293049483)) (node (lf 95119165653132) (lf 819750801236213806) (lf 95119165653132) (lf 95119165653132)) (node (lf 102158438020456222074355730) (lf 1004403881100640264) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259515480) (lf 7453151213295266594824) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14161240211) (lf 1080971124630487086) (lf 891806190882308138) (lf 14161240211)) (node (lf 16711622839) (lf 113261375242286) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978123) (lf 1004418175557320724) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056431) (lf 7969939270536971042824) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 7084252365015470014480) (lf 1098979471933538360) (lf 8043618171440365453450)) (node (lf 1153027620231151800) (lf 15033172040) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 882798991828877354) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 909804096717406220) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3260753) (lf 1098959680724238356) (lf 11208351879)) (node (lf 56628540137479) (lf 94568469561372) (lf 56628540137479) (lf 56628540137479)) (node (lf 100949364644899552838074382) (lf 1008926169741606984) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679219) (lf 972888583004946506) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723147) (lf 3391869) (lf 9002983975657512042532) (lf 5301723147)) (node (lf 4362461201) (lf 14631141466) (lf 4362461201) (lf 4362461201)) (node (lf 16443400341) (lf 74773166784520) (lf 16443400341) (lf 16443400341)) (node (lf 9445854497302812229816) (lf 6936723444023752441864) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1237015) (lf 16107724912) (lf 7674728338052042227762) (lf 1237015)) (node (lf 138001394393259) (lf 7896071250339426730030) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057693) (lf 1004403882979688484) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034753) (lf 9002677717688710758412) (lf 8658034753) (lf 8658034753))) (node (node (lf 88521223348365) (lf 981879286431170576) (lf 7674737355146901635140) (lf 88521223348365)) (node (lf 11953940559313576148996) (lf 136354475212896) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927719) (lf 972882534818578482) (lf 7449927719) (lf 7449927719)) (node (lf 3326247) (lf 7231862348601457147924) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 9002776801278559600660) (lf 286739)) (node (lf 1564827) (lf 123154966773776) (lf 9002947965552190685254) (lf 1564827)) (node (lf 44535120453701) (lf 9298167919530025418806) (lf 44535120453701) (lf 44535120453701)) (node (lf 909419) (lf 972882535489667132) (lf 909419) (lf 909419))) (node (node (lf 1006739467) (lf 3178845) (lf 801730899799851044) (lf 1006739467)) (node (lf 1515657) (lf 8264979100320919928860) (lf 1515657) (lf 1515657)) (node (lf 53331750412305) (lf 8265123247394833252438) (lf 53331750412305) (lf 53331750412305)) (node (lf 1675407239156768868) (lf 1004421478253002834) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 2214731785) (lf 1080971122617221136) (lf 909818390368567334) (lf 2214731785)) (node (lf 1499191) (lf 1135012670757371968) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 945832893065191436) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658067549) (lf 7674674271766769500168) (lf 8658067549) (lf 8658067549))) (node (node (lf 14563942549) (lf 1008913531800387648) (lf 7969840217733447778360) (lf 14563942549)) (node (lf 139100906021037) (lf 9150666020136072118318) (lf 139100906021037) (lf 139100906021037)) (node (lf 106390194929471084095471648) (lf 90166329573412) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3285391) (lf 7231925394598193938444) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3260741) (lf 7748479269057321205780) (lf 872488965)) (node (lf 1319069) (lf 927820693310603280) (lf 1098989367538188362) (lf 1319069)) (node (lf 12175256455500754599946) (lf 7896134310629814681664) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 200119438622820) (lf 945863686705791044) (lf 200119438622820) (lf 200119438622820))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 846766896073637924) (lf 7453250302387237781643)) (node (lf 129205167022219) (lf 8043744272225569259548) (lf 129205167022219) (lf 129205167022219)) (node (lf 132505178595473) (lf 118760074371160) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712130803) (lf 6936606350433440595976) (lf 16712130803) (lf 16712130803))) (node (node (lf 1543675923) (lf 131952939393136) (lf 7969822195638356869162) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 1135024765385277526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 1004403881905946644) (lf 15101272279) (lf 15101272279)) (node (lf 1056879) (lf 882780299929878536) (lf 1056879) (lf 1056879))) (node (node (lf 6107127827) (lf 1117010366271782998) (lf 7969903268128231079992) (lf 6107127827)) (node (lf 1581247) (lf 138550948364346) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 1004418176765280294) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 846753701934104588) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3260747) (lf 7748542319452104507412) (lf 13221601413)) (node (lf 1400995) (lf 9150548910053085855760) (lf 1400995) (lf 1400995)) (node (lf 13624713357) (lf 9150666030031676768320) (lf 13624713357) (lf 13624713357)) (node (lf 16040714415) (lf 1004418178912763974) (lf 16040714415) (lf 16040714415))) (node (node (lf 95117487743109) (lf 3277173) (lf 7748542328248197529636) (lf 95117487743109)) (node (lf 3154468903) (lf 963865989312331822) (lf 3154468903) (lf 3154468903)) (node (lf 16309248211) (lf 882780300131205128) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710125068344) (lf 9002677715489687502856) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1243008891726479364) (lf 13087752250) (lf 7969930282029413957674) (lf 1243008891726479364)) (node (lf 16711688377) (lf 131953073193006) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961242) (lf 81370236551188) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023647) (lf 9002983960264349253640) (lf 2023647) (lf 2023647))) (node (node (lf 51129505521677) (lf 8043483056850111528976) (lf 882808887232200764) (lf 51129505521677)) (node (lf 1597507) (lf 123159127523406) (lf 1597507) (lf 1597507)) (node (lf 827461) (lf 1004418177033715754) (lf 827461) (lf 827461)) (node (lf 3277089) (lf 936825694481678348) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13356032135) (lf 3227987) (lf 7453232293481722200100) (lf 13356032135)) (node (lf 10847144912192639614982) (lf 7084333436405832597532) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405666967751) (lf 1117015860944044104) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577896691) (lf 122609103241290) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956871) (lf 3408255) (lf 6936804525309719674918) (lf 9731956871)) (node (lf 167133284139054) (lf 16912842876) (lf 167133284139054) (lf 167133284139054)) (node (lf 16443285653) (lf 1099000913752653832) (lf 16443285653) (lf 16443285653)) (node (lf 16980599027) (lf 6789167505832317108232) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237127) (lf 16644595832) (lf 7674737345251296985138) (lf 1237127)) (node (lf 9224227824150620029098) (lf 9298023799943902789678) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1567320846287716380) (lf 1004410480049553444) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 17249050873) (lf 7231862344203410636812) (lf 17249050873) (lf 17249050873))) (node (node (lf 720662262378037388) (lf 1135001673762045968) (lf 909834883042984004) (lf 720662262378037388)) (node (lf 1613957) (lf 138555109113976) (lf 1613957) (lf 1613957)) (node (lf 2023655) (lf 1098976173398679602) (lf 2023655) (lf 2023655)) (node (lf 3309867) (lf 7748371182666264117268) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 7231952420594004721684) (lf 1204357)) (node (lf 1826967) (lf 7084369458605781860368) (lf 972886377337913414) (lf 1826967)) (node (lf 44535120453641) (lf 9150449853951027707962) (lf 44535120453641) (lf 44535120453641)) (node (lf 7181262891) (lf 1098981670956818492) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885804043) (lf 3293533) (lf 7305739405685070168100) (lf 2885804043)) (node (lf 10994736881380318601250) (lf 7896071240443822080028) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62127843385361) (lf 9298167937122211463254) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104933028069) (lf 1099000918718709842) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 79724190736521) (lf 1409059) (lf 936839988132839462) (lf 79724190736521)) (node (lf 31339772698647) (lf 123156845822024) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 76972190040076) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389369917) (lf 9002839845076273135624) (lf 8389369917) (lf 8389369917))) (node (node (lf 14563942537) (lf 123156241842248) (lf 7674728341350577111096) (lf 14563942537)) (node (lf 139101174472861) (lf 105565330604086) (lf 139101174472861) (lf 139101174472861)) (node (lf 1013431976446263456) (lf 1099000915631702052) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3350935) (lf 9002812825677532119052) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 7453367392674450538516) (lf 1409392645)) (node (lf 1319057) (lf 1080943082922901520) (lf 972891874896052304) (lf 1319057)) (node (lf 14698537163) (lf 9150512907644345892928) (lf 14698537163) (lf 14698537163)) (node (lf 7584211023) (lf 1004421477313478724) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887580933094851559428) (lf 3178861) (lf 7674728330355460833316) (lf 9887580933094851559428)) (node (lf 8633913990596238000266) (lf 9150566931048665137180) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353681) (lf 666607518017028104) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577880279) (lf 7748263089678137262088) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 11678277678) (lf 7674692304856976687146) (lf 5570453523)) (node (lf 66524816023607) (lf 1135030262943416416) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272279) (lf 891794096455729172) (lf 15101272279) (lf 15101272279)) (node (lf 974943) (lf 891787499184635912) (lf 974943) (lf 974943))) (node (node (lf 10537361547) (lf 1080983768276009050) (lf 7969930289725995352120) (lf 10537361547)) (node (lf 1581121) (lf 119859653066816) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 105014501277734) (lf 1876131) (lf 1876131)) (node (lf 3227925) (lf 9002893890470824935436) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7231862348606289805445) (lf 3408207) (lf 7748569341049868779540) (lf 7231862348606289805445)) (node (lf 160535408844834) (lf 8855446040869469945872) (lf 160535408844834) (lf 160535408844834)) (node (lf 13960298636) (lf 981897974504865864) (lf 13960298636) (lf 13960298636)) (node (lf 1056881) (lf 108858027245638) (lf 1056881) (lf 1056881))) (node (node (lf 95118293049477) (lf 3375481) (lf 7748569349845961801764) (lf 95118293049477)) (node (lf 131403384971431) (lf 1116988376643207214) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092909203) (lf 909801897895477256) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130745) (lf 6936714436824497684488) (lf 16712130745) (lf 16712130745))) (node (node (lf 151734483853316) (lf 13826023502) (lf 9002983978956046925866) (lf 151734483853316)) (node (lf 67623924949035) (lf 7084369475098456277038) (lf 67623924949035) (lf 67623924949035)) (node (lf 1126021967331868874) (lf 1099000914557960212) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445859000902036996286) (lf 6936642381429482881036) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569869) (lf 9297861653864642740240) (lf 7674755365147364638780) (lf 51131384569869)) (node (lf 680003) (lf 123159664394326) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 93464864456746) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 972854491500707852) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1188959098322862084) (lf 3359063) (lf 747687704271306788) (lf 1188959098322862084)) (node (lf 12282290311) (lf 102265050841116) (lf 12282290311) (lf 12282290311)) (node (lf 113813078204559) (lf 1135043453861691464) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 945870276460675135) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 94568939913232) (lf 7969822193439333613606) (lf 13892706443)) (node (lf 11289920815357227327522) (lf 963870387358842934) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1098997070428668052) (lf 1004392886252634124) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16846315739) (lf 765686709618032648) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 878307492667850806) (lf 9002920932959310135346) (lf 14429642899)) (node (lf 1548349) (lf 1080959575597318190) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 909832139095752740) (lf 778331) (lf 778331)) (node (lf 17249018097) (lf 7748371178268217606156) (lf 17249018097) (lf 17249018097))) (node (node (lf 846764701413179532) (lf 783705504831881232) (lf 936856480807256132) (lf 846764701413179532)) (node (lf 98531217821735768226848834) (lf 7896071254737473241142) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911015) (lf 1004411580903374904) (lf 16040911015) (lf 16040911015)) (node (lf 3326257) (lf 6789149498030877360148) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 7748461254658811691028) (lf 1335431)) (node (lf 1318945) (lf 9150422809263519252496) (lf 7969930299621600002122) (lf 1318945)) (node (lf 48933166948361) (lf 9298276008120105762874) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846250155) (lf 1004411581708681284) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 3408225) (lf 7969822192339821985828) (lf 10403029131)) (node (lf 96218878664843) (lf 9298023790048298139676) (lf 96218878664843) (lf 96218878664843)) (node (lf 12396716465226540187664) (lf 9298167939321234718810) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1135043461982863588) (lf 1098997069152944216) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 114909770817677) (lf 105564660326464) (lf 9002983976757023670310) (lf 114909770817677)) (node (lf 65424633258007) (lf 963883581498376270) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348809) (lf 860277698713649172) (lf 53332287348809) (lf 53332287348809)) (node (lf 140754468946164) (lf 7674692286165279014920) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 972865490509791368) (lf 136352529055816) (lf 7453376419664914595896) (lf 972865490509791368)) (node (lf 1135012671898730652) (lf 131953610063926) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 843877) (lf 860290894061338662) (lf 843877) (lf 843877)) (node (lf 3260681) (lf 7453313345080875483148) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 9002893894868871446548) (lf 4630683653)) (node (lf 15100813457) (lf 8043708236831480463376) (lf 1098993765584699474) (lf 15100813457)) (node (lf 14698504331) (lf 9150548936441364922432) (lf 14698504331) (lf 14698504331)) (node (lf 16175194347) (lf 1098986074036666436) (lf 16175194347) (lf 16175194347))) (node (node (lf 1206980094371930116) (lf 3309933) (lf 9002893903664964468772) (lf 1206980094371930116)) (node (lf 103915460059277) (lf 9150666010240467468316) (lf 103915460059277) (lf 103915460059277)) (node (lf 12470512453668972421186) (lf 1004392885984198664) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577650871) (lf 6051198663690790535176) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 864786796906020910) (lf 882798991627550762) (lf 14161191059)) (node (lf 171531867521081) (lf 100067235512366) (lf 171531867521081) (lf 171531867521081)) (node (lf 2040025) (lf 1004413777510744084) (lf 2040025) (lf 2040025)) (node (lf 2105583) (lf 7748569334452799012872) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 1117024659922944112) (lf 945857082992246840) (lf 14698111123)) (node (lf 8657575993) (lf 138551351017536) (lf 8657575993) (lf 8657575993)) (node (lf 1892515) (lf 1098969576328912934) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 891789698207891468) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 945837291782946836) (lf 4765048839)) (node (lf 11611185285) (lf 9298239956233342550032) (lf 11611185285) (lf 11611185285)) (node (lf 44535523139655) (lf 1135020364117164104) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541456) (lf 1099000917913403462) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 6346382602072256233604) (lf 3506553) (lf 7969939285930133831716) (lf 6346382602072256233604)) (node (lf 1071961176664260774) (lf 12886310976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443449555) (lf 1004418174752014344) (lf 16443449555) (lf 16443449555)) (node (lf 16712114361) (lf 7969732104954111623176) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537312389) (lf 15033983072) (lf 9002839868166017318962) (lf 10537312389)) (node (lf 103916399648939) (lf 9297978763947629002798) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956382669815962) (lf 1004396186398179364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 7674512144379207122956) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280076) (lf 864785696119324688) (lf 936852082760745020) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 131956025983066) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 882803389875388466) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 6272631656766815633428) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188989885118226438) (lf 3178841) (lf 7674611236765148987428) (lf 1188989885118226438)) (node (lf 12416508069) (lf 117658213859356) (lf 12416508069) (lf 12416508069)) (node (lf 8781650092566125297806) (lf 9298122896727891165262) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16309182643) (lf 972891875097378896) (lf 16309182643) (lf 16309182643))) (node (node (lf 7600842263877932630150) (lf 10939924496) (lf 7453367402570055188518) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 1135007173199233078) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106587207) (lf 860290892316508172) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 7305712368694143107080) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659209) (lf 1135014320964337722) (lf 9002947954557074407474) (lf 10134659209)) (node (lf 68723839311901) (lf 8265105211006091182126) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827035) (lf 936838888822538276) (lf 1827035) (lf 1827035)) (node (lf 17248952513) (lf 6789149493632830849036) (lf 17248952513) (lf 17248952513))) (node (node (lf 86441664369572614215221262) (lf 9297942718657935556624) (lf 972885277826285636) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 9298023804341949300790) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712081639) (lf 101161445851192) (lf 16712081639) (lf 16712081639)) (node (lf 3309875) (lf 7969741118750436147220) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p37816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4922186c25106190c1e12883068617094418542b9849e0ae2206c3db081910261ed8408880b0f6c202440787b6101a289c5810a2514562c08514878f0ebc1e343c9875e0f221e2c3af0789157e2bf855e8ab715fc2ad45598afe15622aec57f0ab9165e2be85968b2b15f42ca459b8afa166a9b6c3db26d94cf6127933c872f08cc1cb528d8b024a320fbc25103ed4a7e1d9929ea70f176434f538591921a2a9c1c29f00554e0601f83e8a62704cc98947bb91361eec0a9537f8b761a7a43ec8a710f9201646d8804a6fb0a741b6537b846e04a29bcc1b903d94dde41888d0a6eb04c4989537384720f2a9b8d31711a14dbe3ab82db04394db603785fd08194dae07c80f500550fa61e883e8a6d315d43b6858ca6cf06ac0ee47c5844a22a40ee88270f894d9611b819ca6c71bd41b745918aea16429b0c6410c7e17229afc3b302e20caa9aec6c726b7228446cc8db11b13aa69ad935d03aa075c754535d9d9a074475d535b9d863abc0e98f24a6b304ac41453578e7a1d1438f531387a200fc0a9931307d14d561ee86210b910dc61d88370a6a70804105819c8fe3206c3f85351a69e17ee117820b03e117de2fd85f70ead0be612482f8a69f08bc0ce534d85d62db29a5c6f506e14b5e3b892d6a6931dd41e447a191361e829a3c23703494d160b88330a6870f6c2f8840886e70ec41b9534187621bd41b9533f837207ca99ec621015a0ada171c3b505c54cee1d782330789098e12585e104c54ce6999829aa66f0b7c99ac64d0c921722296c4ff0a590a6e123809305350f363c083cc88d71124235845aa66749a43d25331821a0444756532f8eba1c62996c1730a2d4cae1d886710cea0dd2994c03b263d4c9e100820b033d4c96123809b05354c8e12582c126294c8633984f2a63f173c1f54831913620c298ec2010416069298dc5e10d3d4c66099803d251e4a1e9438152a62f226c3dd5315809a098a989c8330f7b206c3de53118f0209041e54397872e4c3e3ba83caa61b1d841e0530b8aea1da424c858ea613024c96052658b9a4992983d2690fa14c1632c90b6a607199c098815305f204ac3d95301a5da1dbc3ab46e3847e4baa36bc6d70dc61d5a3fcc09b053104ae47187f8824b04ac1028124824708dc0798122a5ff17442e690be834f17342e791f88347068c10181a687cf052426d432187560c8203cc03507ce01e497ec79b10554bee01a802f1f654be601a83e6a5ef0f6c03480fd0819448e123824922454bd6015924f06020cba979c58124a200ac0da821c83b715d42c781db25e3227c3e0c8e90f814bbe0b981a4a5db1bc437785c8a5d703c409452e98c321942973c3af07994b9611e812a88ff160c07e847ea5c71bdc267855aa5c3208c452c8a711494b7e025813900554b760b882390686069296dc6ed03660d6a96cc3b10dfa4b5e31f87568b3315f42cc52d584820f320fbc67f02920c220fac1f5040207da95cc5ad257218ba969c5eb00be0ff2968c0a90b7e16f42dc82b9037a00aa967c25900f64b363e9879b91ca1e6a3c9c6450cbd096e12d87d90f2620c42ed91990bba0f4484f80410b960faa12dc5db2332177484f80410486172c12d52cb80ba01f2964c7710e3d4b1e12c862d258b22ec3ea52c38e2218ba960c02f021202e295fc78510514af631592bb8b5a4ae645b88e311554ade388868c84bb090c01c825ca56b184c31552b38c2a18aa958c7130c594abe11c81a0a55b08bc0d052ab81be078c0f3821ca5531f7445b52a787ce18bc952c82d1177235445d411b83d2046c06f52a3859e44ba950c7130d191e3e3c788cf0d194a7e35f817d065d4a6604f9298909321244718828a53b041c789529b9092238c3e85299813a4a5e0c5817f04394a562e9803f07d54a4e33e86ff06154a460998154a51f175412e528d8d7e05f428b528b844a07fc2c687c711da2272944c155250f1f5c3dcc8c30f714a1642488e30f494a0e36886d90ead4a060e980bea4ff129c93ec6430cbd49ee102820305c61d3419852798c8a0b8a93bc6f30ab549d605080de8b3b15f42ce52738c1618c636a86e10ead18b631885a10c5949c60c6926f83020872936c6130c5d496e2e486510ce21d5a003c007000a496a09cc13b0272087223fc64f08fd0b861da82e08e53160c32784828e4f1c9c39d8728932309444c8525b8cce0be23f3c58308fd1e5e3cb87e6907b226c41e47e9a4b61fa2935c8c9106b238c42447858f0a20d283ec6150c2641f2934c8e30fd1499e00380030c2a0a62932c7130c5d21c60b9821c906f1e3c43847fd8f1e1ff23c4c789106d498e2f19252a4c3213446a886e8fbf1f7c47287faa4bf21443f7525d9092496e47188b6a4b323943ef52578bb2176c85f42dd876a0b72428c79310a149563ef88e50fd51f7647187dc8fdb23543f652538496098a3d8c8c50f61033611880cd03dd49460bb817b0055493e0bc8175005549360b7816d00550f2e1d783caa49704f418452498e861cfc14f82e0932304f433a8308928f080c10581f2921f081410681f284b3090c12c4905849a16ec17f827c91f723ec4c8890505d6250247dc8fb128e0b9c48748fb85d20bb447d524780ce01ac10e49fd85d20bb44fe43e587a20f92922d245248e00bc0198f52a48f491475f80391d5149160188037007a3aaa921c22b0781) (ReplayFast.packedGroup 6 0x84c102822506ee0a0c14482c7033a02c40a681e0a7c7147c9c7c3f30d5a05ac28246ab97d6159c3af822506ee25b44b4877f070e2eb431d938f179518ee37581ab0752159c3af82250aea227444f880f0f82230c1ae835b03ba077c38c92ab0126185433381310c5622dc934812b0f9e0a6417c86ab0c7622ba18fca8717de229c5f3831f177a0bb4509938581aa2ef41768a13265f0ba45a892e581e22e860458635846e048218fc387175a0c7c31a8a1301aa022c9724635870e2eb437581ab0752159c3af82250aea0ddc4b689692616227444f880f0f82230c1ae835b03ba4cbc95586150cce04c431a9384863f1bac0d583a90ace1d7c112857506ee12142c7889d113e203c3e088c306ba0d6c0ee81df265e4aac049861505ea199c01b813127c6284c1a581030caa1e544578167063e1a841978ba0a7cb05c4197463582561f3c17c86ab0c6a22ba9f1c96d12d2040425480b917a61e9431b812b0f9e22bc9eec6ab05f1229e9ee8beb09621df432f87930eaa2d444538bbd27c20b9c50953e18efa4e629eed3dd27b60e8a9eed3db177a4f749efc2ed14254e7631b939ca7bb08fc25980d5024e03c41748b50a7b71e0412093cea7b316cc18453d78df206f41818374a7ab0a7417053d383ee0dd29e8c48b1795229e1a588a6a79f0d2c97341b383661bb41ae53cd8d2a1c7a9e5c1b30aa14f2615c82c6a78f0814109819ea78b284c9e1c49517954f0625893bf8476166a9dec2350b354eee2f8847aa77306ec2ae53b7835a15949dac6e90aa14ece2e893b1a7164ebe962862ea75b125c5e553a3844a4e8a9d5c22f02c207ba9d4c1c50dfe15729d3c0f105c14e9634e871ea7474c2c9d0d2f103bd4df6247849926fa2faa9cfd2e10b1d4e760728462a73718dc1f98464a73308fc259859aa72f0fcc21353958c8a0b829c9c64f05c14e3e2c78485271d4e4629e8598a71f124c2438beb24fa2f4a9bed27f17a54dbe41b882ea68b1ba42a75337842606921e6c3af07994c7e0ad81a0a63322bc44e406380c2018c10e530d8f221f2a981c23925cd4be60ff88b2a5eb190c24052d7819200aa96ac75f0ace1632967c64505bd4b0e40b88a8a56f052433f830aa557173438c52a7876a4dba947c04b255511ae1ee846aa5170ecc97a52818aea4a2a93dc3d1254d490e1d9934491eb0ed499b48f384924c0a0edc22503b501e61e8807891e300cc96748ef806e4a02476c5cd256d23ae2e692c291d30ec49be48e78de24b5a472c3a72619238e121931891b70f4498f48d587a24be23fcc6170ff1233e3bf865e918b081c93d48a78efa4b5244dc03d251d046e021811a84ab090c12a4297848e0a5a14cc247053110d61ea84348b1f15d42c743f787a60fda1fec3d307f90c8e1d5832284df0914137426b848a09aa136c24504d909a6122826888630f5421842578486095a17dc24905f50bde12482f6911b0e9c92143c1874e0f02413c03f07c90f8e1e883e287d70f441f544c387ae130a1fcc3d307f10fee1e983fa87ff0f4c1ff44bf87ae12fa263c3d7098d13061eb84c08a9b15dc2a645518aee1542231c57b08c51f2641387c8904b209c4124817904e205a0ffc8a703fd1f0e45387c290bb229c42e4847914e223240dc8a7108d004640d80108fef206c3fb47db90361f6a3d7c81b0f5d1e8e40d87a28f23226c3c848979136225a434c89b10d11eb644d87ac90e7226c439485b918a216a422c8c5108921e646d88789087236c421466d91d219b2461c8e911cd222e474888a902323a440848af91da22ba3cac8ed0f292226476888890ef23b443b485591da2152407c8ed101d20064768800845b230c11648c79186233a44ac8c31129221646188849033230c40c480b9186202a449c8d51125219646a8864909b235442647f591aa1fd23d4c8d50f512206472888090c72394431480991ca20223f9c8e50fe51f3e47187ce8f07238c3c1486b91c621aa39cc8f50e7122d64778738916723cc39c48b191e21ce2457c8eb0e7119b6463866c8b5b22c42d648ad915e16b2455c8ad0b591f3e45585ac8f9b22d42d647cb916616b2116c7cf045907fe3e581fe8f931f340ff47c78f9207fa3cac7c703fd00463ca80108f231e44008478d8f1a00423c5c78b00211e1e3c380108f071e0c008538d889211a422d435987520d621adc3a906b50d761d4835c8a9f15dc2a745038af2140a282c5790a09119e2bd846688cb15ec232442f87aa10ba219c3d5086510b61ea842c898b0f5c262458d8aea16322c5c5750b154da61159368a6c70ec49b152778afe49da9a4c3af26910f3612083cca65b16049965355849e4d529a5c3b126954c561259314a61708a498553258c2e4c921f3c67f07cd4a561e89294a717174412e5389846a1662949c25125254b6e1d492daa5a70f4c96952e38afe4b8a93cc3b524f1495e2ee925685bf0ed416f42e5876a0b92241c58309050ac612782b0856b093c15a42b3849e0aca2abc57f0aad11261ee8448a4970944925447d8b0611f223dc58308f512062c18480865b0ecc196433187660cc2199c3b306650dd61d8837486df0ec41b7436d87620db213ec24d04f90ade12782b6860b0944182430984a20c2226dc3df09b5102e1ed840a8a37160428d45198b02146228bc5810a2d0cae1d9832a865f0ecc197524981ea)) (q (ReplayFast.packedGroup 6 0x872a2cc565086532361d881b9043931cea2c8c8d18e6124462e4c8d8916125c646545994ba29142448a38a87b1cec32f490582c2067a193c905064d4fa69f4943d0055515e32780fd09010c860b58320a8ab312c6158487186d4f2e37693caa8a7514c52284871471514e24a848f18b951462248458a89f056c0b1802aa89b010c06f544b8992145aa23d447037e0c12a15c64f28550cce16e82130665511e0fb9447060d512630f82b6a88f19f42ad544582ea0caaa21c4632883216c451543f81ba4cfe1c6933ea87b06d40ae81eea87704f4182543982fa1462a1bc1730a3150d629e938881c703940718b7ca8674dac1715427a84e13243a2855aa8630f7c1ee8558a85f0374a16c16103e950ae07e82e2a8530bac56b52d7841605bc0b693ab27d24b5a190c6ad0641509e26485590a2e10fc928542588fe4cf4509531fa63e06940d1816324994c7e0438089249a4c7c015541d886e50729f9d3f310b1217e3e4885ea84705ac35692f8a8431e042cd541f8a661462a0ec73b0e7e506e2ae9419841a1f9aa0bc34125ce4cbe39e873f265d503602580dea7a30a7c17053c3908e20529c9c20d0ab92fae13882df05ba1d345f54b518e7e1cec07e843705c6120c2ab827504e62d42997c27105c62fae109833097cf4c5c3f74bd38bfa01bc2054b518992102a576c387265d2a1e14e8a1381fa4e4a4b7c0b905871ebc41940b3950e284c05980d515d902ce5438a1301660b0c242896e950f2a1c5f582c3090a4f0c5e9864316a22f9c9e7c77d0cbd4f0e9e882c2a75b1bf4152837297df0ec4a064bbd808a018c0154bad841a04a25a8d3c305852a1e9d682c292df04944b48aec92d705c40d048e98546505a161c2c315d91aae2ee931485870b0c35580b301aa25a409247939116227a161caed11d22ef4509879301ba1aac1768beb05ce2d445f08bef016625bc4b582c3175a0dec7d581071e3e25a614682ca8f2723a45de8a13150e0bb41738beb16a21aac5f08bef12d22f9c3be879297c31dc43c948e997c202cc4744be1a79e284c5768a8701664c445f38be101660bac5a8932f175a5064059837d26e62fbaa0cc0b30d56477a5f0c56717de1dd45f0496d913a1642355c96d096a1aaaa0bc2fd00554e0e0d59382a82b06d40db802a8d571aac5f54285850a0b8a355c96d0d562ef41748aed16a2035497246ab8d5625b29c1c37d27051aae059823d0d554c3e11e930e864f0c9c18454138e7a1d1439254098c5e4f163d788c092db284c4b680b3282650245de82e715da50545a842c3a78a081416154158166037416580b3121e0a0c93c5413942625b40598beb05da2ef4474c34b26750b0e0dc88e9053a4f140f6813d058601449b554118d6e1d5aa07c63d08c5503637c8371281719e43ab540984661dfc1e5540780a2098aa02c05124a5500e39f82e2a803208c4528590a78b06e49e253ff8dfa0dca9fec29d27aa08349a053fb84424fdc31dc37d0c7525b64b68a86a7ef159c3af858ea6e71dd49b9532fa6e60a7439d873f06e608349ea496d942602cc997896d26222ef24b6c4b112d94cbe5f38a13265e2ef49fd93f697c302cc2b187250de62f829fdc96917de1dc4059896f12d6181430092ed0e494fde509896d85da2faa4b4c76d044202cc4b6896906fe159c176858f17d60b9c576863b16a22eb4322829d05be0a0c162532f84724cba9e2c29d27aa1d1c1b953838dd60d72997c0b30d570d2c1e240b3a65e02cc9c180d30d554cbe99784b5270521c62c08870a7074cbc0599383090a4f145f393bd8efa4ef29e2d3c527074cbc05993830efa08d49fb53f9908e153a9fbc59b09624cba9c1c0b3045e4e0a9fac59108524fb642288a2a707284c5f393ed177a2bb41738b5104524e0a9e0c15f02b200aa9c1cbbd0eda02cc1bb80dd278216444548825111a0cd49978645016625bc4b593f502be05649b5927905c209cc9c153f583de08349a9828924f14fce43c8504a7e314dc97753c18a3a02cc4b7896b02c24eac0da81b7264e0224043802aa65f2fac9e080b301a64fb499753ef83764eaa9e0cbeb14264f049f6c0b307262bb29f5d36b05c14fa606c816503dd4f3616e82e30c920ada9e0c2ed177902ce0598aeca70b175c067c04107c609643ed8832816702cc50980cf270907860458237174205a6109819c81674e140f080b302d22f9a9bec23b0b3105a63b893c0816707849c2877126fa07849c28771071e2eb41ca8bbd150e25bc4b582e716a21914302860125da02cc2b193cd17c2172421e812f8542188a059c76d0aea2a1c0d58223074e0ddc4b689690b1e227c45487c1104a07740ef888d006e02cc08187c9025e054c3d987b50f0620240b4833ca7bf493c1985385a7be07841ca938517d54cbe9978bbca7cf03ac23253df97d607841ca93df177907860f08aeca79f2fac5e5c77f063d229e37f855e863f08e49e741e1863e2fac0f080cf896a229a061c0cf018600aa453c0d50d57022c09241e1863e2fac5438bef114e2f9c2b3822514261aac1cf81e1177a1d7c1bb896f12d62f2c24a858f11520b9c4128b5111ca19143c9829d066a0b7c9ea873b05060a24106820504260dd4163819d027a036c9b541e1977a284c5f385670ebe08941bb84850b1e227c45482e70f8220945a888e5066a19149ea829d05be) (q (ReplayFast.packedGroup 6 0x1ec46a8107022234047149527889a388471c95258e2249b2a8ec2890349367638894ee9b1b3064275820705120a1c10a81a49ae333ac60c83b3076a17cc13e801b00b20a1c144828329e608541038d712a4a35a46c68d9d1ad5363665d85d32a46104c1f488330f4601ec080951d022207ac6be940d089a0afc6c6907d0e2249eaa92ccbb2a4213ac6b585d32a46104c1f488330f4601eca8e81112a4a35f2a90c215040e0692675cc19050e085410382891b3a33aa72dc71729dd33ae6758c19050e0a24a908e3e99d7306414382891cb654846754e5b983253cca938413083e39442768e5aaa4f549c2eb83b318320ed414182892a4617cc13e80592a2154ae12c87d92a5320c446d552798320a0c6c98c19050e0a24a905525889a35dc6c686130b9e1c5c93d5523808200d465d5521842a081c27681a4aa3f1b743055505812602546e295051c4154760838cf2aa3720f43e5551993b62b141738adeaa2f194c31554f187620ecc1da82b329e20ac2a8ac5c10d3d544e02e9511aa020fa2a87c3b107660ed4a86c307060a16ec00e827caa17028415c5509812602e2a83c83111a954161d883b52a07188405682b8aa0320cca7fc7a300f953f698b8154a9f721f428254f9898653de41b883a8f231e443ec54f58e96083c26e855aa9e70ecc1da85fd8bfa01bc13e54f18b72006c13e54ef8ba20964a76d2c524d953ae3e887d90faa20d43d688bb086202e4248862aa9d30254a6a54e78a0e5396032840aa9c7026c30b8432a9c3025405e54df90620faaa6ac7d90f5a02f2a5ac7d7118e1a1aa57c3b1076636f60a4867f061936ae45d86289b4309546accdb1017112be25781289a4b0ec41da94ae9983054c9b8868a983330646d58d59042a081c145828d198200d40188da11a4a367627581a4983330646ce4d9f97760b9c5a74d9d9b56356414694b51b330854103819c99f319d41834c1999f230646de83b10e961d0c1d78d991b3e1c843898bbf1512366e1bc8bae9b3330646de8cf907660ec4a1d8d9b075e0e7c1cd8d9d1b321c042e686150c5e22f44638db78cce1a3267ccc1907660ec4a1d8d9b1b563564028874b0e860ed41d78cf924a616c41598d9929aa1c7c1ce4cf987660ec4a1d8d9b183236746cc8dab1ab209840e48dbd0c2a53549918cf91b6e024ca6ec8eb29b74f1405e54d59b7a1d2c1d887431b3e1c843898355175d36766de8dab1ab21d2c3a183af05761c846cf8713177e0ee41458d9ca973024c05e4c19a9aa36ac6ac80510bc2494c2778da10b9e236c414882d24d222ec60c9323057633e46cc80930c2a52e2a6bc107017130666cf8dab1ab201442f0925307660ec4a1d8d9b075e535c67c82bd1b320d5430a829729b236dc38b8c1905d218b2a6cc74b0e861c92a6bcd9f29ae36da14dc3550c2a0a6aa6bc0b10e961d0c103820f03ae1c5c0f98725151153563d7883309de236c6d054b59b560a2c6ac4db18f521f526d5cdab051e33040198db1032a3494a5a928729a9530605c800900ed36c66d88da11b560a3ca608d9b042a0ec410383af033e53543eb88c709de05846de8db70baa199c34687010e2a0e7c6cf54d59b560a3c66094d380660952a65c215040e067a6d8cdab051e330401985d704b21f6498b8831299636c4a68c41f07d1532e0ca94ca94ef29e453b837b151152be05082b087fb01741fe4daba95e3684a6880b329a6137427484eb1b5636f44718d24a97f00f4a5f54d39b3a08541038db103421b142778dbca9a308543a182070ea2533e29f81a1299b13bc37354af8bae010412c87d9262e52bca65cd25296a054aa57c0410bae09643eb880b0fb220c43e8886b2982366c12994af03260a42a64c5f1081552be6ce87430ea236c4a578dbd298f1b9ca62c6c5016552be6d894af0166139c1f48dab0a46530e3358137098552be6ce83b1075e1b0c19f83b9295e367aa60c3b107660c1c182943b0cea04b46928dbd007a1754a5fd28704b152f6a598258a977231c3eb54b987620ebc31780bd0e0207241cf47bb85f21eec3ff54b78cce1a2aa5ac3b1076604b409883051b3552ce3eb88c70d1552c629f86e6a95f058434c839ea5eb12bc97a54ad87521bac45754ab97620dec5d354a9a95252ac62c8491146952ae24c848d145d52a651b8c5b091e31b2a53ca7b179a0df45d3540b8b761024a0554a5849e093416f54a3a94212542438a3ca943292c2458c7aa817135c28d467d8cfa502aa4fcbf917e6125450b53d180564dac9e8549d807a0952a4dc6950d3a4cd2a4cc2e105c60a8413a85c8a92f08ec0b98599292b1cf428c54938d4e148c3635491847e12dc3be859ca91f082c2af540f81d6503aa46c173033d21ee053809d08a9216e11480e528861642397c0e510f621dc42d889d08ca1cbca37548b84720f12a44c0330baa521e03e9485a59a0962a41c05b006a01f4a40d2fd07c951fe0e286ff0ab551f63bc86e6a8f703b4077802aa8f306ac375835aa8ef0e3c9a0542184825082a3ac38f0e4951ce3bc8598a8e31db4a37c229092a1642a36c6ad02d60c8a1a6c34d28d151ae2b381de8f9b1f6c3e654698ef64b9aa33c4df0a354b7e050824f25bd5196635849319414e8611281ad0ac64e842c6546383aa075c7b1546187521bac31b88aea8bf05f428d545d8d4e1b22a2dc1470286) (ReplayFast.packedGroup 6 0x166c10082050aba1d1c3f340c1846207bc06680c12499584607284910c6e11923c0c2410f021662b07d2cd00ed583605082b6ac171cfc3a3871eaafb1decabe5609a49a0672b03c7530e8212d432f5605835a580e11281deac030bb44f455ff8eca5172afec03d2521376e73a95a31bb557ee33382f8abf315f42bf8c67154a159c6354d8182663602afbc86b098557d627f94c2abe707ac05082bf281957c633984daabdf19d434f5289807a4a2412c4cf799ee074c6c853a18eca4e82af6c7010d861a7aabbc5452aee54daaf5c00b029d57a6098814eabcf074c0a755e580020fa2983c24311364c1c3fc55e3907a1f62af0c031259521462c0858310a1577e0f5940cabbb52ec12c55db8f361ed2aecc03d02a51e663ee8798abaf028415a55d58f4620faae9c04107d14f6630987ce9c333a9c38b8e18994304f49ec94049583328456055d18e221a12ae7c3d10c2a091c3e78829265157360c98cd4ab970f44a9c92a52651557e167955eab93199434555c780b623c2650cca10ac6329aae2c45f26e10b0e1f582c30179570e33287ce90bf06546b348519ab64db46ba44bd8f0612f43e7478d90be118a007c54507aa54dc4278851106e1f2c00784c48a930f54adf81370f19151e2a4854725f156162c0857f2b0957066dd936d1cb156fe2a29522ab7b19d4addc13d061555a633a9568ab73011c92955b7a9720b0c46d55b58d8e22c646c88b0a6e3017c2f583faa52319949b89290a8cb519464f478d906e1e32ad9d35b0d9956c642488daab5f184c4378837109a20bc219800311b556b6160959aab57184c2a2842cab0716042c19582ab531e3c41755a78b82136a6c9cd93106556961649406ab4715fc2c195a1815a1884224559f8cea0c2aacec01b01bd03a63dc882f104d039e07380e90f05566e2f09314ab330d7c1ce55978b0215fc1f355958b0215fc2c18405080e16e400d8448a6e34dc43464aaf8b0215fc2b08567155d564e2949591910220aaa51c57d0b061604a518a3118c6123c62a558f8f521e72ac6c7a90f15562e06a8ba0ab1307e42c85587859e09b2ac2c13f09b50f9e1ef83e6ab07019420353898ee64e22ac0c6ff038a0dcaabfc6132a8b173caa253bd89624ef2abec239069e4b9aabdc345066155e602f826caaef16ac26254eb812a184ca75557582aa55ce3dc87aaaae34a249c547ff90e61ffaab7c6f30aad55b608480be826b025405c409187ae04d40488782aad706640c4821caad30d7c1854431812a10c2ab3c543097d10c63098430aacb4a840e888d1262e4a42ab1d2590f0d517e35f945e9d6300e40198eb08fbf04dc17d87df04b155860ea8a80aabf09b417887f50fc1557602085d707d5556e0cf828f034155663b6858eaaaf33cca9d8cf32a9634c401e82551bba34c4943c131007a4a1aaa9c5d50cce096417c87df82561f42135d5530fa209642d1859f05f21f7c13555538fba04acaa955559b8a0b3c60c5551857e3492a91c1372a4555362eb804104b154ee2eb952aaa531f6c12c55238cd61312a63c37b15bd35f660c83b1076a54a268fc82511c133ceaa58d6119e6531c6be8d1f1ad235ac60c83b1076a548c6ae952986aa54eaa91cd69026254a26bed54b1ad635f4a918d64aa770b3c5a0552d918e22f2a94d53b0c1a173caa654c7aa9635ac67983b1075e54a41cd81eb298e347aa94cd7d1aca548c68f803f19e654a4a9655238b9e06546c38c19032232eca91805b083e5442a63d4c7117e0ec41d7952d1a4a0e746ae87010b9e553e30a862eaa5b22fc1d883af057e35742e7861501ba0e7c380862ea98f00fca9453598ba600fc9ac883307d54d660988d938f7a054a5cac3b107660ebc5ca8b9706f229d26bec5cf1af936062a284c48f7704c401f87ba9afb3584aa88d1f066a1d0c3a88d7d026e36042738d9309c2531c6c34d7d9a3e30641888d7d2a5a553c9ac8d92aa9f306418886672a9d54b660c83112a464d646c98667000e04ac464868b0d8a54b29acc4e709da36046c3866b08360be49ac83e29afb30641888cf31afa55541d983b5075e2e5c59f82e71401555619a8c1904ca04741485551aaa23582a73c5f129cd554660c83112aa2360401f8131029a0cd410a820702a61ecc0d0812b05f2199c26f8d92aaa709ac2d482f8aaa300fc0988c19062219acaa7c2f929be1ffaaa6c03f07620ebc1f58833105a1ef445d81550c5e0dfc1be8ba4aa9752bc1d883b328760c1c33a84f8aa87550c45f862eaa930af469255478fba09b2a95c0412a5555161f592a50c55550e4189294aa830ec41d98cf8aa7f016c03b4e398c5e1c5c71c52a18cca4a82a9ec3b1076650eaa9dc3b1076a542aa9cc61511d554de04a8545086554d6011830caa67095ca98d2c50c5554be2b08a469ab3041c6ac8258996332c401a802f1a0132c6666803b196154b60c98d86aa4f1e9441a8430aa2f0bac1768b649c530bac3154d8d9d1635c6099815299d7197c3054c1998320a2410a8207050e067460c8289050633ac6b885d51b1a38a466695232a5553ce30995169c5333ac6b885d500660964a968d710066363467585d50fb220c41f587d511761f643d680330baa3064a798e1b082e38a4a938d01020e541405c552d9ae200cc6c68ceb0baa30641d983b50be609f402c82590fb21f543d088311176)))) (q (q (ReplayFast.packedGroup 6 0x2ec6d8cdb104b15afe20480f905b91eee18886670f755af6154839ca60b027c982447988f2114a1c4d60d071249d2b5dc6a92d731d94b3956b7899a00aab5ad6b52d6e108420d8ed8ad6f42dc20f8edcad6b3b7c86c841d21755ace02d8078ad1b03d4b4656b1ad620f02b4dcedd2d3642dab58cd1f0d995abe39f831ead330834b4c82dc8a1b01b4286840aad3f0d84185569d899213c2b43c23101a6429ab3cc10d1ef15676771811121b92b66009959c8183030457543bb88a204a2060c5dd07761cfc060930306ee1d34303968715b1500684a969d1da94c160f280de81830d2c0605255a54a236a41ed25504d91b8e3f2883d25a503062ed85d907761774b4f85b10b5e0a3c14396af0dc6596c2ec80c08dc7196419a83770b6216bc76e9305024a1b8c838841f2cf2575c328907f01e60b3c0948acb15a6087ca0056af96020ba40608accad5b104486156a3ad465ab476c84111db55ab620c841f216549ee01a927aad5708aca00569f851e16bc39f85db2d3e5aa611d9390ad3f1964b0e89d90c9e12e476e969f260a101420f853321b15876b0e89e0ad4f14dca1b56a581162762b51cedf2176104c863569f9dba4c14b4dc41321852b662ec969b01162b62b4dc6570bb642542e582911daa5a6cb51864f04e65a7c9a1841f212e5874b3656a38cb2426c2d885cb0b5e19444ec846f0202425c02e841300f15a7e132864f04e65a7c9a186a9212e1b3420981f916015a6e76a829116365a6c209864f04e64d0c84b484190ee2102b4dd69b16195a86037934295b3428c850960b0e222b62b4fc64f04e209cc9a18af32d3b104c84b569b85d22b5ab3fd3332a1123769f685908dc708fc2d885af0dc659fa0fcc8d711c22004412832303f20f02422c84511b95a661b280a927995a5e1b282b6ad2b1d543a98309060e0d84b49c14104395a461159672ad1f0894b39568d81420b72060c0c125c95a2e1f98504ad1308ac2929400ad0f02cc56f82e9066e2b14b378ada818316d43a387530e7e03c438f80c0ad0b276c1768adead0708dc853d0a72d03084c090567f825203cc328567dacf21944b3dc0f326f559e6078937aa5c34da4970888ca8031db4a00888cacef2c041748accaceb08f4973566d80ba01e298ccb0d05da27b2988c6ed2631495e56282eb13b52bfe01180de81830e741d181eb03d2030464649d993b20bac17489de93b32b2c17689d895b32c3c1e5c2ed13dd0eee2ee8aeb0e7e0f2c1e387470e9a196432b966d0bb21c8492b8b0f05d20bb41dc83bb0c0e2b644f7909b167a2c7457f93112ce71494b38d5b30b212bfe35386a9165e2bfc0be82710661495e2ec9256acdb1cfc1e583c70e8e1d3484985d90e4259b4587860705d22cf456c833715fe59be138957aacdb1764b3690b0879717641e553718f5a04d2853c5b10b5e1d54b2f81212c3203c432843cb8e8e1cfc39085dd0796429c59d92578e2e1c4c87450a786961d1c39f87210bba0f2c853871315dd02fe35486cc817702fc00180baa14f195c32c833521ba495c14786071dc6429c5878b3d163a0bb41dd841f13de1b3c46f88a50b224c462598b36a14f1c5c87443cb8bba1d1c39f8721079642c2835c06526850f2e2ed90a5066a0a3c143906b079659b459d43cb9dae172c39f8659215259bc98883cb047a12e422e846f214e104c9b892bf11a959be32c90a90cae3b5c2d7966d163a2c3c20f8413215a429c23784050a5e2cdc446822b280159b638890aeacd7123c59152fda5fa2352b34d35b0b21599e11880d3024122c645886ccaccb03c416e566393d659861738ad4acbf08041068120acbb0194204565b89521942b2cc155001a02f2b2bc1312bf559560da814aa90b00cca42454984921522a99c5d12a651f7e33587deaae300e4ab854738a7651ca9e8d4a527a1526699a9498a87b1d1ca1e446b8c3211aa945c5c5251549ee2e7927aaba31734ae855cf8b9e573aab2c5cd2ac955b6017956c8e5f122c397485b891e216a193c06b064d51ae112946aa5af080c96b5617844a585ab02c5632c09594e01e8258aca300ec1f5564f8b9e49b29cdc4892735574e2eb95d2ac4b1dfc973417982f25892abdc1712af53ac60208eb0a92f14dca4b547986fa51e29fbc22527ed4fc611d93f0a6530f4499447f9848e1fe244dc243113522363b6888c819b129406652f581e64bd2b26c201041a049a493c9271256121c491564b873a0e8c0dc8374ac93178c99156478126185414c54d18ba65342b22c43b01ee11f2a1cc6bf2871590e2f685ef0ead59062ee8290ac7f163ca208464ac6f58dc6338a33091e315aa54ca43295158f60dd855aac77485c9088545240958e611a8596ac6f58dc24a848b190158de5288487147d24161178904ac6b3d3420b9216ac671d343a3868126c158c62de85b50c1558beb17841d082e47a2b17cf35081e3cb2b16c20b040607baa05c01d02ee502a521ca432c5a122c24b8c86ac5b290c520848914ad58ae30c8448948712542498487148558a62fa8408ac4f01a410e562584ee0cc2b11cc330916309ab10cc070916300ab0fd61f0222043475c561f9e82041c7e6561d85da2c02a42d48500ed586e33e830aac33160c079821c8183082c06056178ac61632affc5212bfd5856449886ea61f0e5498756138c8e1722066c437283a) (ReplayFast.packedGroup 6 0x1494b8186cf2e155c6658b8925124614842e486cf16251c1e3548706a9f71d9c35494fb2e115c5e258859cae2b2b2c5818b052dda2bc2566cacd16015c3e5e58a64ae1b09341258290adcb2b1c17389dcadbb08a42478590ad9b16ec2e08650ad4b298c1bc8adcad0b223435394ad103959de0e082b4acd71a54b055667842604a2b0ec213024d584e25a8124ac035bec586435b902a0d6aa2ec4cb0a2d4c66a03816f0bda4e6257dc2412d5e5a9498c80c115f60d4429f970703464d1c2f6940502de4e6613e829095f7194c532c0c1124125b6105927692630934128832c924317b430548778c96584a120c24112da24843228931125e21da47bc22b11ed25b63278645048203044978931266a1cfc3a6831f2cde2c2c57d86cf165624a459c896d2d522cca4b6c9eb044e59ac47b49298e7e1d343498351296123de3b683370a4223162c8832111411b3e29986ce8e5b03941f9872f08ca141442a872d12d90d1e24593f284831cfc1a3939912420d1c29d82410c921934060874d11ee1a4c1a8947c848309041a6470782d65a2a190c8d906421a0ca2e434781825abc1a3892b125a2c24b00870710ef03c4326864f0eaa1d4c11b8ba101160d443648405018a0344926819d027200ac2a5c27300e10d1e2a586490c9a030439f874d263259941a3851d0a4a147c43b86c912520d44b0e933490ef5c343678b2c868f4c6416696af0a9659dc06089210e9a193c43b83470456598445088790d922b949f18ae2868f022c56d80f104e20d1c14888c52e1d21de0788b032cde022c3648af12cce2c1453293e3044a21dc44e9660ac3b1a4c3735319ad5e5a12597c7a50179248606087078c9a1914305454b962e5abc2a5961d01e259945d0808b06a2249406280d1249a14fc9a346c982e6022c1a88539268d152eb5789210d92152c58d852116251b26b5782cd2ced152e060864d0c92152c98c8769160208acb3088a1113a5b3458d88d9074e15d43a3873f0c661aa419b88af2d561b241bb86830e0e0c843908b2ead9b1d34b378af2a633599449285c88a971924326864f01821d3498c96dd11ee59bcb66854b0a422c1417689e48a971aa424687690a960bb4115833713ca598445088d906421a0c364454b875612343b485750e8e18cc4ef8b050452039442d816b2cc210ac450889d10f222bc3ca85030352152c25d855f160d2486b5786490c9a193c060874d12425b94b32891f0a3a5c52b72c51d0c921934060874d0d9e23da490d6af059a59dcb5787690aea1d1c39f86330e9a2c0458d83a7045659bcb308af311422274354833711b222bc36496ab0d061c1c1bb96e4923f17240b983df07b6146a47bc8f705da247c49085c8ae2b132cb89c5170a2605ec204571187be0f6c289570fa62a0482a0bc25107be19fc2e443418682505c13888c4ae1b24cc49a85c8ae1724ac49685c8ae130cdc05f43218d5a05ac3a3874d10f22014190570782e20d249a35705ae062cd428f8b2cae0714942918b28ae03122c07293f2adff12ec27c5665849e0934b3248f9a4a21462190c503064212ec17a86808d9f132c99646cb8d9e1cb436548f791f223dc2e456fd87e258fa060c60501815bee4f682e715ad2b3656682e713c15ba6b7489e8adf306ec0f756f781fe0872b7ac225138d53ee46f83f302d653eab79caf3090e2bd2b4cc6a90eca5a3a534ca69090e299a4f1c9e3090e27822c5d6990b155bc605282b4addf4454167914eaddb03ac9f9c16b07e61ab49f956eb8d5259cab74cb0915a70b9c569472b8e560d72b73c6a929595b6e1af83068f8b1f142c7566bacd627aab4cd2f12c055a4e032847cad0f27a41758ad28dc71b8cabc56838402156a9f9d3f308c959f60de969306e14b862b3837f25c159deb3b8ad3162e193c2448b20acef124c24696770c9e2c429cfc76d273e2232b30c7690b2107f60fe8464acb727644f59609acc22c2a972d6990439441e29284872d55441602083ea81835b6c04580c0967b051410e4845908a10a2535c7170e26471a060c0c115d5047e2ec85db1e6103060608b3d090a16dcb6d910514d64b92060d6db2d062cf42db80c104a60a44b6d910504e6047c08c85b70b6a1d543a980c501a200ac09c85b70b6a5822882c5b1167a16bcb2d96daa1ff0ba45694b3dacfa5b6a59bc5eb07fd2c7616787f894d72c7406096db2cfa181c32b90ff0966176c2ec87470e7e5a1c38f91051e623cbc3888b3d166e29ac292822527e944162e5952aa1ff0a1cb6d80c10b9600cc12c87d90faa1e8441888bb089a176c2ec81010b96236ca9f910721fe549488256e180b65212ae3d34321fb016403b4b1d850e176c2ec873f163a2b3417496e0963b5b6c08080c10b96193c87e87470e7e033c797871f1e621c4458e50fd8066571c12c87d90f4220c403d805900ba58a446a90fcacfb16c42d7967cadcb1c8458e567b895259eab71c66511d95b8618f8b00adbf05f41985547aa8e1f42b6ecb0305da278ab6dd6af2d9d5b662458bd0adaf5b4431756d58826033a6d5cdab0fa95b4e30a862b2da322dc46092690fb6499c12c55798bd655e2b67d68515d5450e89c914308263bcab66caf105da2772b4fc1452d3d5b2e3f987d304b15b26111837f11c95b1e445881ea83f05cca0f56c5847e12cc09356c3807236c4a8456c18072)) (q (ReplayFast.packedGroup 6 0x5882b04ca41146a0fcc5254a69adde29a254fc0c10c660b1415c89250166231454f8bdb2a5f588c5144bdb941e2b561738b4c953f477491b871717b523163198a8d15aa2312546c7650aea0e9c53f9637153e2a34354970911be235c43e88af0dd22f5254fd635092a121ca9749b1ac2626c4503498b8bda03043a693cd2c62182c2db80cb01b6262c92888f90a2e100cb5b498b868a0a3c14593cd2b1258242f6860b0b6e58c414387470e7e4e9419a90a701822a7c4c5846f08ea114ab0ec493092e4c469888a2893170cd4b3e8c0b17765874b58973b045658bc4c5567d81b6032c92687550ea65c54239967d00e20e7c01581bd2e720872b9dc3352d564c42b8ad6132e2959f606d80cb249a11cc038802b2cfa5ce60c684fa953f2a7c4fe934d145527ee4fd82e914515cde4fe8a2aae6b3b7c20b90c6ae671aa4b585731a56e56f427957158cb230a21c2c71707095a063a6899f065e5c549b049b1ad0204444d84c29a3ea4e1486c4b7796ee0b9c614572f8f5a02e2602c6132a652a365468bf325c23012b96cff100723d8a626c75b1899429e04590a6967b1d543a9814116795cae3a3873f07321c92b94c2a3015d1dae3b583c0ae4f02a4b0b48dd91ba109ab91c767078159f63aa87470ea60b14b3e9616ae432a6c60a837d18995c56014830a91d323a498c9616ae2319d4184570f81e611f2b85d31b17752a7e54f8c4eae0f1d943b38c48ad631d9cb58570381de01c2b79c0352afd5ace2e796b2adab0b3cabc568b80ba23c2b36c5cf2cd95a0676f93851e5959ee0358afc9957017402d910a994b133428b4c0b8d4e1aa46054a9f994a2a7c9708caa978b2f345e385611789003e2f5800eaccf4554167911cac3b2a145dd837f17d9585e30d82b8ac2758bc7a091f50826482a538ca71153558262ec8920ab13176c49053c9802a097c9e4531980460c2a945c5f50809303e101968096e75aac4c54abf803e006c0098277249e01c254fcabf153926f654f8563188d26c686c920b1e8247d42e896d4933f05e494548f9ae2223e24cac2032ccd13de33a84f6930b093c12582c6930326144c0899f0a4226524c2c9851379267e292898093330a1c038498ba63231b24c4c5250a422dca4c3c0d5024926164d8851f133d26064d58523133125de09e8c0e92eb14942908c22927f26244c08975130a5c6449f4941931625dc4c189871282148cb8c4c098d4e302255fca7305d22afa538ca7115714f363aa87470ea61cfcb2189210b621942538c2e914e1429e06080d5214d303e9e6947a92672234410960b11b224ca5edcc9718e2303c5c696ed191529fe1158591114221e45ea92e114ea29fc53e93e314f52f565d18bcd17b64f8c5ea54918d4e2e6a9f3c5cf00f123163198bb527ce23145cb53e794de2a54545971915252cb65968c4aa5cb2da461d8c3301d64b929e6c5c50611429e11b9613214e2482995c37f16a54c6e542837917552ff66158c3f186e4fcc5fe4afd8eaa1d1c3a9873f15f932966528c4b05d22e2a98cc2e916e94c465f282e916994b966138c3327e62fe2940c6a716652eb633a931a96f71d1c39f872496db08ac0e64b3387e6119442c885510f22274ac4968a965b2db46158c3f186e5c645fe4b2b813e027410e4b298eaa1d4c16b82d925c92c7e009801501fd2c2e0a2836106091416034840883fb1a9c1f981fd0a09136626c855a918b1d9411288c495fb17dc13e4afb8c86288c3198a210a4a5c64b8e8a2495ef5c745c14ad59766121c5d84a6996f62d645ba93f316fd29965d98bb12e322ed24d7c52102d6248a4d3c2011759267627984fb0ce61a7a4bdc9af134e2674b8c897a926b24d41ba941709e913dea0b84f6804f00a401393d726c124d6995869e92671a0c365492d84065872495c5752622585a492c1c525c5248e2b181ad25011f1e00d80f927990cce11281ab2cc24b0c1ac4321809a49d2120c24f049a094419940c181821824120417d8e9a05e494f817d2c52505c28d424181822bec120873f0e9a2b54abe960906a227ac11b808b06422ccc2a09707034a068c98c86e686431b24595808b163255f458586330456147c3b681cd2cf62c8a180c85d1045073624383f327ce1642060cafb04820304319874d039a2b5c59c8933126a190c9b08b250d9e2cb4b87960116360c0457e832129222cd428f97188643147429e971916690c06045823726c21d340b8834527ca067432d830102c651ec9bd41cd8e7e5aa4b878241018229941909721046e022cb85865b024a4dec070821301de03b40e6819f125624b4a27432181822994b8e874d0c7e1904b8186432e1e0904b9182370116196c092937b01c2084c07780ed2e4e073457c8b0916422ca4a7d8b16839b5c743a6863f0c825c0c32186330aea1d94b8a83a704562bdc35383210f8e59cc36696f311be23840b580d3114a07fc4128a6926d2073444647c7866e2b6a190c22b074e1d942ba892512462bcc9b0833702d60c8441088a10f8e034c4469369039a299a57bc22b0eca2c7c5898af7090e1aa419b9672ae4f0d14498819d09d6513cb92c3dd08a55c565818b01090e5c52b91d70f2e430904a8c53e7a8824f9ab8fc49513c55c7632086430e9a1b3c0b985332e2214649b0971b803e1022b8cc0eb090e4fcab85c08b02e20d149a35703ae32) (q (ReplayFast.packedGroup 6 0x31324fec9fd14b129a629b81a094cb27341738b90944b2e5cb738ba4943b158454c49ff85ce29b49708b5293e708ac2c8494b93fe28b249fc93f05da29a2489cb3d00551cb64a589128d4b2a741738a728d472e4c1738c52804f1cfc18f802682fb2d341758be482271d9435385212ce1009e0be8113004e1d34abd817104760a24280c53d03490efe78b8413233905f6013874d022605e42f690a70c66264c302865b0c7e190c0be840913e655ec9f2891105060a24a0b86a3077e287405943bf844e0b9c1df8501169a2d145a48b47092a1a9c0728b328a03038c4fe8b8316fa2de4a2983f30e5a2ccc28092088d47190c3198a6514fe1a8c6138c2118461d9435395b32db91a8e3518c332c46289461d46a38eca12544708f0f2342426c35186a50d4e01d41e982430ba230bc12c885b27b21f4253fcc3f185630dca2a8a2494cb190c1738a65169a2d145a486a711c129964fe8b8316fa2de4a298a2587e6468250ecbb917622d0c5da8bb30eca08a40e649f3804e044c4c9864302fa429c3198911137503ae5158a2113ea288c5148a2501d6121c3b29280937702cc5078a05140e27c45048a0b0eca2db24c9ca57214e27ea4c4c39f0589044e853873f02261474488823b0b3a196c4dd898882271cfc089823b143a264a1a3c347172d264e52b89928227264c8538a570c0a044c4f9887d0c8618cc5dc8b43172e5c74532487d85ce0cdc59f41138c8627cc53f81130c8618ccb8e887c94ff089c1738767169a2cfc5a28b47091e5baa4f9c6430c665c74546493f927e2fea4c9c73f132608ec4f98a1d8cb6166a4f9c993214e271401385ed0c1614f412d4993a14e27144fd86051325271650280b3066e28024c9c0b31326285c4fa8afb1451264e06080dd12851c1e35487068227588ca4f81131389250e4c98377129124ee173894312762514354833711c1273662882eb16dd272e35483372d61271e02f8b3682fb17b4302863f0c8605f24aeca1713e6287249fc2eb16ad009e1a580269267122c64440278182037401348e1845224ca43ed2e504521d944e28bf317ea2d5c0e68bf68e0f1d9cb48402792ba009c19a90a7068a1c1c43e853d11c10d1e5a18bb117660d1c5da48e18c86147431988e1127e08844e38bf917e62fd45ab8765039a14cc5fb49c78442190c28e8633138a588c29992e4938b1aa43b28933017e308446f88a52db924fe5498a9b151608a435489338eca1254b3948e18c8614743198533165921f629e822705ce147419a80b310fa23841bb8b7a91c35ac449986a916b121f6536887d0d522d649708b5e90fb4cacb5847078c860cd447087071456288450b8a23138e1aa443e853d145121f63b284872d1d1c1e1bb86430a3a0cd44a4853701661d9c4c1893f0446237c4e489cd1396271443e8706929302cc4a48933141d238619a88e0948f28541bf89c29327190c05989931442285c5118a29138e121cb4c49938e8e1cfc392894997b6285497089c291c3190c28e86330a7a14cc5bd899313e223845108a17144a288cb8c8a2891c31d9c49f88e1104a25244c1888d044627424a4c767127e237c43e8bdb148e25245ea848725c227224c9ca2b14b2514c3b68a7e9297264c173894a948f272c1bf8a46868f03ac1a34a8d81c62a341738bfd186e122c6154a8d81c62d745bc8b7d068e2e0a4c1c7672e46347c49f494392860b9c4c14a6985ce2d6a4f9c2e913e5257606080dd12b927ee4fd89f094bb100c038495d804e14f44ae4a579b3e0bb41758b4293f728441748a0492bb009c85389fb0696262c4bd8a1b092a14cc4ae49fb869614cc85389b112f6262c4ae961d1421257628e8335068a2572013c0c101ba009a4ddc9fb137527fe4ff82e914bd2936167930693f7262c9e689fb1437545c5bb49fb8e7e1d3429189fb04765a9c237859c9313262c39f874d279a26c4291823b0b3a11bca1b8988804f009c39f937c936328844d88a3693f327ec4c4c98913f125ee4bd931093f7286c17582e71879009e013834b122125ee4fd82ed12f5286e5b382ed1701262651282e91499244685389bb0c0a24444fb89891436309c1738b74943726242918a1b05ce5c7461d4a1bae3a2dfa4c4c98905ce5c744ba4989ae3a26224fbc9f7146a148cb8e8a4a93ef1484292971d146124464dd891113fa27dc61582e716f127f65c582e7189527de28f8af705ce5c7461f49118e9a28e44888a591226147c9b086cf149d26ee4c589bb13ee27ec2928b7693f731241738b8893ef0bb41758b690a4a2d924ddc9bb14ae149451b49bb93f6149451089b185d227da4c5c98b1362313c1738b8e936327f49a6498bae6e29724bdc2eb16d125763b289490452164445088d90d9a02fc3538c0b05da2fda4a4c765127e237c452859104565bd249fc6cd017e1a9c50d40278696009a49ac487148d231630992b8804f262c302971d214e17b4147828b1316181432d8643050e0cd43a3873f0c6610144d883d9068a009cb35872526c20ddc462895d0c6624cc49f48c5937625ec4a440278182190c2f684050e8e18cc013824f04a20b141cf8375038a02cc4ae8a8d127d009e06080db089e0f6432185ed080a032c31f865b0e8e18cc9b0924d153e0ddc15f839f004e2494015807101c2083449a84e50166231453496372c76582408996232e66) (ReplayFast.packedGroup 6 0x4dac97f45419652150496653078bba501297fc21d036e4f02966c27f02be05649de80c1294a0b84b18936a965309fc0af8159214e08d42cc873f254252949f5427fa5fe08d485381ef050a58b40ce8b290182083416e827f058d2ca697f864f046a429c0f781b703760a14993962d0a8207d49de8b292b124b3297fc235214e07bc142820d05c658b4143819c850b429c11a94350a7a05849d5873f2c5a083414281a0a5d3093417252e5892e12445e0454b810e152a966c2a128a14b0e27d95f109e54a861ee83d908b14a060b8819ca33b0a442f9860aa26f17c430550a78a7a4ef43c090a6a26b16fcb8d512b8b7e16dc30550a781ba034cb674d9f8b76141268fc6372e01329e20580690fcd322656e94c715dd31461cc8726989f0e549b94c4d81ba07d2625c6010c0a4bb22cec23b0a821de42ce4c49826652fa512c10702af289403b415182ae00140a847918f220952610c5ed2a3d2df61ed8b7c98232a54608837d187123de47b97209573326c65385651571307e2ea95fc983b00c4a9f4c0b8b9a4a825fec0372ac90c9e0a0832694ff1d9453f4bf58d6e51725edc7632e0d2f5635b940a972700d4a6846cf8d6e1b3a5c8c6bf2dbd151e2bb8546897b0f5c25e478d8af61e325c7d431284d2e0601f957e96fb17d42e44b7ba54a0f8a5bcc86311712dde032962896eb082c2ad4b7187d62db62b48b5f912620b205bc1d302aa003405b4b5b807e01047f64b4990c622e43164b4781e20482596c6130c2a44aa343c5ab0d0d2bee2fa846f0ca12af611b8a9f981e067a54cd72f0fdd2a4685e8fe703a63dba547c05f26192996127824b058929169269364944b4b3412a4a17918e27fe332868c8b1708942c549f788ea4ba24fad24d0349244e128891293773dbc2098f70824712a40914993807a3b124a4c6150126502405c4945807a53ba4a1c5cf25fd2506a20940e9277088c4e5491f8e9a17d4b89928a922344d4778841d226d242e9b19677269523de47b837b06fe2a3a47bcc1d06f22af2474c29d071e0b12351c6e9035a15942a74641903620521a3c0d52d89061609f868082f34fdc961938281d703ac1bd837f152103ae5618379183d038e5d882e71689009e39f96a9132618fc0608027130a1cfc3a3874d01c603ac1a2817127ca05e41a393c9030a5a04011959f0e3d06162da8184868f038c06087470e7e51d20c2c9850b66098447482c681d71cfc18f80eb151a03040138985132603ac0598605030a190431f873f063e1d343968346830b181439f831f0c8626143a68a9f26c21b3c0c240eba14e283c05990a7132603ac39f831f142e27d43028afa81d702cc853873f063e2714071899301821814b9588f681c70304013873f063e1d3407180eb12161a8c141957a8d470304013873f063e038c075890b04c2264c320863f130a1d34351872d8d9e247a351c72d0182009c39f831f01c603ac48582611326190c320863f130a1a8c05940eb8e5a264c39f831f004e03043a68911068a4f940bc8a9f05fe261407549118e5a1cfc18f8a8d01661cb407189930c861cfc18f8027018224ec4a18b2d1286190c39f831f128a08a43b286330e9a2ecc0728941122229e24a2c9430e7e0c7c5df49438c860b9c4a2864316a608a43b286330e9a2d1c07289410a6629b428c85672df92506117933e927702cc39689930e7e0c7c49d83478c8618cc1a3493b8e5a02cc0608027130a264c39f831f10fa0b9c3218a9f16920614290936113fe0e3454c49118ace58fc1f8941e92170b2c163839f045e2d6a396c72d13261814b8e48f793ee250a396c0b30c66429c39f831f1326190c5078a0b0a4226ea075ca6516be4d82071c9930c86190431f80c1004e261439f831f02e605c407180eb0166181435146a58eca1484b3495fe8d472a7c2e48633151a15d43b28229030a2efc5128bb3176a227424785210b2106161738b49168e2cfc24788f681d7038c0b881730e7e0c7c8538633138a02cc50a8a0514060dec5078a15140a282c50185750eca5a12071c1712cf605cc10982030416264c32180c1004e261439f831f214e1d1c31981850d460e3407586a504be0aec1ba96950b8a2d9421580e30e5a21f45df875b151a2ecc5da852110b51cb631980c1214e1cfc18f89930c86009c07581712cf60614352828d0cb62982071c9fd28a6038a352c17102e62614163829105460224926872d121624ec4a040eb81821d1c01386a3071a0ddc0b881731326190c39f831f214e18cc4e2891101d51a8e165825f12910616145818481c727f435286a3148a038ca2193f6929305c40b6820b130a0b241b882a3061217149264185830a062419a81731326190c39f831f004e429c060863305960ddc1c6865b1222587c075c94901d52d9eac4805696cb082c10980af24992d7e13082c696bb05849a74b5b8eaa1d4c30d82b92e4e029410e49938e7e0c7c4c94b599ea2041c7ed4a6585fe26141af88e904be0b2a4e6ca6505da27325abc283058d2cde354893e965b123c24a8c20931f263c5044af785ce2cfa54fc93905ce254a54dc48f18412a6613082ca94c34cc47d081071e1d29165228b7d05ce30da351c6a314c1263e2438a0692bb017c1374945892a123c5b8493f927e25721a3cbb1068e148c5da490b92162514173898e951b2b545dc4a7f8ece))))) (q (q (q (ReplayFast.packedGroup 6 0x20a4217800307d151262bd857728b9127641385732892177424e85cb11aa574c65e449d905e225424e85b719cd12762e581110939512641385732891531e69081931b1151262e5944903260f8c4178895110a15e42ba85290b6e3a6aa24c5dd0af615d49c28d21298e4a526aac5770af2199425f449d8af615d424e932b07c515ce6aa85731c3a105420b8e35199e51243ec87d510d222eca8b84970c5a1c4471d55178af615d432c84a0a89317746b6889b032634ca746c5770af219942db9615097d16de2bb857526dd15ce6aa8e8d1c6219942b98d33286a21ac46488ed1c7515ce6aa8e8d1c6217746b685cb0ae6333c01985b70fa209622dbc6650aee15e4a2445738cca17746b68cad0b6e16d42bb85730af241ac03280452aca340ca8b802b025a04ec263886f109a4f847118477252d545e8358cad0ae603dca8b55b3814600aaab2c6650aee15e49c587d1289321ac25f4e8d9aaa17746b68cad0b6e16d42e58573289238d42108ccf20d601947468d33008a04fc015808d01ee545c6818039271653ac3ec87d51c461eb445d80ad0172371c24b92b2aa2f027c94b4e8d9aaa17746b6889b1aaa15dc2ba8e8ca893172c2bb857509c234cc01e82591d1b38ec3ec8711112e15a26aac5dd0b96107420d840f1aaa338c7298d8920d601044418e8d07d601942db85b5105220cc41a87db27c239a444d8d4b008a04fc21d802a9aab17742bb85751aaa32f4020888319ba138465b9295105e22549b78ce6910715dc2bc88829aab17746aa94491ae5220e332888311b5512602085770aea236c41788951cae4dbe38885689aab16bc29994e491074dbc25f48678af215d4294943510c321ac43f4827904e390443388611aaa15ec2bc857528923a84294888310ca52f2a68c8851075515604e80a30fcd4f862bd857727c1209e4308d55007e219c2bd8575104e3a84a2a85cb07d2531e4158863297b196424d482790ce21846aa85790aea564c413549f910a14a2a2ac8611aaa219ca2a8e95007e15ec2ba83e5105220ac3c288630936194c2bc8575293e39742f885070c1614ec631549f8af615e41fc92d300ba36fc1448ceca8bb02542175455807e0f949b7943490cf21846aa88671c8200fc20e841b081e33b47508e5d0be253942838e95286a20dc41783eb0bae51461468d9490cf21846aa886719da108475094498aee15d4a2484dd28a2346aa24c57b0aee113c26e8e731d2a184c2169417a4c250d2433c8671a3621846aa857b0aee113c7398613085a214c3ed828d293a3652433c8611aaa51244339416a8a33a9474a81d3286a58542b554178af615d4a0b54498aee15d444a8ea52887074c2b554358aee15e409984c0a81710bca04c835111d2186a058e4109d63a844308e73281250d443f85790aea14a2a04c8611ce6184ca1a88b7281233b414686591b2a174431554358af615dc41a93e18c2610b2519c13f0055218632c940b1c821394430947f089e346c519943519d931a63be8594946715dc2ba94090212319c63493e1146550d62bd8575051a36549c5810d0fb221a42504861a81639042728e950af615d42278d1b10c2505e32c810d09412186430886b282d50b602e83f8a82f15dc2bc84c1097e548c0968661061637baa05d40b1b2a505c6769409022215ec2ba95d326561272a0bd41728164e146ca542790ca1f52a05c28d281633b2a0bc41b03263a82a05c035022250242bd8575093a218c41583e4a81310742108e4109d63a829f5c66b05f14d1e3ba83c68107020c9a353d98c2610ca9e6c5d704b1498e02a9262a7930a342ee9405277b0a2c0d140818a7202029cfc22b273d4e661d986b50ead4e2611d8596a48f491c13e53738d7614629b1c36728914d3633e8306a6974f0c9c14f038baa52f277fcf031dfe104477e4aad98d60fcc642467b87e62ab233bc67b0cee1d5a99fd3430be21414037927885df5b2c177532b90ca20b2988c6710cde1d5a37ac6f506e937f60ae816526d537ee6fe8dfb04391ac635886af0b914c361a49242a5e704d49428430a5871ad4b3750a78ed2429a89ac76f0e3d429e11484990b21286e31693c5017515060f780b12aad1446288806d08150206359851880ff0204000807e808f08d42a0804702e614dca4b930d0b2e083c0db84a5226a286c4824a578b7616cc3054a1b87b6019404492f284ff17e43ab415fac86182a023c0470a7a4e22023c53d214e150496192a102be011c11a93071435011e125804714ae021ca0a415fa7b64ef485392c32542150411a947304fe295c0dc839d03ea057c043912b282909fe853854104fe08d4a3993bd0afa4c440dc8c8d03de05c40b78181233a16bc9cc5311a7b64b0c853839d28594b0e85392c30a7a08d40b08a1aa587429c2a08a57036a06ec29e816125860fbc04383d9130a505252bc2350afa07bc94b81930e86166250dd32703dd26c650d89b0877f0efc8d449fb94ae27ea986d0a727554bfe22492cd8b7216c43054541a14e08349d5427f8a7a09fa142cbd305c6193c945427f846a51cc2a0824f04fe057c0ac8285214e4ef42be87810b324e2439f92cd25fe06944a392a1034a05bc12789f527a25af297fc2e3030258c41398b28a59b093c950936a8a83429c2a082c7049615049de82612c62182c14185bb11e92ca60af8159076a) (ReplayFast.packedGroup 6 0x33c71e844f1cde15f42c184511d0a54a472c845f2952035432c8b22aa5316042c1849a9bb3033c71e8d5908a21d4c3a0865e819f37640678ce89bb3175c0208d590afa160c6ec844d023a12e473786530c2653ce31594a3aa5223026ecd5dd2709356668c953b1c7a3564737938b0faa22ecad18dd90c2a1744225862b0cb23a126acc5d11ab14abe22f841509fe31526accd191ab233a4a9d8e3d007209643ec87d50f5a22ec95780952b0639642be85831aa213ac2728e9d1d2613fc05c810129463a14a7984b8a55f37a4a5f4d599a3200e49578ea70baa356473782590fb220c4b3b8e3d2bfe0fa2b3bd5a31bb2112cb6181091d0958fe4b788d49ab34abc75385d51a32025401c8d58a55f346401c8243020e4abc72c83d32c7e39bc04a80cf1c7a02e4ae087a50f0637a42778d50ac7f568c6ec96098ba25b0a957d5c1007216042c1936d1b76368473795a31bb20b3c95740cf8bae57fc0674da1812a041c01c8da0ab8316042c1805b00ba5702affc5810b06104c24d8e58abbb160c742840f083a39648358ce8ab671754aee89fe9bd304cc0988de8aa8f199c3328de99bd2565c74954678cca1312a0ec5d7083e033a957c09310792e3e0df814a907b2e3c2d0859f107a0a625c7c25913561f442d39269053126aeaa3825893470d2c957469b847606822afc6b30a2511de34d86930b9101a623b853d00d1126e2f8840488ef01a411d84850b2e01a20e1c1c308ed0d1e02195b280d315e42ba857b068e31ec62c80690a66157a034c575068e15ec24d89a3134215e463d8577190201a427484c907de588c5c786bb0416512a2afc3470abe41ac4d55419845e067a4d9c78507ed0d1e24289b3283a0d1a648c53d2ced2c9e11e83c49493196464d4347ac1226cc2bb85790efa50646488c61092e29240798347164d506629b9676a77f08fc2cb49b58e7a4cb24d9d67b277e15dc2ba9419136a26ccaff946708021b3c24d963ea8cf59ec36793bf2cf650642bb8575093657fc4d989b500d2121443b8481042610e42e486bb28ce4dcaaffd67b0d9e4efca0c96810aea15dc4d989b510ee57fab40c069090a177c22955ff8aea50649df857718ce1214aff87e6a83359ec242843709925062b3ec437283559ee9df85750af215dc6478069090a10dca0c84e308a5110e37b85c908861572943d28729394efe24293beace319c4339963c869f0d3c1e356358be25392affc0f314a2125c93f8c9a8d934984a24449b8bb201a624295ff00d2165424295ff0d9201a424d873d2896080c2cb449b890a57fc034857b0af2126c2ca85970efa08fc63e8a3d092e315224dc069019a1b2223bc1bf005501a636495ff093615ec2bc857500d231ec4d089a308ee132435d96238dee1354a4785c888ef57fc2ba857b00d211dc2bc943718f5135626a963488ef15d42bd80690af231ecaff85f108ee588cb1ac6b72e25588e2ba857b00d2268c4d0857918f61b2424d86f70b9211dca47c43d0aad11de26486c880d31b2423b84c900d126ae4d58e35081e394a4d5c415083638724d4c73f0c86248414786e680d315e42ba8c630d9210dc03485790aea1214b1a4069893612142f8840b00d226aa23bc6c9086e11da2afc55f1c6a1074671455f8842106c667447788ee1b2424d84851352157c10689abac461f9a4d4c4850d9215e42ba8477135226ac24d874727761bda23bc6c92bfe1214b3e84770e9a1d1c23a948f0a2d11de24286c908ee084cb384477890a57fcb3e86c90a2e1d1423b9671886e1f9a23bc20d08ee157a364d5ff0af615dc2bc8575090a59c4b3d8c8f1902319c36496812d0a145c079873d14a2125c32f8c9a8d9359ec36456858aea59ec2bb84852bfe59c42bc8c8f0af63204b3e8401136626d424d87e72d02145c35b963ead0315dc2ba857902e6323ab3ec5150a26084c3a68480ace359c4b3dd5ff2cef12149c45671abfe15ec2bb85790aea12146478c812ce2100cb3b820501ee11dcb3d967d08aa012c021948cacfb15d42bb89b30af2323c1ef96b6acf715d42bb89b30af2323c1ef96b70aee15d42bc8c8f00a60124a4656778af615dc2ba8c81090a1b243f38579191e59c420089b307be126c21c85c90aee15d42bc84cb191d1b262bb85750af2323c633857b1902126c3218c9b092e29443648920ace315d42bb857b190215e464783df2bfe1214b3884810e9a50dab38c5750aee26cc2bd8c810af2323caff849b090a084c9b985190e9a1adc23d963f88721722b1ac47b2e1e190c525849719294e4e23d847d0e8e4e4aa0cc5570ab21d1ca0c5629a9d64e2a453c1c5114d57fe29985790aea14f424295ff0af631ec24d96230fce11ec07d94c8ac4715e42ba89a90af631ec2bb8c8f13561d1c43b84cf0aad1bde37b86fb0b91587632187e6ac2b175438a89feabff15ec2bc96152bfe10dc2ba853d18f55856aff85370aea10dc2bd8bceabff57fc29b96098aea15dc5ee55ff8af215dc2ba853d191d57f6490860b0be21202af8c5ef0d6e1722ab2c7710cbd51762bd857728b9545e44a856aa98f1de42ca540990ca20e2465c881119521ce43988d08c2f15ec2bb809b0c2e10d224dc5db09352d26a638cbc904f4f84a0485b68ae711dc282449d8fb64e2a24dc49d104e15cc71d87110af615d432c8b490935517641c8785109a)) (q (ReplayFast.packedGroup 6 0x383c0f98d132aa2374400880971832114473e83858ba20b3c32c96d283e70a6c6c3803903e630641d883b527161f443ec92690f5a179c6e8950329c2399a14dc011012e06bc70796491a26498c15d8dd118320b3cb2387ef0f5a07cca5c802f051a33820f9c3af035e383c1d881c9073e1c0460c81f30536361c2e883851a2655446e882cf2dad0e1614d8d870ba20ebc1d881af1c1e07241cf81f30e024ec214dc74b075e0ec40d78e0f03920e7c3a1871f1d32004404b96491a26074c2778d4883e70ec41da86150c263744a818e66835f06bc1bb94d8835f06bc6a483770762081c10783af1d3207c40ea8a76835f0ec41d9943b1bce0a6c74f81af1b0e0ddc3a58743040e083c1d78e990e461c545d78bbf06aa0de46e88a892a9207ca14dc01109de025a0d7c011012e13bc0088097035e139474541af9d3e3a642ea961511a61f6c12b401187620ecc0088e9f035e33e46f341af80223a7c1d28dd1053606bc6c395ad1afa383a0d7c29b01620e946e885cf07c2094c020955704b21f5c40c81af039207ac7078e9906aa0e120d7c3a51ba2173c02082590faa22ec14d80b107c2094caab80111d3e553c38081af1c1e0d54459429b874a37442e78d13007617a46c3829b039236c4a5c429b874a374468985e91b0e0a6c70786150b9e0ec41d793b10e020e7a14dc29b24d21f449c545e99a2600ec1d28dd100223a7c2e78b95039217a470781d12b4a35222f4cc1907620ebc1cf87012a9e17a445b4b95983252e4381c7a50bd349a42f3c2cf2c8d0e962e783b1076a540c73383a51c1e1c0c2f381c90bd2344c04a82c28e0700ec0208d132a92361a2f3c3a51c1e0ed41d895031cce004474f85cf1832085410c8207041e179c3818d13195e361c1458dfb06222e52657c0950c264e2c9d887d90f5a02f41be88b389ce1f7c7454703874a383c2f4c3b50762540c73395491b0e396c74c45e7874a383c1da83b12a06399c1f08d490262179c05895492aad179e689809503a255d405e43a5876a0ec4a81955104cf0f8422c41af87620ebc1cf40118b9e0f441d883b51a023744a818e670c263644689803b265202544148833105e20d43de88c7086610c422e80111a92184c60c81af1bce52bc6c641af8256091433381310f9e1e0c13395fa802330641228caf074a54f46f386670f9e17ac2f485e71ca241ac670805b002204dc0d7868b0d1a1d6c381871127f222ca6c8d5492a76361a6b5c03f1b2534066b58d011a2535aeae58e989a0354ec6c385dd0b9e306468088b7117e49a441882cf24ce0faa680c61524ca4c8c7074ce98b025042666c77d0962197a25bc77d096e197a1acc1ab06b133063328133198132c60df84d10ab128ce1b0830c8f27011451945518b1e1e4c2a846ff8dfe229c0e293d2935f1d944d74cad8efe0f1a5aac395268d20f609b93ea8f0f180c30385c88c5300e4b144357849e4ba218ec6b5248509a6a0a81ec8133558c136409798320ec41d983b5107a33a46e2955519623404aa58ddd012e0b04701835516aa0c441458df2812f30646c88ccd00b632c4aa58ddd1a0233a46e286152aaa20f465683b1074a0ed41d78d6b2aae0b142e896d1006607ac3c3825913560e7c04c80970fa217a42f3870124d21f74314829704d2195c1ab831d0e7229b45a182230f9136461478ce92a963774aaa8c1907660ed46f98d5986222cfa658cce9107a02c4163828d19613466234906a996333a46e295552c8e1fbc3d695050162333465894d699d333a46808d19020e33346ac8ce91a0234640838ccd1b220ed41d895031c4230649c587d10fba20d4abc84311c3611748354d9199d2340468c82eb020e36446664dbb806e074405e4d9199d234041da83b12a0638843098d511ab30a346b54d518ba254c49c54d1999d234041da83b12a06388468c8d6b1a634e2c01c93710fb134661da83b12a0638846748d010c2620f415d8e031a6237741468cb11a3204d471f87af11824992698c3b1076636f4aa0953d1c5e38fc5fe8d309a330ed41d895031c4233a4680950507aa30641228ccd1962016c09a87a50f0604dc0988e2f09ce34c2674c83d057a35acaa88e030ba2095c3ea88bb076a0ec4a818e210c2638e241ecce9107a37cc60c83b3076a2b1c188954b1bb933a641e8df31a3233a410c95551a4a2e82674c3b5075e276467486092cc5346660c83b107660ed41d78acb15e2555418882b3056237742e0953499d30ecc1da96fb066e5b9241ec83d1a4a086410383b5075e33a44ec828f024133a641e83b1076a0acc3069533051635aa41ed555076a2b123c3cdc51832555441e41278c7a5bb2067cce90f0e12143a9821b0e8215f41048583019e113c0938d18819f39bca948e590f0e117c06784850ea61d042c1865f0cb2316a067c787019e3644a948e59082e356268cc65f29511e1e742878719d338f40678d91051a33a401a95ff0b9e235441987a32b8201f23c3c0cf1b2211442258d191cde0f5404a86130f0e00bc6ac4787819e3644a948e592a8e3a9c27184e909de3a4c74e8d511bd21e1c1418dba8f0f13fc0678d91048a017c3c387891bb1551ea948e59019e36442e69547050636ec12285eb151e22ac6f487891aa213ac2728e9d1d2613fc6ecd2d3083235661468ce8964755cc0a94a8f848a2a3a067cdd91ab2) (q (ReplayFast.packedGroup 6 0xa42da8025289a56bcadf908d06160c24921831d0e7a1d14a3a869e8a930f6c86385eb00be1714014803b012a59442a48829211a1f74184830f04dd451641a9536a27b022c010510ba1ca0f648ff80410bae0f6c90b8021004a170c147828904b2470c88e87d100be17ac4d587dd059a599c13782b9062246041af83cf23c5366e9518d9a9e6b1f6caa645bd8dbe57ba1e7c3b92916254a17dc0390c263544176813480430f641ee802123da0bec1ed85bd0c2616d430586531e5a0f7c8fd91e9079e23ec85d8283220609142f58f35240219942e692bc9e6b00841ec83db1e5a0bec2de85b50c16194c1ee91ed0c2623ec85d828322063cd48f485c50052442c380862d116e1f744ae830f06220c248b4510b85f617142da869e91f700cc47d4f3585f60f640108f2d07ba47b42da85bd2332182c145865321763bfe0198e1b8c2623ee2e894f285f70f6401082fb21761824abe8e1b07b200847968101022223ec8fa93211deb4cec25c4e1b80420f64796803307b647a402e81568e07041c04a80b906771e9c3cd807685f70f640108f2d07ba47b42da801905160a0c8cc910305f64734929932305763ed489e802f020e1c0c09a4249806617ac4d5402192aa0f6c1ee8021082600d490282490ca655fa124c02108260f6cb1882490516469417d91d50506442c1ed80350b6a0064929932305763ef48a281071c350bee1bb83b912a61dec1e3402184920a0c1ee8f3907b63cd412480211dd625743f088bb05f6194c196c5cf25690bee1ed8f351dd625743f1880b0b6a0064b18828b1e26494c2e28029129a0bec35a832d12720c2c14e8bea849300841ed83d92d46510419d824908263bac4ae87dd0fa24f32124c33b1dea09241484ef587b60f7490283d92d46175ca2085b50b7a182c32986132a624f32124c3d907b65a8c1ef921128821b7c90c866504910cee14383d907b65a8c2eb944100420f7419d8413240a46944a6946b04b209c4b1887d71272202c17d433b87b63cd478983d907b65a8c2eb94410042584c2da85bd07be253412c945f04e21f5c4ac893910160fcc4ab82fb094e182a17dc6c30c120cec073c2e912cd00861ed83d9004216f41ef830f1dea5a8c0738f3505f609f41439321047a3c4c19b895701660fcc6e2895885f70f6c1ec85c5061e00a41848ef52d46039c77f85d728820bea77ac5c5061e00a418482830516527a073c3df07b6104c90885c5061e00a418491710cd600d41ec962f01ce527c124c5d707b60f74902946b04b258c43eb86c30dbe231c77a40e78bae0f7c1ed8413242217141878029061245c409b824907ba481401a8021079e16f413e8287264208f48d283370166255ca35825912ce1f446e2863701ce4fcc4ac4ef58d16486217dc3df1e8e04dc33583dd1e720f6c79a82430b860f3c775825900be1f443c187dd0256026c04a957905f63bd475c82cd06a6542aa4fc3db293e104c8b891a50622442aa4fc3d907b63bfc78983111dd551ae3298c04a8d31de49be5441806a010476f54118b9e23529fcd2bf07d14ec63a2873b0dcd25762f5895ca7470cdc059530382e614cc28a52a184e22fac9af829d061538e6013865e8b1f104c7dc434d894e0f6c1ee930c847b163c4a9823d069a2f2cb18432f86860cbc1af83c4865f08e41a181711c720cba4bfc74d05bd25f63ba93028b1f163c481423384660d322c7c9530b1e0e5c1a58233078a17142da83d907ba0f7c4bf869f12fa13e24bfc23328d125f60f584588b1f254c95080250032037c48a93db15da02c4974895f0b1e25f4627897e92fb4fdc44f87c1276251acb02897c8b1f4ba49d1858f0ac625cc995895a8b1f163c9d8c3770bd1163e0d582212c061f0444f858f0eb20c7a9d1c1ab079e4ec41be93f702f24e8c123863aa5d30f641ee92e892fb25f40d49430a7d718ec9fb53d38eea0c7a9d8c9150ace257a9bcc1730a294da63b996a8a68f0f64b92533b847651ca995c3dd07be55ba990c64f26411cbe1f993e30a3e1cba990c3db07ba03f4241530d8c8611ea394c0fd0e514ba6242845292d7567c95b814524ed0d261a4896a991b08bc64652a386fe29da6cdcd9b14ed499e11796f89d4f129cb504e9f8cb205e274ec37b273d127e995849e9d330a741cf82ca9d2755fc6bb4e8b871a4de2742c1c12e5123763b488dc9cfb08942b187c491bb149446e4e6f8a664cb2733c0ab08910d9e30f8367057139662438be496ef190c5bb4e5196565bda71fc63b26d138f6b3c90d89c731cf49734467a0b204347b143018602119a717c5b12a291fa695987e90ff132963598ca49bbb03dc6ee46978d221a5c2e44e2187264cea594c22f1652068258ecb1d227125be994803b12dd386eb3f85e69c1f1acc28b4d8d8b823632701d2a321ed37ce33382fa9bd319140134de78596028416240e9807e04c407481529bbb11143f34dd9a56e4a7a6e8c0f105c537160b986b30a72145a6dec0e50a3e4e6ca2090a69b6314f49c44d91854a1bf41ba4d8d854223d26c3c7730b3135f602d807c8fd71fac3f982f09a9311a4b504d13a93e20ea680d5d525950266167809899c311a42044caf8d6a4c325cad25d27b122ce35385230d9917a61a5948a874b06ac1be81de869f190c201848085371dec1a741f3851e46da0d7d3210d3d004614d8d87035e) (ReplayFast.packedGroup 6 0x3bac20e9102a2e316fc2f985f100e200aa5fcc5d12dc12a5e85d8edf006a55fc8684a9596862ec45d98b97024e2ed2545cc3316d22fe40938c3a94df29bc5458a95024e2a5a0fcc767111a0cdc35481f8a2d314cc977513d8b92239c305479184861e42885c52f0b32080ca254f33873207d2794c5f3049a267a743c2bb24c53a0e018807c84ff17d413f4b2989a619d40a5401980322ca234bc0190d2d39fe00c94329b1b00646c6479380321e4a3c3c0190f0d11de00c8476868f00641a34e798032588a221c01908851bde00c86f69cc30064af841c38032070a134c01904d137f600c8dfc9c930064a0a4c4b8032312a358c0190d6138ae00c93de93eb00644fa4a4580322912489c01912252d9600c8b64957f006455f4877803221da6eec0192c65366e00c949a9aff00649e84d41803251ea686c0192931329600c93c098430064a274be780324fa25dec01925bd2cce00c9334951f006496b4a6580322ef2061c019018528ce00c931e93e700649b048f5803223d24dfc019260126e600c92ec936f006492d49ad8032493a4d2c0192499268600c92508057006401545c9803217224cfc0192506187c23b499b8e2218b2477c8ef0e221eac3d788c711821a344c6c5ab11d5260695a862d23e21c448f749798cca25dea9c952d2ba125ce107913c89ef16cc27b4967876e366a4afc38f27f90cbe11c832e91671d8c45944d58b761352379c6f30e3d152e07c854a920f176461045c78b8e241a1a6c51f0699256e2988ca492b31db44f9434f81f60d3a4abc14514652556379855c92a7174cb28408382de020a010c0a10041253e3238ddc80d301a46a0494d80d238aa49ec0691d0524e60348d7e926f01a4686492f80d23982495c0691cf124760348e86923301a4724491580d239fa486c019059a09049b540b7806e02da484c48716651f1611287c489ef16ec27b49078d72267a457c25112ed073628f81cc914f1744b684389857e0e22446c7672e1118ce2e786268a8f299448c408182e60202232c2dd06af1cfc10292e6848324dc45382412cca22bc484848f120e2432120c9370482599447f4241926e09044a896af29490906453893705da092c1278909120e09041bb82c5125d0906072822906ae092c126824f294a0b743a686330e8e0834109824112f2119419a8337052226fc835808113361cbc4d644658eda0e9c446939f2d56208c28e885d08ca118c1f8842b0a3215744d689b70d5a05ac2a3490986ae093412792cf1349229e4538937120e26e4b3294a512121cfc176831f1319241e126824f259d240e37a839a915f229c49b8357120622bc4844903914e24dc1ab849909222682457c48d120d0d5e07e864f06ad1b96125824d0dca0a42453c937294a093c12682dd040a1cfc9c846db8c1237a2369c0d5130902fe3b280be8d6b141c5e944af81e612ba352c6d30db61d5a2e2c05d0bd6557a2c6cc71154e159463343ddac2616341ee841b08223cca2e1c5eb151d16d62da8419084248322dacf43082a3cda2c6c3dd1e52105479543dd8832108420f91e687b70df45df43d99f56477c0e9902c879f006410980f701f606943c981a0875b21ac6c0434d8c7a5c62010c2bf26c5006600c89810a7e008211ec5eb02662a3a0fec6b5066107b63af858c81cf00d4a88402997ce054a012c22f03d90066059801922d2256200cc34d01ce4ba4014890307b20f7422c80b1069a2554014932b0032037448e4019804a006406f822913021d94a3788a9104a08f40fe8914847b1d9435286830e4e0ddc1ca83c112a507f64c081fd2742256a0fec335079d00a69748029069a039e9b4895e8053255401489810eca27cc44e8855114221e407389392642255c0fe863712ce12d49a340e784561d944c083db039a255c97a80e680531d9411b86a7069a4cac4c0823d12a64c3c01483ad072e256c48a894f12724fcc49540298b8a00a42e1838b121647ec9a443ad87520eb449e43df8eea59d21a6c9731302247401085c50b6a1a7c01480b30eb645a429e895912be25541a68939264208f44ab822b090e1644450887927c625341ef833525410f7e9908957047a08ac3ad8487221659ca1a6d16912b215e44c0802112aa14f44af83df22161d6c8b89367122a159c11281cd0b1a255c44e88af0c720d344b343df87ba0f7c37586e9129e229c4ad53f387b618e431e896725ea255a885c3db07be1a9c354910aa6cf05841ec83df09f14d96278819509f14af60459364839b18f40e651698a6645a26c3c37d26cd260628e9169257a14744c0946912bd26064c083df0a3a0f6427885c50b6a08eca398d870d3d4f3610581a0a57b255428f895890c314b427f81370cd6218426152a3851a068a90cd59107c947ee1a1830883bb088c0d681dca2e30e9c1d6823d127145a61ed83df26f144f61088756a2172534a2f8958942f0c3c41e47fb8ff6202419e47cd8fba257218eca171179008618e828d0041131e2bc8577098d0f3e1bb83ce8a93090c2e886130f9a096218ec95500420f641ed83dd07be442c18e91e923da47ec2a284f302fe14541ed83dd07be256c4ac94310aae0fcc10687470906255a18ec3df063a54ec86f431d87ba0c74a9d90d0863b44f4885953b00420a2483a831d1ef2173c2a4431d8a8a0f7c1ec84f3004206440b084f10b8a)))) (q (q (ReplayFast.packedGroup 6 0x17143a78217066213cc4c88ce51aea10446b74ce58b8a1d3c10b8331173654ec70f4b9b8b0210446d28de11c660c4427f8b9a99b713bc6fa4cd98b8a085c104951c99ab17149f94ab18bb216cc2ed93d08cf716042c1867b1561332e3888e1898c3161c51a4851ab4e11222e2c2870b891f2e4288cbf082635ba2e2c28f051617143e582170412332c66a8c611add335614585c51996362c65f8d5b0f96085c1048035083e0f9441487852a5235d40cf8d4709ce3612665c5c505161f2c2748d6f1ab632fca948d751547104ca4145c58f9654a42e2953b051e2a8c27684e909be34d470f8cd11c6600f409992cb0f3e1ee4aec4aa3851e2a8ca9d87cb042e082471b8c6189de067a551d53b0b8a54a43e5828f0a3a085c2be8581041215fc0cf890509ce13bc7198e1f09fe3184631856315451716a948db70b8a332c20f8411051e3352665d5291c3e10641478cd08b8b36dc3e585c510be13b4a94819b2a76369469a8e1f19a200f42f5805f0ba2184c4d596e105d623ea557cccb0826382242fd53b1c6d17166db87cb10be2abcaca85c51c6e3954209828f19c91716aca87cb09be17147274aaf9cd6137c732485f9b6e12ec42f952903362abc7128e4708263362557c19b2a521f2c27683d71b6e090cad185c51b4e34e470f8cd51b9a016c01e81330bae441420e88291c961e0c22680931a111716ad1819b0f9613b46db821b0afa160c557844d1d622e8425c86530b8a334465c8cc5196a074cadb45c5882636946e48d05020e1712557caaf1c5a104c66d485f89e638dc73595951caa104c42f4db78f9613bc274821704120a3c0cf4db5a7164a6ca9b4d63861e0c226a3c4ff25a5350e2be857f0b1a57e42b18561155134fe01c8f02955f103c20b8cd090bf064467247cb8b02160c55787cb0936397a3e5caaf0f96358c3a087490e3e175469f8d432a5234e427284eb0e22393c72a866510be1a1446488cd106a21ac45d8d471c8e15146a6d3d9001a519a6a3d5a32a7237326a1c5810b06126c70f4d3f8e221f2c2ea9105105e231c1f08aaf192e4d942c085832b2e126c6f14c978baa36da557c7cb1ac62ab464b8aaf0baa350c0ca8d3509f24414acb8d3f0cce34b26a1c3d327a219846a185eb1b4a01049904d438baa090c69f91050d1a23243e786130c2a3894ad18dc89a7f1754ad44aaf8516358c3e58aad07a6090c6e08d571c8617ac4a19105105206549e88661155d325e6b187111aae065464b4d2b8e22390a64bc28b1ac61f2c55683d304864f4433089430e22370472185eb220a20a4557c7cf0c2618546ed4aad87a6090c3a087490e3e16042bf85830ba22abc27584dd1aae34a46a387110bd6199464b8aad1925325e6a385451a7e568c7408d2a955f1d043a4871f0afa160464b8d571d4613946a18e9709fe2abc2b0854518c639d420a844b1d112abe2be85810afe323c0b08aae992f0f4c2bf85830e22350c6da8d4d0bd613947478665192e2ab49ef95a31ba63a0630a92b8992f15f42c0857f0b06324c64b8c7f18ca4f7c243844b1d01350e2be8581042215fc9f18c93192e158c2c38d4315614f8e2be82110afe4f8c6388c6b0b0e158c5548d43a75605842288d42a7c715f42c1851f19330fcc6454c7790be15f42c08c771932147c654485f8b02217c6afc5250a42319242fc57d0b02325c2918c708f97358c3a087490e3e0a2c19a85810afe365c6ad8d230b9a50cc12287111abe51a46bd947507aa1f2c41895291aea217c6b784e509d636149f18d8b09fe324a42fc3e30822217aa34cd970e2250cc2e694692b2a35d2a34cd5f048a51ea6b1c28b28d2365c6ad85cd048a1c446af8d6328e635ecaca8d7528f70f4c2f592b8a8e7365c6b1824528ea51ca6b1c6650cce358c6c254758b02160c2f285eb080a35d2a39c3d51abe365c2e687cf119223b26afc6130c2a35ecad18d5ea8d31744a3494732b2e37c409894bea8e700f40a684f509f23a5ca9481330336397c67782590fb24c5c3d0814f2596074c20b8d1d08a23a22a35d31711a223b2a34c03d04b21f5c3ea88c71176517e388868d0b5618baa27c2570fae1f5446388bb28831a342d59264a867198433295851b09358eacb8d62939f275c4e7856113a150c60838d04a82b199c47648c5848a199c1e985eb0b9a1c4446253fd8f7a23026b5cd6b25294fce10b820903494fa63a487410e3d33de67b8d22916b1774991466d8cda22d29f1cd7b0a8a361242fcd8b10be348a9efce6b0a8a3a3a948c71125214f4627d958509e14f064a88be8a7431cec3a294b0a72318144f9865ea6d72ccc73f536783e63d029b0c3af0efe19da9a4cbf525154d1e15f81e924e94cd607b80fb18414cae09984c2a643174c38895a911b547c68f881770a2916f62ec85bc92a32a0c2b28bdc91ff090447f82e705d6258c5e58950a60306ec980531f84a209341a2935ea61f1acc37352f589564bd2980c0dd275547ee2b291faa5eb1df493e52edaa9e4974a7152e98efa5aa296fc217043601c22a0c20f040e150296bc9a5033d4a860369626846308c4069925b9c9207ba928c0ad0c420ad2927c0fb0055493619b972292db13244b6944aa3f706b49a296c72d9115460d682250aa147c628994390d6e0c228f7c0010016054a3f5c7eb2c8d0feea8d83faa20704cc2624eeba22a) (q (ReplayFast.packedGroup 6 0x104c8ea4d758b2e16541019494928325049fb4169840a05a24b8c3b302e208723b3c22705da0b9c5f68b5315de35d46f480b3199a2f343b38be90a4a1254a3788a111b225c41dc8d7b199a2fa45e685252cde02fc5d14d7b8d425ae24b8c9712d120cd419b8ba32cde2fac35c86bd054218142e44d7585da18245f64ceb8c42093c39e874d0bde1ac46754d6f9cc223e226ac40509aa56826b5c4c9291d359e1af92b694d308ec0b98a689ab724341724d5780d6019c10e4d43857a566a69cc665265534d62e993809a5f078c10e4d2d8d6614e43734d2b81520872694c3510345348e2ea94b711a61f6cb294d1d8cba1d5a682c5d104ad033e067936099ef033c9504cdf819e3ca213fc0cf04fd3366067913c933f033c4cf46a5819e1a92668c0cf2699331e0678e50991b033c6464019819e0062318c0cf0c613316067956a9987033cb0d415f819e057a595c0cf165519de0678676997f033c9884cb9819e491a65ac0cf273132660679296992f033cb21467d819e19f25dec0cf1779324e067945a94cb033c5324bef819e2fba031c0cf00c531de06792a69893033c94748e7819e239a2fbc0cf0bed1b5e06786d6937f033c4df4c1f819e4a0a5e1c0cf25b12abe0679298955b033c9394aa3819e49c24dbc0cf136d2a06067926e8273033c09c4757819e1d5a10ec0cf043921ce35886e68f9b033c95084088ea7196447d4687801a001405c42098e221a1c31740cf8412033a3a7c37f273d1d2696292b48e832f1c2908bc28cf710749c245c5835a39f22c1c5d326e91606aed815281330f54122809b013115fe01a8b93083e016ca80457dabc6351a186c7851a8d086e0198d7c842f0c3c183421188322ac2104c5c5042e08243a9821b09d606743a9821b09ba0c34108828d1b09084618687cd0afe0842186c7530436137427584e92a520c3472f8d391c9e00f43e695b2861b0a242c0830d0f9a15f2186c03d0b8a1d3c10b83310ea6086c26e84e91d2e17543888259289e1f643eb87d51c1a4c5c46388bb0d1a325caa786611bca373caec835f025a0c322c0c75304360a242748aac8afb15fc3a9821b09d21d043a4871f0afa39d46ed844f0c2a4ecc68e457d826615f42c18665183e23b40e488c91a8621aca3384c30ac632622bfc753043613a43a087490e3e13aca9485810afe160c2a28c8518d6324c1f98e5f1a7219946c0887311d908463a9821b09d21d043a4871f0f9a0a343a9821b09d654a410482111aea35ec22781ef19ee19ec6a147cd8e221f343a9821b09d234aa3e6c5d10ea6086c27584e90e2231246ab47cb906a21acabb421b8ea61f340c987cb19a21d4c3e684ed1c861384719857d0afe058410d8d6f006656cc4a8c9510ace1584540421b8f9a056c0b187530a7e1f2c66885c51bea54a410d82170e8208243a7824b0bba0a0ca02833125be562c01592e7019650c44e247cb8f9a1d4c0c9953b0ea61f342768c77198e54ec63b85d3154609941418cbf0f963362551c7530f9a13845518cc31b5e00d43329320954754ec63b8aaf154632fa557ccb90ea61f3427685c50e921d041048aaf06ee1c541e4872307722efa557cc770bd61d4c3e684ed2a521d243a0857d0afe32d43918aaf178932d62ee87cd280a1d4c27084ed18ee1d243a0857d0afe0b0415d871f178a104c66f8cb5198a1994ae74cef8826336601a9512998f365c67784130506520c6e04cb98ea61f342e28cb90326331a65ccc7708261d4c3e684ed0b8a38042e988d510661e8c01a92cb18ed1f3663b8cd909f232e469187cd007e565c6828df11a520fac2eb8d2b851a365a694c1311b25341601f85810afe35ac09684db0cc24c823e6c5c52b2e0a246978d571a5a34a42e983110f9a441468247cd8f9a20a2691c2170b8a08240ce4cb999b213e4acb8d351c86378409886671972336ea358152997334d465c803d051a35ba66cccdb1972348c69a803d19b1348e01f80411a0b0a346914cb99a0a00fc01a8cb89a0b34d40188cd099b7336c6828cd999b235ba682ccdb1a6a1d4c26f8e3302663396aec87b90fae095266dccd92a761d4c26f8d851a4604cc0a987b9105e236a66cc5c5042e082466ac28d033931de3a995291c3e31dc27684df1a72393c01f81331b2654a469c8ccb807e236a63bd5291c3e397c63b84f91a72565c9ac8de298ef1d4ca9484e11c9e19949909529006a57325cdc31110792ac627f8d4729ee530a42fc7cd0fa11d4e2e2821719b254a41048cd50342053414687531caa362c42f8ea30baa54ac5568e368ea7336c66a85c50412085c0d0828d19b254a43a0874f0ea62ac437393e91cbe1c4463b4ab19aea139c2778ce5270a387a3a9cd052c0e23fc3a087530cbe336c2e28209042e06849738cd915621d245cd871f0d2a13bc3008a330b92110422c80a10c452e6e2e28209042e06840b0874f0662086c3a08d4308222e6c3738c77199634ac1d1839f08a2112c7428a329737139c27789911735336e66a85c50412085c0d0828d02c23414329952904361d04108874f1bf637dc6b38da51a86356c2088cdb0dcd36962e287490e821c0438f862d09de22fc6fa8831008210441f24d5b8b8a350c63b84110e2237d42778e009a130b2c16382a5073d341666a8cd904361d4c171874104121714973808b13f5217e277885e99cb) (ReplayFast.packedGroup 6 0xef47f98fe91fba3fac7a983d300be17ac309826f1fea13a42718ff11fde13fc2a29537119e301c3c6c853109e1e9445b8797106e4ad4abc84c10b130bac343426f8c26091438888eb115a173495c88b71fde198433387dd1fc209bc0a48d62877b090c42f90411ff6414c7ae805f0bd617449c580390fa21f5c3ea89ab0fba231c45d82d305a209bc18b83bd28be41521dec7851a7613a42719051209e13fc04883ff045b1e3408581cf0b120ef4116485f90be28e47b38f5b1eca13a427185d11ec63d8427f89329473174404a803904b21f443ec87d50fba20d43d688bb1c9602f430992b527b218bc17585651471217e2ea82570fa21f643ea87dd0f5a22ec42f8e4b0c264ad447582eb14734124abc900090bf54947b2446785120a34835846709d2137442f8a3918063fbc602904e980741ac146828908ce13a426e885f1472300c7f98fe91fba3fd47f58e85848a31ce2f588ac980741ac146828908ce13a426e885f1472300a62fc6290b4231ca601c24318063a14833900120a6196462f4e858ba2196418e905508be3a0695a925d2b55300e60290409473113c51c9045209631bc8244a3987a628e47f98fdd1fea3fbc7a9824500be17ac33286590b9a1c44086899b2572557c45b88bf1fbe28c643587ad015a1a1c5184a398ba2300c82f8f65007228e2601cc0320c23d8473ec659271639ae962899a980717447358039180539ae7b38c6f8cb20c72601ca391ece1c44ad94a3984b21f643d687d110d6043405c8687011a28c432c8d50946316ac30684c50a86112242fc46709ba0a24146906b20863ff47f6805f0bd628c4826844f10bd28c626e905709d2417412288ad20b5119e144828d1472300c2338ffd1fda416482b805f0bd613fc5184c078a8a16842d1953724c212fa518d05b20ae174442f844f209a24ce2a288cf0fa20964001800527b2498426048cf906a21ac9ec800d0981217e2e884571ebe00e44d582cd059e378480544678116397c6018a39051241ac6d894a908ce37a432f906320be400439e877f082a13fc28986e314620b9c6114467851e0a240458c031cbe28e41468e6b0bb6233c2338fff070a40342e888ff20d652a43008de90cbe1cf43bf87710a2624d438b903110be24cca9794a11bf60cdc1f98c0690bf1254b8f85672d820afc7b144679ffe31bc2cb94a91bd2197c233877f14420cdc42f8d0488cf28d462c846708be113c82848cf85120a3c20a8587119d39ae7f98fdd1fe23fbc72cc4150b0e13fc728cd131a8d35d695784150b0e35d462c4c73821a0254a938e4a980728e404585db20d6410c82390490b0e397c144828f126631cc467c8cf0b2f0f342cac5970b2a081439f877d05c626c2467c93311fe0a24a5486011bd2233c6fd8c27066e300a639c5231b624de4a50493398e631bc6f4865f0efa24ca51cc08b20d6138c51c90472086412c72f94c49473138c144828d147241648328ff120c63ffc2ea805f0bd639642338f632e5a394412c89ab2d821f443ec82cd03ae1f743d6903112ba392c188905120220d7ca814e59889e4144602c659180928e627184bb01160a3451c844f1cb239ac6f2905b209a175473ac71129da095a735c4151cbe31bc362906720aa161c22f865918b64ba462c4c6f98e6514c6374e659bd24f3a72ccfed1fea3fac20a8e5f0d8a399251cc4e301160a3472c8fed1fea3d4c20a8e5f0d8a043451c4e6588be317272cc4e30976022c72c84151cbe39940868f671eca1b142c38c7318df4ba46374e6589c60a3c51c86c520ce161c51a92e9079a38644d84e5f8c121674a544e599bca416c7af85d50d8a00e412c8d3f0faa16ac45d88ea9cab268428a4e519ec65b0c8064e4f8cb2266a725c0390269391e268947e9197232c2934e43888200aa71bc6b32e2538ce3098d509c5b1d040594e2588ee21ca70fc69f0b7623fc0a1817f1c4a08749688e1e9c4b029470fc2c72d9d386647f8289051e012429e96a904761cfc51980231cfd38366d894a89c1302ac0538c989c0354bc4e293a32c4137eeabd873d0d7217246fbc63f0cbd37d697184489be31754ad989ff000a00e44648fcd10d6113ca338545243d379691a84e520b9378e33392b8931f263c5074de1aa0651fcad04ddb95c22ba42438ae2991719f41844c5f8bd63732246c48d18be122472c4c5f891a2f442498bce8aab1554600c61d0891210642094a6926724cc52c4a9ba1b61c5c8544a199432123c6004a219536288249acc5f126a322c2458a5a926b125449a4c5f9476317c2478c709ba7173438892ec9b9f02540e98037017a55cc0a848f3862223ca2aec6f70ab90c762e68711063a266a6e6c61307aa173433292bb256908f61e9823c8f9704cc0e980370f961ecc0aa4dc18cca36026a6c6132a6d0bde18882f6915b173430983d50a8a199445685ad109a20dc6a64b23806e2c8c09a423d8cca173404a80370c2608f23a0cdc10e8137264a88aee9b8314942918bd69b6f1d5c38f8daf87620e7a0a1c4f50342050c26d820b134a10fc2ae4da79eda42840e98fe2891b2f245e0848d178d2c4eb828b1b1626148458b4da58ace158455241c1838206f40154d978dce1abc184484192ce365c5cb8bb310822ed26cbc8f712ce364e28f8bb49b17134c27a484187e64e3c42084249b0b00bca6b4d7b9e46))) (q (ReplayFast.packedGroup 6 0x40418b91b1089e42841379023234e43e47d384eb2716119c8e1430d882a0c3218bc31720363f8c2278e7d1ea90c5e27584e507f615f42c38597062e10548d6844f077a3e8a2cbd19f089e39f47ce457da35e113c73e8fa4862f10542be844f062e43ca2bec587082a19641de899b1efe0c3445b43fba0d2425c84f909d082a0c5e6a38659107222ec4cd4101801e0a3c146906b0202425c7f184eb09ca427c85081cb213904061ea800f05120a3c83582430baa04041378665204613ac8d391c321f2117c20a805f0bd6184c1fd426fa04613948df4101890a003c144828f20d6040410482d309ca468c13791bc845b10542c3822c85a71214810901904df10542c3845f045b31649df8596841313ac26e901e8203090c0078289051e41ac08084eb1fee31cc80c4101801e0a24147906b0a8a090c08081cb18e643da080c5d5234a161c32c8711256a15a4048c897117d003e0078091180a04020e5c45f090a35d2080c091001e09bc144906b0202139427786130396485490d920f08a236d47e041cb89ca13bc2758d050fa2082401c81ca8413082416984511bca08b491c42d39fb23f54116c4ff0a8a233a104d23b08a23f6a0e5c5d10c2634143ea88bb0c5e1f643d687d1106a1f74a9980951a624f6405e82eb0aca55e489041018122003c13784e509d60a24147906b0baa08241168039012a072c12c87d90f5a02e408086131aa2194c25c83cd1c3227ea116c5d504ae1f5445d87d7118e1f442ea83d50486184c3178711045a11447c28fd30bd6570a116c5d50afa48cc36295c884131754104822d08a215f436285ad29763412116c5d51cea3efa104c5d5085600e404a82590fa21f5c41a88c70b5a1b14b1d93d88397175401c809504b21f443ec87d70fba20d43d688c72892392c05e81030216082491992311cee444c0e586c52af2257469f868f05a60c6418b86630e1a4be2104c5d5007209643e8886b0fba1994ad98f030eb61b1488a8e7b246e55e44ae854503961c141699423097d0246007826f09ca13ac8358091041208b42ea82570fae231c2d686c5242e31bc90845ad8d161a3c33287112425082600780910baa09bc27284eb0412112c12b87d7118e15f4362868b0d1e199438892328afb48c491b87111be1082610486c52456489490f871108a256cc01c857c84131754104857d08a2487433294b31a0915f62ea8fc71f861c4468294bb13fd08262ea803904b23c0c3eb87d50cca231c45d8209244d08b6007809104de139427582890baa196468295330fa21f5c3ea85ab0c1a18543ee88c711761a2c4cd86c5223a48ac8aa9579015a5684166947f05710246007826f09ca13bc275828920d608b4048922f2482448491f844f08963f6c91d938b08cf10542be422da42a4434903844f08963f04907810d27160e1432c87d10fb208b48a44091801e09bc27284ef09d60244914923d089e112c7ea8de505a310542c383bc8123003c13784ef09d60a24048922d223e113c2258fd9247204349c583850cb21f443ec9157045b28c46a84091801e090c13784e509de0a2427f84670ba216b48888e712446017c2f584511f9200e49c589ab0fa21f5c16982d10f0a1f7404883ff12ba0c5c11645ad889e112c7e891190072017c2f589ab059a0b3c6f0915288cf003c13784e509de0a242c3841509fe0ef42338e512221119e2278f870dc60e141668de11f190ef632c810d2716509c251400f84de139427784eb05120a34835800f08ce0ef486590e921c63df483c90e721aa112c86e84150b0e043432c8d472812128a1ded06b051a09bc27584ef09ca003c2338289077a439486990c921c23dec83b84ff0896199486d8415021a351c41f883b0f5e20dc34384c2877b41ac146826f09d6139400783bd218e431486086c50cca112c86186592ba254b44cd43bda0d60a3413784eb09de13940078467077a3ddc86790df0896435c20a8587021a19642518b7913350ef6146826f09d6003c1de90d1089631bc86c43bd8cca41ac146826f09d613bc272800f08ce0a2436284ff077a16b422589772ba241fc46495a110d6559a2d6c66520de3dccae888c911a223343ee886b0f5a22ecabc8589898616244cd446788a2113c86a90d1219a433c86990c10d8a0ef627f84150b0e199446595d0801f09bc27284ef09d60a24146906b001e11441de90cb21d2438c23390e6877b11441ea83bd21b6439486490e120ee117c20a8665048a017c2f586130b9a0fea1dec451077a431c86190c50d8a196430985cd0e221994ae8952d0c4d0ef622883bd21ae437c32c845f082a1b1462d860918b90ef61de8e8520e90ef633285450d8a13fc25f886b11925742007c26f09ca0a24146906b077a003c7bd8f691eee3a147b8400f84de0ef427284eb05120a3483585ad001e431c86286c50c261994ae8926b2a6d003e1ea800f20e6184c2e68711048a17ac47592b9116e198433387dd2116257409e8d62801f19943c690750c261734007478d8cca151404a84ff097e21bc42693d88b5b0f5487290c921c241dc27f8665048a17ac30985cd0f9e22ac2d68dcd0f4a496441b95790b12130a1dec4e509de13ac144828d20d6432c87490e31efa41e4873854509fe301c1de4467a1ba117c6ba43bd9efa02549ec88cf0f1909be144828d20d6119c24284510896) (q (ReplayFast.packedGroup 6 0x3df47b988c51ed5085e10b831903a60f5c3ec88d1293a421ca0a90d487af00dc98b87ad2cb10c66869922b245e45d417dc6c51a45085e01b8dcf042e09543ec87d70f5a202c2be8131230a460436282fb067d085e01b908f0b4223cc8744101863213a410b83d7006e1c1487190e1219e074c08043d78b5a3f547e9822d1eed085e18c84e9098616b41eb82170fa22324a4e96e31ef9085e2a281330fba21aca3395bf1b023e1c7e08f970cc225741af821687af0f5c7ed8f7b1f7e3e14332803d0bd61522261c133006e3394261457da62e5762261c0370afa434c86a81d3098515f601b813307ae02543e590e9219241dc33285cd0c26170a18cc14d09ea1a0c2be8597063118e698b81332bb10c6601e82550faa22ec3e887dd04861c142d68fd31f763e0c6878d1107aa53bc2e886130bd655e44ae870f0e1218ac3e7863906220c643364705807a09543ea88bb0fb21eb498b87d10fba59640e992272236484c09a95790ba2184c714457d8afa43847bb8dcf219d15f6099857d0b5a3de47bd8f710a8a13fc30984c1119e21bc3d9884d1ae2000c219457d8b4215f48648dcf218116868378dcf20ed15f601b875b0e1a1c142d0857c8eb7017c122803702660f5c330866b1ae21ecc3ee878312ba025418796db210d15f62be90d121ca214ca9b47058bd6091401b87050e1a184c868470d826635c427f95f70f651c1601b83d70f9e1ecc6b8457d806e1ef43d787db2cb209542be46639fb23f147eb822d1ef116b67e18f730b2f04cc2c4c5d1297d15f60e990e48987173494844bd8a7a12e422b446782e209ba1fdc2d313f226c44c5884529250ef61028a3285a7262c4fc852313610b460458e0c84df07f419885ef0c1502161478084845b1c444a241f3942a1d9c5df40bd817a07cc58840bdae3e122c59040b793c627a2042c0b7089e0a340078085045a112c2158db11bb602f484d8fa105a2072401e889b001a535205ecddb15d2298c8dc8563017908c6298851b0e7a1d143a687510cbe057a116c08b016e113c14682c72b422614024822d010e070a116c0b70896003c042844f051a0b1cad08543017a176c310898525c617243008e0c83e7123c58b40bda13646e47d0889b03a61c443ec88970add02de14680850512003c0a6906b017a02dc84c90a1213611447b68da7006e040604a861329b902de05b889b0faa22ec2ea86130c5e0fec38891b908a23e9a05bc89b0faa22ec3ec87ad262e1f443ee919f21e646c48d5957908a23e7c05b82eb133502f60428289001e41ac05e8101213246c444d87d51176393a080c101180a41a2080c45f048a17ac11687d1113642840f9851d020108b62f582450f0a571420a8c0503e7428484f88ad09ba427205ec2d3233d02161468289001e05342ed8049017a113c225822d09d2138c0f9826f062e0b1c1de84670b3a1b6434c86d11cbe249cb3a8e25010a24b4b2682310882187401583310746052c1b9830688cf182c63489270b9237dc3b8869e877b1a4c3058c691bb50c5e12795a10c424d54a3f847725c6540c305820d24f109be225844f085609bc7d0909b236a074c186c1332ae107ce22784e309d2112c144906b0c0617bc289830d2b420b1c6d88b13213e43dc897838503e50c3602484e30c0616fc2dd85db010e070c93b869e85a309bc7d0909b03a655c2116d0a32376471c7d4810d03a61744b6040bd801e41ac11682d109d2138c05e91a1213646ac8dc91b7236a00f42a284ff0266130443a87db04a902f622880bd233e4264879826f235e46b47cf803d00be17ac0e984ff026617449c589ab2d821f44175886b1aa216ac26140bd829a02f484b90a11b4e3db484f909d0a8a00dc04a84ff119e2cba05ec03d017a3e947ce8fa31f4e174427f8545077a096205ec095007a090c2e8861327161f443ec88350f5a4f6405e81d3234e43e48df805f0bd612f2168d0a3237646cc8e3803d08a23ea404a938b03a65352116d06b045a46cc8cf90f3236213a427191af1cb246b2116c00f20d60b4c22f82d1045a13a426e90a3238219642e88e80845b117c080822d09c64712168c2d121410b4e84b82d1807a196470d422d88be04048de95ab0cb220d484f85d1116e4ad2080c4850459003e835828d051e0a24007810108ce0c5c168830d2036408c81284e905a50c3627584ef09ca47148d491c12366072c8e342d188ce0c5c227830d09d613bc8e291a921463ea416891c6861b3fdc80c8fe31eaa40949c584e909c61f44810830d203d119e228844b08ce406c7f18a391ea9119e27584ef09ca47148d490a31f5247048d991c709fe4e2c2a283bd919e1f4218bd01d09de46ea080c00f05120a3c146906b00e6040418b83bd08ce407487a91a109ca09142f591b9115a46d2233c45108ce41a484b8fe3214209142f584e5115a4272233c46707f63d52233c4e504860fec7bf8f9d1f4631cc7d343fb8c2600e49c58d510fa21f643ea87dd0f5a22ec09a88eb05d6469cabc90f8877b09bc8d5919f213243cc80d84510baa017c2f584eb09ca3e7c8d791ad00724e2c27f866513561f443ec87d510d61eb445d8588862f113c2258fa1203a43d48d0909b00724e2c27584e500be17ac2ea89ab0fa24d9c8da82cf10d613fc332912d097e150cad0426fa372112c8d84101801e0a24147828d20d6) (ReplayFast.packedGroup 6 0x44a23adc183031e08721e3c3c5078e0814a01470f80b604449f3470d9f5604340838f1e8e1355e4a8387e4890f54bc2438a228e0b083410281f08d4f0284353940c801f003c358c28928551a9e0508c4903ce01ac5de466d845e21c231cc3b505ae17cc31c46638606172231ed1d31e3e104c8e546398c1617b635889be8b87142c25384048b7f12545dc45ada87a0dca2d0c197030e08722cbce49043915f609e802a8a931d9429286a71211130e0309692897b4ce4a8441cba042407c81190190396406a1fdd59f060e05d413743818bb604063b780bd93721c7a042c08b001d006637b8c00801f23fc00c86090202021419a8289001e0124abe853f017a3bd41c08a33040a0304171965a8703115c05680a705ba596a05ec53f2afa0cd40a680bd2d1a596a05ec8ff0632037a00cc101010a0a2400c80bd01162f2c2ed8451078623fc3008dfa8633269495640bd80322f2c007814d051202140808019011623fc3008653066a176c02480bd076a4b3c32292791cfe0834102821300c202945f38a3309ba14f40a583190702170418182b6870317249aa861f1a3a115a18cc4dd09d2147447f87450cf24d5c2ad85c90556372456f8aef15d2298c48b891b1c7e2b7205ec0190632196c32e844b05120214080808b11fe180419a85db0092021c05e83b326be55ec33e87450b92188c10b93190561085e17e82af005502f600c83190962112c242800f05120214080808b20d60a3403983e1017a085c1c08b0916022c34114876527e90e06173838115ad0f0e56d93a315bd085e28e8b1326f21b3c27184cd0612085a18cc289010a040400c808b11fe18042ed8dfb06320e26060865e863336c43ac8457085602f418c8ad705ce2c3218cc31907030cdc1738ac686332c245808b03159614940a1c63d10b502f64ef89dd066e27b205bc0bd016d006600c81430bb6182c2df85bb2b1204041468085066a0a2483580490116021c18c844b097212f4a4b96a904764da470c8a330e761d0c70f431988ae596c73f82df267a391cad040198286176c30585bf0b7256240808085066a0a24007814d0116021c135804924ea575cb06822f151e392400c8e7f03e213741af82fa828717a404583af0bb6182c18c8c9707864f4c04283350b7e16ec2dc958902020a24007814d00920e041c4930505be018c6638173030e050a1c0c085066a0ebc2ed860b0632325c1e193d30bde16fc2dc800f20d60124043838107f650dc2df85bb029a050e34f814287f712f40c380a7015608721c0ca3309ba12f4224836b8386156a18cc73b063d0b46a1b8b1284d70b7cb2d41bf8196115c05682c68203022c47f8101037e12146d880850512176c72f8601179637ec118ce01138a1254a298a19066e2882116c6f70aad06fe24282d082030a3404283350512003c83585db00920404228844f0196037406a81bf04d608b4271823106320afc1b5803d21b641c4854908903aa0c4453a436b86d635c43d987b910d61f5ca4e90db211256fc866436ba466435c90e8e5b23b50c6618c949d0fa21f643ee86392412444cb6a914c8633436c86190cd21ae41fc86c90890a8a57d493094e28463114422780dd0092176c19a80cb01aa09ac11688ff0cea08c415f895711ea0c1ca3b83870d3e18244fd423188a2113c06e80490bb60cd406580d504d608b4162867509c61a0c06a88ff029a176c03983e1060e0c248f883b1053a0a941b581410b92325c30087590db2268c1fd422d829a13d411692372442445c90690db24760f542f5803d0ba21b14a5f85491a4604b4330830922f908b611682bf03ee08c2135c8ff135a0cc423382558e7a1d3432f4231a24608c483890c321ba41f484485eb07a617343888de2846300f412a911922a645fc1678131062209aa116c727046242a48eb822d23c108c60ea8717151106fe080844f08a20214144800f20d613a426e8231057e06fc393835327520c6454d90db219a435c2a28be2863300f42e882590fae1f54463881911760c64a2f92331816477a18cd1e124760ee40ea8380846308c401e85d104b21f443ee82552232483cb6a915284ab00f42e882590faa22ec12a91511b3a452a12ac5d12a9e1c449108a4d222d08c686d90cd21ae41fc86e85451ba506fe00780850202114427480d5066a0a242ed8049057e06fc1da82310e7e1d1c322853f02bd08c639388ff05c639fc102812d078a07cc2c48a9a837f0a24080844f019613740df800f029a13a40428335057e114406a88ff01ba41ac2ed804900e60f8415c96170b72170430f823104aa0c2c18381750662119c39e939084ab23fc12a82fb82da052a118c727066a0804105820f038e0f141188631028a51143058ccd1082477c8f0871103e506fe2ac8557041a1d1c37d82e30571040604283350512003c0a685db00920b1c16589850202112cad08ceb015a38ac18c82fb09d21374a3f9503037e39fc3a38681166506fe0df8b8f25c6084c686431986be511a17dc2c7020256844c28289001e05342ed804905f6138c18b947f0bda540c1718e7f04262e3a17dc101058e568402480ad130a003c0a684f509a20956043802a82030b2c16380850512003c835810109c613746b38217842e198c12a8fdb1ef60bec7ca4255863200f412a87d9262e57640988f971b3a3e4218ccf691ee2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19f41b74b7b96f6461a075c0eb18a5411e5b08308a08b031462d504389ce504c996504189de1162808c5f10905267e127899ea01b081499b500b8b9237344624d6b8be228c2172c2ad05c919463ab8c970ca118ee31d8d6aa0031834a9944db8b8210f426d4fffa7fe17227fec44119d509fe3ab827f0d813fee01a803f1d811a3e30d861f183d1a2634785a30d113fa62b28a509fc312d45034fdf883e10447854fdd8e223c527eccb6106153e8e43b847a98a73e8c60b837d18a53dcea3f8f729f8752ac5e64fbf83a60f5a7ddd0df0cd642327d4ca8317ba2ee48fd8be89f4703ac54e4f9f8dee156a7cec1e903ca08727cac74d16213e462d7937e9f0b0c2cb668cc296c305045b04f8397ba2fa45418ba9035a4d2c9a24f7f979a2e9c0bc8a7a9d330e4c0fa4df19d320b1a1b4d69f06160da41644145ae2219d40a281411be20c1a7b9d63d073d3dc615d83c69ed70b1c165838f2a053da692883872a05231630c88c486af11f41ab847a9ec738ac1854edd80823b727a9c76f0e453ca6102848294330ecc50c4f03a3be3f3c0e8905a9deb3f5c0e890628c834e5c320938294371c5c0eb8a1a992700ec6494edd807200f47ac4ea3ab42116274bc74d0e8e1a0443b4e8f8896155a26dc4db09e13a2643b84809d0b2ccc1714c01919624c255ac7f924be538a2c2c585156916ee1448c0089ab16ec26a46a7a9e21a9a10bc24f042d3a0620c92ca8aa3158c2a843cf840a0f3a134c54704d139fe2e8954e9cfb529473f4d8d8b62363227bc5c109ed23d673d88f486430af41904d6b844a4b5237dc6fb1ad5256e248939c8a9705bc2a5417782ee256a257c4af11fd39eeb3288fe8bef09942fb4e77806a58fa4d4c74d135128960198a248dcb1b9489547e98b9e1fa246ec49311b926be1d589ae9ceb028415f950b00560dc60de837096f7449c30a8b7a9ce31a04675c4b511fe33aa64cc0a5015232626eccdd921b1397e5f48bb906fe2a0a72cc65b0cba25ca3ffd5230ffe20f2728c2c71c560ae2725d503058938ae163835f05950cae195833104a2232a498c9311c5539261c792b709e5391e20c91949c7f466c8d384131e2938a6901921b08263d423f5ce030fd644ba33bc6770a2d304e1c782b898230a9c16343718a8e0dc41b94b61828a087257ec01115fa025a1a6c135278a4ad20e6cc11069a29bc1be875f044a2d840e68c1292772ee45ce80b312762a0a664c2cf0fd52f561828bd5060d2bf620f8cc88cc7585c00d8afc896b022c25a4371854a198c1b843db87b62e92489c7551225387e2e0861f1b9a1d5a706c9a10a2d33ae4f98cea8da702cc3b2852503b629ea257c6d3095d12d625a8e0c9c3729ec5d8837f179938664d0850700e138364c384af896a12ba05fd35b017d12be257808b2e1a4dec07680ef184205a2700d6a10be22e442024ddba36e46948cc909f0d77103c9c244b78d761d5a257cbcb06a208dc19a828f068a12bc25b80b315d22b8456f822b15b6376cb5d4ddd95de377456f44b7818212da6fbd3c325b52cf659e8304988331045744df59bea17226f2c8410e260efa6eec37f14c52de63a28b789b4b36946f28421082e47526d2cf1f23ba10648e94c4195be2bbc9708a62987325c4b4f935e85a31474168490392060e8a616c41721652dee2e78b7b0c552ffe1b1885e8bef30642fb4bc38b7217043608bc2955309fc518458d8b1a3694554856318d526b610580af13590d366168c3917fe31041a68b6e992700fc7a946b78d6e255a62ec17718b9244e489802b192637726f8c3b10439103603681730819316e62d89f4998300c46604de19bc2430c86c84191db9127e24f83e49bcb3c6c20a8f229bc72694015813903413786b9a8421082a3b6a159c61f05652cbe5978415083642ca6ecd6ad216d374e30f87569b9f14cca464dcd8bde1b026dac01b2685369e20e93e69b3b05a416e4d81847258926bac8cb27c9033e1d780cf197e13e2672c19319c9359e109828705c5358e2f785330d8134ee05496969a630a1c0d14d2382d20b8a600c239075e4b7498e8c009a3b1d949ae946e9a1f14cc360892d997e24b2686c77d04765c5a675c6230b9133960ca829098e730041484c6f951e4d3a62ec4cd0a29316e02581a2948b03440628a4498932d3c5cf8bd1024e2f6248dc5d90e36057a1bac3750df2246a605c5d9197e1a7a603c0ef1841300eb209323052130062f98cb895830b5c1484ab59582159c2b08ab497cf1d3439f86e697c712cc9df46fd8df21bf43c349bfac1626fa5c7c5f126e5255e1d887571786255a5bcc6231cc12c463a28b10965f42ec20790c6943b159c50e4b118c46232a0ccc199032a07ba56bc43b0fcd293615882b3002a16c49294a399bb24a32193c32706e928c667b840a94472cac0e34a1991961d5a4f1ccf7080d26c6283928a92af1be42e446bb99d21aec2e449338b820ada496c67709f1249e9d3873f2ce9246e37e85c8922f0ed413f92f680ff041c03f49098ede1bca479c4511329232e35e86b90b91231630e875691570fbc01547638ec61d94636485f8eae0dd433e86c08c7b18f442f8f1b081e3c6242fc417083a4722422cc4b0e4921067839187082646223dccead1f36104c7ce4797a31a3c1c20e91868f1b3c1c8c3841f231d1e0e103821902511d9e777912d083a) (ReplayFast.packedGroup 6 0x111c25a89c5090a129c68244478306196c25a88ff089a2e345bc851a86df01d46c080eb096a170c967836311ee1804302865b0cba23fca90931d06de111c2c1866f06eb2ffc1ba45838dda12d44e28edb0c02181432d865d11fe05cc33b85c124960dd41cf8c4b11ce1a8496486831a3a02ca223cedb0c02181432d865d096a23fc5d684470b5a35ec4228a76888f0b2432d865d096a23fc3298173088e19dc62388c50b050dbe1b78eda8ddb02cc5dc833717390dbe25a89c5151a073629280b281d701d42e192cf06c623dc6c0865301d60dbc28e84ed039a300c84641cd8c02181432d865d059221142d6844d090a194c6298b7b1082397c4b384a703990dbe2e188f700ea0dbc3cb87eb05910dbe98e952101d6170c1b188f700ea18043028d810cb6197425a88ff06de056c64583750cdf0e7c62587571b9a19bc964436f8c02181432d865d096a23fc5d685ad1c8e1974329884516f503ae2e1807511ee03ac601836f0a661faa1b7c1730c0a196c32e84b511fe1474a9086770c1a12d432986ed1f12041c1b746ed940e02cc2928a0e81d70d8c47b80750c02181416480eb0a661e5a075cd810cb6197425a88ff0ca6147498e8447175a2dec075878c8b8701d414888f7057a0d8c12f86010c0a056c82684a708b256849aa89252a05160e53b91d91e465bcc8e640eb81d6149472f45519e0e041c7cc4447a08618ca1b1c8f700ea0a4412f86050cb612d447f81690b060aec2e1836326be2e449218abf1622232c2a884f907ce0524223802a8aa30d8c0d18075250208ec25a88ff0c0a490c14888f70b060aec32d8b110856087c350935f05ea0ddc0b492790a3a36649a98d810cba12143418c0b09be0e3c93b80e30aa21bb456a848516d2310c60a92db102a2174a0784a718651bb668e86ed12b20b9c44e8b6314e62e1c444856327951bb654e8c45182e158c6fb93ca8aa3283c3868a2b13aa287c529876d0dda1542386c7652cd21c32071c0e3140d1c363b286c686c7160c03a8d810cba196c47b86050c020a441b1839f096a23fc62581a31b321d5c9648cbf1ac50d8e15d81a31b324d4c25a88ff06ea0d8c299885e8b8701d414888f70b060aec6cc9353034618146c0865b096a23fc2e192431c0211a458845c38c02181432d865d096a23fc386839f1896170c3ab470d896a23fc4ab83750e8a142c33c827e8b0701d46cc93530c02181447b865b0cba12d447f870d175a160c9af92b709f1160e03a865d0cb6366449680751b02197432d81a31b321c3425a88ff0c0a180431988f726a62eb45f78cd10b0605a493c88ff138a147424285332016120c682c0b310fa2a52623c8ff089a2de22c1c5831f86259c6f28bbe8b07456480a8841230e160c8c94bef80ea2e340d14bad97de418c6824b8d8a6616b247bc8f7260e0a42488c62d2552257247bc16924f2360425a95188e43343c462470f807e00d4761470d908a302a319c9b90e4116b6253849a80eb01d422d436fa0fa3c220edc70d021a04447574075a22203747ff8d810e1e444487982911db60af496784b5138a0b046f4865f2aca1df403a943b14ee23dc48890fb22c60b3c6ac40758efa1d640a682bd259e360425a89c5287a0b0405886530b5a0dbcac081a9175a2e3403a83b91cbe29e40ed8563143a311a03ac9111e3e472c8f091df0c2a01d43194b8d8222125472f89111dce3c9479382cf0e222e327ffcd810e1e444487982911db60af496784b5138a0b0447f865326a63ffc2d68de90cbe55943be88f7222e29de1dc83db87b629da88bc911205a472c30a803f2a8923de088849511ee2d3448882cf1dcd38e63b888448e1f0a4488882c1057a38e43b8877d1b021c3a888c6ab052144364d28070a20b232c92150f384aa490a878d2550c59291e72f8495148d3ffe06b80c7134a4d3a695c0a51a553b6e76d80b2828702cc5038bc1168a050c5e34edb97320cdc5d84d0597de3ffa616c62d258a341257fc01715fd103e2078c2d1db1103e207841d1db543be06c80c9134943a60c190e396565032867c13d1985433694e8fa48c671c4431950c5844e272a422c4b511fe211271cd2cf1c71297652e865ea183312c9644daf9b5e302a82fce471e26417c8cc45bf8b7e2812851c01d01fe2d82352c71b0d491fa6215872882f705ec3f4509d9e5a041c7da46338c66236a84cc2cf13e1417e20991a494bb49f4b1547e981f629723cbc65323320a4415e912f1c061fa43b3c44d235d1c3e25a865301ba1c3c3cb87671cbe18545238495232e417c7874a47948e2812387ce1b0e1d374e6928dd32c1942367c490991e1243c48469128a1334ca483e882d0c2a22ec898899b22653e267568f9b1f1200d483c47eb8ca63c4c7d28291020e0aec3f5508d820e332283ec03b2a8941e630a9544944328846135077a54a0fa24d6c213135937f61028dfd03dd1ade25a88ff2a061adc9aa4633a54a18ca839c5651939050e3b28142a0df466c9c290a0a0d31a5434e85c88cef2e3c2e48e610ced418e15285c88e1f46348778f070e1e461a82fc0352a893f7e8db81111b4d391e7ef8e471e1135ee6bd91cca0b3036c02b505182ba35fa827cf09020e3e6a826c6451cf939ae2e88e6b04b1329e653849a96f73f0c5bd4dab9b560962824d199270a427a629c4b511fe0ec44ab874519d6)) (q (ReplayFast.packedGroup 6 0x49c56245538156154c4284a238a7e14f42998335022608dc25a834b068a4b3409281212cbe121407680f1056a13e40fb890306da32a473b48f3934a30840d041138116288c11b811311e60d82511c2370226303c1b0c1a509d60672089c08b0226034c0898161157a044cb2f81988227044c0b1815b046e06441b081291a82151c12780ed01de15f44d3812501aa22321b0c1130322056c0b183610a8e114431a43618226058c272815b06c21144089819102b6058cb2f8635049e2614446c34b12050d860c88181046e0944a9e8361111a18d46a08a2315010d861d8825106c23504551488da5263a3a1ddcd931761044e1a5888d077614cc29f853d144e066c09281130a3a0cd406a8b0482270ddc11b819b025203cc09292eb0a3a0cd41f084b5068a0354246811315c122361a58a27077614cc29e853f09ba2bc406a8a27077614cc29e853f09ba12140cd851d066a0f8411b84b50242597c5a380e101e6112c2ac8a2d0e4e0d145388e5f1c362a544ac88a111b2312417480b3111a2cfa538c11316e62ec2516c53f0a7a14cc28e83e106ee0cd41a2811316e62fcc5498b07184d044e08996ab14de2dac11287692cc2228442180bf084630fc1f98c36822729c45458a2d04460ba40898b8a960f30ac61189af18492bc6242819b0a3a1144b2f844b0ab20d2c19a8af1160b1c9c6204af1846e048407980f1096a0ddc0708335068a2b845c496ab14de2c345828af1135e2c1a5c4ca8b21fe28b25b5cc3516d62fec0938c3c945b321c5c48c0d024e3252477c5cd11dd28a60e98570944f13a427783bb81164f1c045823707762e82089c9cb18125ac205fc1132d56164405f8bf6943b084c0a5858292af255c86749dd944e28a42b08a2c937b28744de49c193ba2702645c023099a3832569cad313d12ce6138942a93db2ce44f64b7b8182596c1da8756967350a459c49e596f6322a48bc91705c527764ee89e713d227944d789ec9cef2b7c58996ab15d10f461e883d323c937ee6fd80b298f715d42bc857b18f539d67a281071fa1387e01183710571314e6298bb89c333d340838fd69bf7283c2908a0a9a0b041c7af49419a0a25026fbcf25020e3eba64ccc99184137963d0800b00f92c3e3898b0e8e5b3984396440f881e5a6a6ecc0dd1d3136be73d8e8485cb03d41724d8d9cf6363216cc61b05b1155605585548afb09442be496391fe12d44b14d0f8e7a343a18bc5d9062d367e29194fa9b33093c73a43fb8cea0fea6c0c4af1bf52de60098e188c73093431c4b3b8e9a2de2597c61b1c3d246e38e891a819f1dfc0674b0f8b9a513a561cb2f1bb12aee0378290956f50acb2d49d593aa2aec5618561156d0f2e58783cb16750a6604994b926660a626bfcaef14c6159c57449d593aa159c2b18ca287b30f647814d59a4ae2baa68ed0152322074c7cc4d058222043475d426b818209aa654d6a515bd0b6616c96f098df0d149404c6584e22e42629c229140909ee13d8070988f0c241b883068b3711ec23e873f0b352e1e3f3847d0c96102a33fc67f0292282224ccb8709322f22523ca471c35122624492e52db128262c188770fcd12265048489142129ce5398037007a3dd2539cfed00723d7a1ecca7307b1311699a87e68abf4f5c1cf44038abe38dc2018ad698874cd42404a1f84e6287a619c2731afd305e6bf827c968b281c5e482eb168930568e7953b215d2ffe1c3837097df160c2404bad9f9e436cb049150970f2e1c508849517c92e1e24b8493141d2dee1d8830496c70a7c5154ad78056160c56b46678cce2d0a5a5c5f529c92d0ea5a8256967b160c1a3847c93c758644f14b11806601da56ac78d0bf92afe3549490939b15eca30494b939a252a3c6ca130f190a1614280f901fa101a54ec8f527ae28aa3c6c78d2d4216bcb5f4a7f82125b0a2cdc2050b3529de730943694e707540eb8f5e94b3443401542dbaa1a334416d8b3c94a73cc40838fb69457243416e4a1f85ae35fa4ead0731951259e139802a92833f3c0838f42924b3b340838f6491ef00d401f8ebe9197002473b45ed849e09d416b85ec90bf2ee41768be490bb059482840c7818e035c01547eb844a29e23cbc1071ef91e3650996a111ea367c16e418585be23d416e874d0e8e243409e81848edb243417046359a8218d238ac3af07620f6a337c4ff18c9170e5038bb105da2f221edc96707b513ce4c881f709e516b638a95b28b0703dc927450180ce120226dc0ed180d12665038499178d12de39e87450e9a12da223d24b061205b40cf4375a70a45b21b7c03b1ee90da65f48a8306fa2ea21b1cca5269d03ae83b862a80eb182403a816101d5050e08392f281d701d425a88ff18dd01d6075817100ea08ec280407580ea196c6c088f701d60ecc1b1935f027a197466184b511fe181492188cb054a1d14311844d05920e3c6d783770d720da4215829104be41345c8814d090a136c28e84e10eb651fc236814306de0dd456a9471113a0b9c0f9888914da4edc5a5437597722efc53c8bb312822d0a1b7c36f1456275452c8a530eda17121b7ca7f138628342e28a0e81d701d432d8ccd06c623dc03a86010c0a360432d865d096a23fc2e192cf01d60dbc2708447180614cc276845906ea0e7c625871e86eb12d447f83b1178651fc1ba84a71ccd111e28e86050592) (q (ReplayFast.packedGroup 6 0x261480980832bbd261694f8073029a068c9a981730c62087411c83c28e17104c20b916d08a245fa19fc2891e090bbe8b2804d21221744177916d08a20a248bf8f05230a19640198717258d0bbe2f982ef05123c14143804d21224e14209917300de17f494f840a85df013484880410ba245946f78deb059a0a1c144827304b2457c78287d70faa0ee433d8985101622ec177938522fe195c32a841322e60ce419f84f10d5256d48bb870b2c9d2616026941d2121251e0c7808321d1249e20b88f092171eb4960433b820e0134848803301734e2c3ec87a10f5a5302026c04d01720b0415d8f97224a0a34782802f020e54243d292690bce242a05cc04d017222d47cb40b9a4c645b4145803b051a177498382831e0a494c80990ed002a03040838c1d0f3a1ea405c9509012a44948bb86211a460ad2026c28b291601348b2828b22be0ee456f404da2ca0a2c8af833b1f2e013415e912507720a342ee828321da0b3ca458927230a1c9c38b8b6e926703544fd4927851606146ce433b86760a34782490f8326460a19dc33b12170a0c876433b805e4594083805b067602ec0eb91849207041c06940ab81561682392c1eb031a060487146f1974a4f2c5db412f8de204ba0b2c5470ede180c303863282bb0574628415982b259520aec5d90732151c0ae876f0c0626e4392415d8bb2240c305839901ba3ccc487894702ba059427782cb051a45c416480ad08b11a46348878692071dc41cc884487930a2c1e441b5841a06d48b848af8ba236aa453c50b15511bbe38f86f10dde1e1a446c4a52b41222e5af83ea8f0700e4a74825c8ec7229c73f4723a6c60b643ab4721a9724f14aa747158e861d2c39146f583ea048453146e583ee51fca2346d398424f1a367d42b267d1a9e304965a8d173f64185802300c119e641483ea8ca3222c9a2463d860a0c1c01189328c6b2314328462f9dba324a2fac5d51685044e08983a28abf175412b87d7118e1a2ca5b866522f10a8e1638de705460e7a280c0972a7633ca27bd1992a76427a278c5f119c1136e0f5804b01420afc04180de895b132488585990e8a5a0a1efc757064a33421e4c283051a01d21a1c2d50d4d0c9e0199486856f1c5c317423f856e0ad44868c8c846f17f4280827c80c3018407f41e1841a2872093d327047633dc093412988021cb2093c4ab0476523420341218242518c77a4121a0623eb40e991e281e708fc07984ad025104662fa89f682270afc2af40ef8a8a4bb2076c24d00de00aa069c02f00ed022e1328c1925024d4c65c4083811603b4069808281db020cb2f93aa8107022c04140c586864d7c921873d0cf230e41e44083810605c411b812107662cac25a8345257a4c7c61082772c8209ba041c08b0242035404140bf8b9a550a041c0830a8e048411b80c5208a03140418547024208dc05f899526f61e0c0cf8b2b180d034634c8726817f03149e480c517c602fc1a88121018a020c058811301a21d4404b801119e62c4c99684e70e4e1c5457e938481a302fc0c0814d06960d440908119090a0cd406280830a8e02c40898237096a2cac5408c21035212a40f086cf259a2e3c2e485d90e4e13c4b4e84bb188235fc06840bf86960d4409080c5010608dc6e794cb17c60cd41438b13017e3102062c0c5032a020c59384ed0a7e14f428e872707863102062c0c50d560482062c1210106151c5228113024214fc29e8533010608dc0c4834b15c20cd428e828709ee12d496680b12aae02fc97589a72bae278c9a08ca90c7902fe25a8a57090a046482380c5195202cc49d8bdb2d561fac05f40c5896a4b342a3890b1ba2366c39340838116048406a80ef018a048411b80ed075e049c041900d034a4c745de831f124e0f7c601873b064e0e82093c237024203bc0b180ed075e060c59584e10a7e14f428e80c522d2056c0a68377096a44ac1ef8c031a8230841d0937b04e651fc24284a9024e1d8a223c3bf0e2238fa076c237018a0484b869045018a03bc0ad81632e1a350411b8129074614fc242916926d20ddc07641bda7462e7a077c08b01dd048e299811782e60682077c0c5034614fc09084b522562912076c3c31ced03463698fa8818b048406a80c5041a03b407780d102c622bc610824f111903460628213046e048408b819f023203cc07880ed02260d2c10c820d07360e8c29f845324a2240c0fb947f09f21124b15871d0b721c82062c08b02420314068819506960e6c11b8123150207141a88be3029a0cd41bb84b502521214254876301662ba4571910715bd034611b8dcf06960e6c1d18121022608dc0de9327088e1bd412780d125ad06f61a5839b076208dc66281bd0252062409084b501a21b9401584a903c3126c14397028243022c090412387620e6a090c123046e0784090970d09b5048e045834b0246056c0b18985049618d24c2c12302b6058c4c2476394ce2c6c58b8b150ec617124c2d65f0c6a093c1288547058e240a27bce2d1881048e145823702462a7a223c19f02e213dc2234123846e048c5a381130312015c090965f130a0b1c31a80f310a2052c7158a23aa061162428c4d11d45048e1a581230a8e0944127965f1205154e0a385528247288c26f8123031214fc0898057046e0d14090965f0c6a03b4594814b060e51fc25a92ff08b1049e5718ae515b6) (ReplayFast.packedGroup 6 0x3fd410d903f05ee3b3c2ee82650e12092c05c8d530516104c82585f10a1a182c13786d505660aec14d86330e8e186c5be846f13622bec3408405053a2f52319c0b908663fd42ee860b0dc2092c319903505ee354c55686fd269e0f6a159c5f101822ab437e82b30f8e50ac9a1407988663fd410d903f05ee3b3c2ee805b0e12173c03c81071ece0af498a4709a01e1ea4801821b207e0bdc76780350b9e0b3c384904b0f1a1f4c7b380932c8e041c54c47d385ee3b3c10d903f017210cc7fa85dd0b9e400c384904b0be2182c98a80b905820a6c499470988261c223d4c43305063fd2219ca71043710cc7fa82f71d9e086c2288f67005e112c82a828320061c0e02d87028867086c225905520ce11441778f668437417417b8ecf0172086c2198ff50f520a1c801811117f11ea605c82f720ba086c0b480830bb614f429f95fd295110ce04185db0a7a14fca5495fd051605a210dc2f70346086c1458ff4843702e42ed82f703460a1c8018ecf20ba419421093c70106086c3cd87d327163d9c2279389295234a41b940b9817240fca9d8aa881730bdc76789e71ece041c017843301723fd2251c05d083223c2219d0670866417425182f71d9e279c7b381070ca6286c22b90350f524c2480782bb24a20a0c36747a985ee3b3c25189e71ece041c3298a1b206a10cca1e92c908ae417425a87a70fe60bcc1db87a910ca161c83284dd1ee62832432c4a3086641744f382f71d9e3d9c08386530f4e218c3cd802f09421174ae347a98ca61ebc460862d0f4e218c17b8ecf13ce3d9c08385430ac2128422e96a12b42400c664900e8867128c17b8ecf13ce3d9c083802f096a194c22584a70962419c82a96a1267e286c04a8613026a400c81a87a50f4e1ebc66488350fe62304807843305e618b415d856115a5128e17b8ecf13ce3d9c083802f2096128c20b841920ba419422584dd20aa419c830813525e615143d283f3119d128e17b8ecf209601744f38f67020e00bc251905d0896415403d879dab1e04d2251c2f71d9e412c02e89e71ece041c017865320ce01ec3ce88650f5222ec251956d0ace18b24f3c2f71d9e2ae4228905d022212d483389e709ba4194686842118c1279e55c8451287a4b2483382f71d9e41740888aa320aa2a7c7fa84b520c2155c2a28a5513ce1c5c160903495732a7c554c3c91fe92a8e54f8ff5089e0f2254fc2f71d9e174401982590faa22ec3298a9f256a415254fca9f089e40fa54fc2f71d9e174401982590faa22ec329867b256a417422690549527173c545803501d6185480782bd0cf63fd2545c41d15030bdc7674a6ba28a22da17bca6b05ee29c6a9d903e85ef29c482e8085051a0a241478ff52856400c81285d104ae1f5445d87d102563fd42e88659070a4ad4315900f20aa16ac306843b24a2540c2278e5106a60bdc0104a7194e240fc228808508963d9c22e828d20aa10c47fa849d893a214a538c28d2a763fd2535c28d1fe9299e2538084931f263c2458495179d2996106820503dd00666da8018948b161455c49f7a72a180413e4967a28e3bdc209913e8df3159c7f445e39d2e120a1b9c9212022182a1b6d307058217a41b6412f8c9204ba1b6c0cb06da27ec15e88ff0096178c1b9820d0276259c16e45e386da27ec15e820505060b721b9c36d13f6012c47f89a513c608740ad890c86db0db415e85dd07921804227845109de0954a1e89f686db0a2c1468373027a0af416088ff263a0a0c03a85e306da18042288d8106090dce0c984eb050601d21b6c37306da1be49254a359f2a4f92516c44d0c45289e041897b13f214844c549e393c60ed41d78a1d810627ea4fbc4e51ce1278e3aa874313c61d543a180b10cbe114428049e38cbe11441e449ad94d6464c3889190934f2f9425a8a0e86db0db49d682ff0b9209e613c9104858700ec161499595c22b8c4ed8adb15d6347c5724723814a1c8a493c08311fe29944fa490f9322365a16cc47b05b211f23c1cfa1231a46ec80e8bfd2369144e9b48b12846f2f4ca2b8236896f12dc28946bb840a084c0d0441b82c22a3ca0c433f959a580429296e8867726b47ca833082531764a8f40e78baa013601982588043020c01090ed067e3c1402d804d21220cec8bf80e7025213ac8c1833b22fe46142c3833f1e0a10846d8811114690cfe094833b22fe0084876804d212237b404188ff067e45b42ed84eb010a26a41c2912506ae019464c435791fe310a19fc129009a42449c2833b22fe106c48740e7a2da10742eb80e682530134848833f06ae0cec8bf85db0d76020c042963511fe0a3c091812914d2081421c961d09311aee01090ed1e0a0cec8bf8111009a2fe48484357809a42442e8804d21220cec8bf9173004243b435d916d00be17ac809803d04b226ac3ec82cd0e923c140418085051e1e0c986835713f51e0e2278f971f7e46123a4c111124d1c2e20f8d7c86eb17443a4954c86770134848833b067f54ec8b6433b809a4244228844b1f2e45dc8c282efa716174430980950f061f449d9883528b100860108f9705120cec7824021867e1c2c010917300ba013484885d111e204448bf845106e9008603782ef0be637b4b50840b050e00824c2c2bf05c11c2e143870b22e601bc2f9840b2d420bbc6f68021a2be4a7c2fe8ad501fa193c01080a1057e)))) (q (q (ReplayFast.packedGroup 6 0x57e008815e962b00445954acb802232fa438c01110e119f6008867c80c7004403148e78022239a36bc0110dad2b260088c1e936f00444db4139802204e23abc0110ead0876008821c9553512c2648b749443004425a88ff2592239c83444879552121c5104aa994421254a974a9d80220b5c66f4a998ace08949fb92f107492a360088f850046428a545c0111a560ae24f1c21727fd276621b8728934f2a344d34015802a008c3a747c7802a1f1a4dcc6071c4923560088d2b1bc5165e008822f0b2d1f1e0118b628f5300440d180891bc51d5611d87a88e9f30cc73e46338ace1d3a16cc2d909d231a427186091626095473742d98022095425a88ff0c0218242ed8a9905b213a4a1e84ef0cea1a5437a86332c950b6612a84e909c612d447f845705b251fc99e42d987de115c05695a124a2383414282d88b7b004430084b511fe16f433a89b90ee227cc3e383de8ea3004464b4743889a33aa134c22f04d102fe38980be8e2b35ec353c6a70832104478c46a7a392107c78d42d9a8ae494416c45418d4e409c2a08451205a1c547f2844f180a40aa2a0c7151fca1a9c8138f570e863b0c042845d05960a24007938b1ff21f4493488350bce10c42a047438e2a3f949c587d90f5a1d0c81687151fca4b04004803902121e8403b4743a0661a9c81387151fca0bbc225902a8e2b1a9c813828d1d861c5481681110cb20a2c80a808320661d0c3a5c4e903451d0e03c87270e22297c3048cad04aa0a0c92189c48e2b1a9c813828d1d8611447ab844b2066041c017902b0c262aa409a80790f4a138c41a9537205d1c2627180788d4f1a9ca9d8fe48d4f1a9c1468ec28d4f0f84039953b1fca1a9c209841f205240c42f8828b0bba0a0c03a853f0c151a9e2e788d510661e8c01a953b1fca0a0c6be8ff88b331c44aa7454f88265a2a2a0d00724a240aa1fec00507f91406043819c876b0a7454e43b38c86219498643af8aca1ba40d6822310461f0c42381dd03be4ed42a7813316450d86027844f01da11f210cc2731455085606a9406841f17545454207810a06662258482812f12040424011812e020c1da83af002213a4a7a853d13f6086404b83610e961d543a1820f0ea20ebc32f92c908a206646db871505963722008c21906a2025c1478361042a1d2c3aa8743040e1d441d78011120a067c4f184e509de145c2cc8db705962c4a10cc361012e08543a182070ea2533c10c4361812e0854103828b051a0d8210cc0970bb63064132875504321d0c14880850e12197cafe40978766150404b43b1810612e204bc09713c60b2c04183b5075e140204bc3b11b86020c1da83af012e2c9c4ec8d5d2a9a1f5445d862d0e2e37521d8c3b5183209941d7809707621d543a195031a4a020c593965b13b21a9c32f84b1067e0044672862f1685150614983b313c60b242a083b30526278c164809718320ec41da82cf15922b2caa58cff06aa33f2565c3b1076a30641678ac9075e2b2c2e7803b162a2d7c6b4837b0e412d7e60c83b1076a0ebc16785e715962b2493483790fa255346b4454181062c9a1d9c3b30a820a2c10a820719a915062a0955701620ec41da8b4794460b1a5a1d53b1d252cf60438089005515061d783b10a820e6a593c3b5075e0f24b2d4b158bae00ec12c87d511761f449348b152d850ece04183b5075e0ecc280c3c913f50ecea9e80970a0200ec4f18c192a7635841d9819500220a3c65d841f29050ece60c8d650622359404b83b107660ed41d78083127e194c30483c3058e55fca818d769633179c3f7d4df0fdd2c5e04189c48e2b0ec41d7871507b6384a58ad2b3161b0bacb234b0781ba116a1fed4f907f92c16a9d902680ff01fcac78d8495fb39847064afb81060db2578c0d506d92b5632e865b181522c61d586a911612b4e02e85eb2b0d2b3627e8d38958b184c04a9265278a36ea55ec1111ce92ae62c3857087af0f5c45f4aaf8962116a556c7130b9a510205fcaad0b5602fa556c5cd0d1a4ddc9944aa98c2604d43d788c111d640ca551c485010602cc2ce8498953f19d412885d90dba2a6666c869e869b17341a644d98e8e1364b154a93800a0962545c03d113652fc6f287d8803f006c00f472384321c8a4a3c9e3128d1c964f187248e1700d438540c584720312540c01719151dce4f18aae8de71dcc379415982da0562256c52f095918be1f0862e8cc70b5c331400f8106003a1e8c3d507a10b9632482e48fd7012c06f81e713c634ba115c22b0fd529c629f8d0e93cf4f047c149b19b32575a1fdc5d907f508c604182309267010c59e45ed876a17b2075c5cf01d5007e00f8b788ccf175433342dbaa1e0b6a33fc2510cfd244e4f190e290cb17c465348459eda4e147cd47f38d3244d23e9ce012871038e04180e28f8f0e3c42247a98a7a28ca247cbc7178212342478fe08e13176c533808508960dca325cf7f178d18ce3bf83888bf3018448944338a2e14542fc840885ef08bc92d402d805a037c92242b3aa76405a10dc2cb18260b1a05cc64b277501e603c80b9043640fc2e783e910661e8c17b8ecf08663fd403c80b905060aca03cc07920ca086c81f841f15010ace6be90028173086c81f8035150101e603c905d0cb2086c81f8a8b01720bdc7678b1902222a4c0928a3680f310cc7fa80790506400a03cc0790866) (q (ReplayFast.packedGroup 6 0x16de29a852b015616dc5b6cd031c76209c5a4c44d1c4516de5c980830a6a16dc5b68d4f06da363c0208b4896db14d401f8b498c6a2db22dbc0ab0b6e00fc44545b781062e4c2db8bd516920db45fec28d196d2f560558041111516de05585d30a6a16dc445888f112a010441a882f27c20f8c2088bd5196e0db465e4bd5851a35e468c8d72972702ac29a852b1a2e32cc2db898d111e01043c2883519ea4f84685828119f6271c68c8d0696db1134736488b8ba6222a590c41318164afc69a44078156174c1f5882f112a14d431a85b71d2239b472b84071d35263605585d30a56345c445c88b0b6d224601a803f196d220e2bd85790aea1044294887f110a1e144178bd48fe315e42ba8b93083e564a31ad5b127c114d6055852b126e24f429a894d0b6e2254417955d252a24e457d80688a6b14ac49b893d0156113c413892e8a5714ac0558535125624f43888b21129a18d427280688c6b1c442ba8a29112a22f444b88d1131a23b229ace8d127914ae05585cd0a5600ec44183eb105e22542db8e910a5602ac01d85cd07d620bc44a85b7110a20cc3ed88290f0a18d4736938b0af215d46c785351d360a2c1468dff19ce1b1420f85268a6b101c72b8d8f1816271c67382811b7114ae05585790aea1fc45b68bfd089639b42db88911102301c0a6853509ba39a429586c5051637e2603c7f116da112c5fe84e51a7914d66bc8e6d1a7a16dc29a889a97fb1fc40558bfd1cc6355443788930b6e39b25fec44b16db02ac5b687f11c4602c4055857b0af238ec38885b7112a22f4a9c8dc717fa22343798437099231fa5fecbfd086e30162648c7a97fb02b431085770af215d49c68c8f193e4d5ca0f4b6d9c623a3471d4b5fa71635b23f8c0ab0af610c442788950b6e38ec2bd8431109e22542db88371aaa17347488b5f1b1e13946a78037158a3854931857b086220d445b88530fe2184c15d92f30c56375c17587f896bf15ec21888530fb6226c2728d4e938f15ec2bc89c68aa702542bd857728162db2283c4c918ad101e2838469080e31ec2a9859316bd2f56af283f896db15dc2ba9442964315dc2ba8b6d12a5247604a9449250a361231acc05289114d63ed889884df14d43bc930e815702ac6ca8c09123a301c31a8e73089639041378b211a36041cb598c0c964318d45fe8e728c6b02ac6ca891d0c6a39042288d1b27c2025442987af1b0a302231ac26f015636549f0883510525044604426f8156365448e857b051a33b41378e4108a2112c68d8e73005e050a137cc07015636541468ced0bba092c48e857b07c2173c01a841f1d420a2c141807504de39cc30993e1106a22dc0a18d1b1d4a0adc45a8e1684df17c430586d50dc21434137857b0aea11a427888c5080a006400985c90a0e14d431a868116420ed45ea4c0fa7c249741964c079cba301c0558d95123a303c68d84511c82104c6044c0f9cba301c48e85770af215d46078ced082610647208ea1089613ac26e8ea51ce601e474a81d3119e223c2b54c0f81565142603c0ab1b2a301c604c28d19d90f9601d83e4980f15ec2bc805d07f21e1441494111812346c603891c981315ec2bc805d07f21e144148839109a247401784311ce60f946044c0d9a9236fa24ec49d0861302e2bd857900ba104c1fc4c0988963902602c83510525942055c0ab2a763902055cc051a3624742258e7305de3a92053c0a70155301648e8c05180f11447204c05923a10b42268e72885b15ec2bb8613085a3cd4429484990924f825fec44d12392fee02e8748894741244228bf9020e128c84a966d212d128e9c291950ba2128a5fccf09270a3b525b0d3c709012a2e54582c6921b020c47f890d053e2d825f1c08311fe0224043859696c3269410e46f59bd2197a2dec3351c4112be0328bee875b2d84015438987120a2c2de828f09de176c36f828726d21bd422b871b12361c7432d8751095e138c565906919d618345f184b50ca6491438083ad17964f1c93c833e97c70d7c1ef4389851616f427786df0bb64da422586f512361c741c446f5a82638e437a860b0be20b422decbf9095e1dc4329828f09de49142ed86df050e1c0493f82c705961c6c27187510b7a1a545109069062e18341a28dcd09fa18b445788b7117e21ac98b8be329862fec8434be39fde3ddc8458be32bd12fee43594c3119e151484743ad8c5a22bc45b8ff121a23eec87283ad21bd2fe636f891b05952fde2e893af04b12fce06082e12cb52f8e87081d31fdd277e53182230442277a5decbb317622eec5cb8d1f17692e8647f8aff15b2114456b8408972b2e543164b8f8c8610dc253941a95ab02e4a72930c8023004456a4a9f80222a7a493c011124d2e2e0088e08815700440554b89802234aa453c011114d12de00884b68d1700443454635802218d2093c011024d0f7e00883de937f00444df4b7d802231ca4abc01112ad2de60088c9896eb00448674677802219da352c0110d4909fe008827e96e700446b5499f8022267a347c0110d1d2d860088b6096df00447ce48c580222312597c011165d2dae0088de29237004448d4a31802228c2496c011125929c60088a708eb700443ad45a180221682336c0110cd92d8e0088d568f9b00443e64b5f802233da5a1c01119b12cae0088cc68c6300443184b27802233a2591c0111985) (ReplayFast.packedGroup 6 0x13bc5a4894c83a301ec0dccd3308a201a2002c57b0aee15e40e8841103f6130425f8005037107ee2bd857910da20dc3c4882f07ee0fe42cf95e483a307ec414878510d6302c4e3943503a107ee2bb857903f6130425f80050b460faa0fdc86d0f12302c4e38ccb03a306ec4e381d10512064c69341d1981632dc27680aa8377338c1448db28373002c2d193f907f101ee0dc807b037612740dc830d096212cc252807b0f0215ec2bc852683770c340dc84b10966129403d87810af615dc6188c8305da28fa03dc40700f615dc2ba81fb03a2098c0e9856b112a06ea131c1b9061a099c2558d3708d214bc24d41d1880e01ec2558263265207444144263880e01ec01d857b0aee15e42ba81d30ad6223c44c88950f0a1ef441796510b3e57ac1ff41fb8956353c03d84070156137c1318e9083a31e1460589c7196e0a2469341b98aee15d40fd8c6703722acc2bd8c8109560c3403d84072a760744234835d03a6348469b841317f907460e8829886bb0c342bb85750af607ec640846900f615dc2ba8579191e395c20885331d3507462bb8575037207ec559840703a215dc2ba81fb0af63204186840700f600ec25484a714a2326c1758b312a7618d45c28d791c160aec50942998956101c03d803b0c6a34f20fdc1fb0ca606e4255830d00f6101c2bd85770af215d42538aab05324ca483e88290b5621ac25f8d4503a63a4214cc1fb061a129c60241fb81060c341338437097106e61868535095223fc255807b07c202acb16845908d2142c21c81b9095a14620dcc577061a14d42548575086e29442538c9b0a1611b425581f506ee0724203807b007602ac34187370e6a07ec398851d0cda06e460d8531193a1b1c46b880f06ba0bac30a82988a6b15dc2ba857b190212ac933426784ce01ea255c4ab208202aa256c5d91cc112ae18680ab09ce13b42558535095a11a498144ad861a02ac27384ed095614d41d889b52d511276256873d093914d62858781061a15ec2bc84a50966149e63e8a3d05da30ba285c5770af215d463d8437191d12ae186850b0956149c21b8c7a8a4f12c4186450b861a12c425a88ff015613b4273830d0af615dc2ba84a719021bec2ec8e790be212da255c57b0aee15e42ba8c8f095631e2218c0ab2b7a26442bd85770af215d427384ed28fe4a3464784a518f10c3603d83e108b5098ea1a8837037720bc994407b815601ec0dd84ef080e112c034893d03a619e20ddc07b080e06ec05584ef1a7a39b40e985770aea098c66b81070176545c3d54263815613bc69e8e6d03a6138c1468e63061a35e20ddc0ab09de098c48e8cb7051a06ea131c0ab0af6138c2a98e91286a21bc4268430837706ec69085531b1d01ee03d84070d9211646d18569112a20dc71d894d0af615d42b68e050a6a333c08385271ada098c25a84a709622902131c0ab129a098c2858e1c84c7092c2ec84f10be211a420280130c161acc13186d9057623143c689b68a4f4e2c3e887d90f0a1e842934535929a346470e89c7107e1f6c29a46c9880e01ec2b4883708b225346a48e1d0512333c285c4190a1638d22b4c79f0fae20ec42794491c46149c9c582831ad9149e4a68da3138e38742788d1900b2240c667450b815613b426f8d33286a38c224ec73b1551110e08380768803142c3ab4235851a35b20ddc57b0939033663184a518a901ee03d80cd1a66101c0dd898d1c7506ee433807b0af615dc200823503de06ec293440180f615dc2ba926718cd0336433807b015615ec2bb85790aea177c066844b0ad2319c62c8c63132e59c40dd844310ee07bc2008f288ad3033411a81ef037615ec2bb8527894a315a066c407089602ac2ef85770af215d40668d4f1a7a13a427194491a9635144278837110a225425f85270ad21984af640cd889602ac27180cd03a63a4473686c92869219e03d8867129926360e980cd8af615dc2ba8aa1154e0334552486790ce245449bc4e90155219e03480ab10ce222a33cc937111e19e249bc0ab10d650d4445c4e3125501ee055807b09de253203dc407015601ec27784070af615d422c846918b212cc51781071a32333a03dc0ab00f613bc70e46798aee15d42b5456d8aee15d40eb87170ad901ee2638679107e1f6c03d4679938e19e46d188278512333a03dc4c700f6333c29ac28d16bd01ee017805d0cf220fc3d1810700f5131e27780aa880f02ac29a8cf1080e13bc6814407904e15ec2bc8575080e341c20888830a52167c4d9887e880f209c2bc8575098e14a444388850f4620bcae98cf5104e101c1418cb30e1633ea263c827083e32cc203c407051a010467a41378cd604dc26348279a2a02ac29a84ed19e114d629a8d03007e02ac2bc857511b620a4417886b110a50d468884df1a2a14a429a8d03007e107c2088cb3080e341a29ac0ab09c63444a1a886f109a14d49f08d0a8a6b112c49b452b8aee15d401f85cf16e1101e49b8d190c6a342a055c52b1116345c295888b080e14d405588270896342a445c40708a214d23f8c5790aea106468986798af615e4a1645b7a7c2388a203cb6d0b6e00d44c68083080e0db444580ab0ba60fac41987db01cd101e5b685b7006a02ac5c986790fe22c844358d55080d19e65b685b7006a02ac2e98678911702ac4458d8e972702ac4458d4e96db14d42958b6d0155))) (q (ReplayFast.packedGroup 6 0x9aa14cc71d0e3609442fb8329118a41a213fd369097105d64bf8330825f000c33a830b04fe113457f82bf0e3a1c6c097869d0ea233aa097c0030cea0c2c13f844d15fe0afc1838175003a5a7c38e871b04a217643a88f950b9203340978877165608ec25c427f800619d41858aff057e0c1cade825104fe177c2278f952af60d14144874a84ff19d418584530e3a25ac0118a5d0e3a1c6c34e827b8d32057a133c87708722862131c67504a211acb1585df10ed08d61668241166507fe9a885fb0e0a2f8a000c001116107ee00092f883e30004a5641eb800207fa0e8c0010f2906de00087c8836b000439c40cd8e3a1c6c3ab400383a2000c1a88345046a06d40f580cd0e361c741178acb0eae06dc6b1955a836f0d441a281731b99000e11a81b503ca07ac066871b0e3a0e440ae959b045e020c47f81b70eae000c5b7897110e207c405080a30c4617bc00541f182de1c6c38e875715961ea43528dcc80071c6c38e8757159623fc3808213013a05a40d08501011213a4352802b114e07c40fd82df0bde002c48d933d0c1a137c5388653061e099c00182632a7600f481e903b04f640da131c00304c600fc7f98feb1fde09ee2a28b9484cf2fdcaa28263a0da244485941fb8bee09c436082db0a120bea0f8c5010e3a07ec59541b7846a06d40f281eb019a08bc04181b70426068428084e903e22cac239847883e3191448341b7846a04740dac1610e0a17ec5f1935106a2504c0da88e7259906d611787050bf62f8c0f880cd046a020c47f906901b206dc0da423582ba033411a9407051606e211ac1610372049c0cd822f03de06dc10680cd03ea1c6c38e8351068a58b4933808311fe1a546e784e900ae0bdc11a897304fe09ec538423589d211ac22c41fba4fe246a0e8c15d018106ee0b081b9845e07bcb16820d17c64d4a0cfc76f0ddd04de9b68916824f58b4117819f03de08345f140cd8e4e0e640668083072e5b3a08ec08311fe43bc5b740cd810623fc86040ab89ca13ac98e855a80f71bec7304069810627a2006c2cf1569002e2ec8acb0b91000605585d9000217c4005806909d21b744a6860b04c60332005c00b001a01ec74d40f38be238dc24d407b8156002c00689150b9e01ec2268e6927c2184c42988350fb622dcaa682b71b1256b4708400daa760032066c65d096a23fc00085f10156176403d857b0aee15d422684b124fe08b4640400d87c2000405585d90be21b7430583c90ca601ec49c8c0f03f50006055800100f624642288e1d01e635ccad6800d1c0e34dc0668e5681e700040058e53015603cc26f8e4c81e700040058e53123201ec2288e1d01565574414886b286a13b469b40cd8e2e14aa034c00b00f624542288e348017049c145811d019a01a4005803f0af215d465e841f01e614a402c94ff110d049e0668069029a14740d1411daa76002a066c0cd00ca0a34005953b01e70334034800b007e24e427886351af1033600080f319a601ec0058919023a23fc0218069010e0a346b985d72a9a52fc3e8812d106a00ac1a380a1019903ce034800b007e15e42ba841f243214a2066cdcb0c2e3912005c00100f60334034800b01e6333c09388530fb6527411a412784ce2532079c00b015601cc4a68069029a14742ba93c703461b7c10a82870ca6049c5e59279134d002e034807b08a201ec49e857b089e002c49794172b5501a603d8069037201a405584c709ce25347188267109e20dc09b84311bbd033670e8451123101a605581bb09ce06ec03d8069019a047465b841f01e615dc2bc857503a2318a079c07b023a15ec2bb857901e6141c62a41d18992319a066c1d1196e107c06681bb0af615dc28380011a6e01a42348d3d10925042066c0690af615e42ba80cc83a3000469b8069037614742ba85f1051a34648359635051e0a242888d211a7a50ac53489a312f6194c1ba41bb8376074403480011a6e0a3468c8d21085a34f20e8c1bb1a8a224465b841f03a108562ec9136837754ec0dd41d18af215d40e841bb80f606ec57d8938837714742bc8575001a360c0dd8cbd006a107c0e8c5290aee15e443f888510d620bc25f85a307d106ee000800d1ae601ec025808303220194835877311fe062c2388b6a801b2bec03d4005842a0db2000c005001a07440008e3504ce212c3c489c71b461fc4413400180f607442268005000220e442681bb08224f8473441bb8f0a20a42e783e2800301ec0e8844d000a15ec2bb85791816271c0dd841107f20fdc00480010b3e0fa44148835085e335c1448da883a30014006894d122a173c44140058156137c14c81d1001a001403d8e31082633741448dad138e20e442693e106190a66002826303a201ec14c830d889a398a14cc00504c60034718857b0af2173c9f0945d106a0fe441495e484cf01ec22685b6813f027404f85a084c7137c05541fb889a35e20e8c0ab000a137c495400d800a002e055807b08a2222a002c07b0016001400684511229003649b8005801600140558e35001a13b4699400d800a04cca1a886d0f12271c6d182830b1235b2005c0050af215d4005886d0f1222044e381d11b46003429441d180f61144005886f109a01ec49e857b089e56ac497400d8832209a005c00500f602ac2bd85770af250d426084bf001a002c2d585a907fe20e4426843503a2) (q (ReplayFast.packedGroup 6 0x12c14182870512055c7d28f13213e02ac9c58da100ba1f648d791a50f5a352496091b682af12d447f809d1842056c0b1816105122f2c3048605050e403498e804b050618040ab897102e208ec0e68bf50e5a1afc94f830b11ce3d8c1d189e2839b0a0c30482870512180425a88ff17a65c1472382a309de312c9ab8a2082af12d447f827d13ee0ab43228015015a0aa4396839b0a260f6c8c58f07212636847cc409d85121824143804b050612d447f8059003601ac0378755013a02ac72384e50a2a38b2055cfa51e26433484f803902ad027625a88ff0c121814143801b0eaa01bc13b827302c20a245e5804b0506099430083c30dda271416582c706ee0d9c0e6961f0cba196c04e8b2f043605640558e1913aa26f40fc8af682b35a8ca9d909c813b194c98186b709ca0562025c609050e012c5e9809d00360074139827700ce34342dd8e2d05060a2432980c901c60a0c30482870512194c0ac845106c237840cd861311f63d041188f1283373ce49028417243d0566b5180ebaa763cb477f91ec813b12d447f809d18410326226844f07ba03aa04ec09d014227dc36d80a10146027430284b511fe3e549ca804b17a603241418287051218042dd8a3512ae1cec3b8865d19d60bfc1cf83db058a3694570404b809618141438601096a23fc0ac8203040a066c0f280a1014627dc59d9439251a4a7c700867f0c8619744ab41e5809612d447f802b027e10cc70682d903c7129cb0e419b8192012c3028287051212d447f801b00de2b646b788f91caa18fc12a84e5199a12142268b3b09ce0a4c15f82a5218232b41ed87150c950566143828925dd03260f381e316c612d447f80c9194903ae0ac80eb270a3cb48f488fb0ba201743098749033647b2075cedf2176431c01a80eb00ba184c9f390d10222066e2268c2882b305647bc8edf2176431c083966c82b34e14796909d23d21744b45411b8dba137c25a851d0d0607cc05986cb11be229408d819b01ba0ddc7b981591275066e32982c5189a0c5ca158b8f134e05664a8822b03d9046e57089db28de2ba206cc98f091d018e12a86010dba176454f845b08a6018c4738e2e80c7028ca1e84b511fe1724339806303ca000c06c964b21de2ca411f406387460e6c3b8947f14b9004625a819b09da018c008811b013e07fca26411b8022066c0318cad0c0213b426f828909d212d447f86dd0a3a1a0c0fa8aaf08b611644ef8de905b6121432e92cf00165804b7488c50d421c32008c063051a0b2c02182c50c02137c14484e9096a23fc2ec8011287a114c31083172856190c4d88e1f095d00460318e390dba0042031c601096a23fc2ec811b05320afc03187710d2a312c3a1939080c7176436e84b509be0a6404f80630d3e021c02184b511fe00ac5e5811280c7010c47f81e903ca000c03195ef02b200aa14cc4e908b2046c36e84e9051a0b1c30085d926aa1a5414c42db88b20c5c13fc4a708b5046e2ec86dd096a13b408d828903360b6c9af815f04fd0b6e2ec86dd096a13b430084e911fe0b6c8348695168618fc53842db896a176436e84ed023613a414cc01108b509fe2768bcb03720e8a08dc8ff0086027c982944d0236018c001802b030e2ca434f4267a14254ec8cd426393f60a74b67425180460bf415c4175864a0ca4148415f82be1c6c3f9415f82be05d412884f282bf17640af82518106098a0afc267019a09440ba973106be3e5417e871d0e362864194832502be01d404480871c85099e0418263018205d41c795bd1c9105d6041867502ea0e3c14c830a82eb19d4097826308b20bdc16d871d0e3609440ba85e1280a56e413383c918de164c25c417584fe005cab4812f04c6116417b82db0cea5a7c38e871b02e20bec102846d163e0c340ba81950336015a186c32918ed0bee3ad85a100ad0bde131812f08b50b6e04182f68533005c13fc69d04a219d438d871d025e098c22c82f704ce116c14c89f304fd0a6633a969f09be49dc097826308b2094438d871d05ee099cad0829908b6000c0668a19064a0bec18684b927b6164c16d839a861b01d40cb92cf0d150bee097826308b21c7417b82510e36286422080cd064a19d4b4f82670532116c17e802b04fe01d40cb806285ef098c097845b08b219d44c88cf906121b941c7835f0716008c23580cd05ee11b42538bf285ef1164011846b089216e453842db9b1a2a3213dcc3b12ea30fa135d09f23863e9417791ae84c709ec33a82630bbe1c7438d800304a227cc06683070d7a0ca412889f307be09ac9c8844b14ce33ac15d829084d72f2c1cd426384c60bf413d86750bbe09444f980cd0292050400e835f0e3a1c6c34c84e90ea2002c6e6826b19d509ee2ef871d0e3609ea16cce6104d710e4219426385b219d42ef825104d621dc13f826284d7098c33a830906be177c128826a85b3098c33a830906be177c12889f304d703342258f9484c70e3c09782d9025e19d422b826b2d3e0b6c13184e324ed0b6e33a8309071e0e2c1af80cd06520fbc6ad965a84d71c7438d87510cea177c09782510b9209ac220845684d7094433a871b0bbe0d7c13585c90882188c43b827e84d73ff42e4412f825e0d7c135871d0e3619d4128869d13e61d443a1865e84d7000c097838f15fe19d4184838b0e3a1c6c135832916f509ae1c7838b06be) (ReplayFast.packedGroup 6 0x2344b718f3d021a112c7a242179d7a137418e8eb683ff08b40f6c187139d079e0f384dd0c0a18040f641f99b0227120f6c4b503da14f450741ed91fe159c2b089c3141a1bdcb1e41e98b0230720f3c4b511fe13a48608a148117022c22b41978a660eca045c43b0115061e37c8a550ac6296a0bdc1071eed052644d87d7118e1c4447685ab115d05060838fd2813f041c7bd408b89ba49f43b8877f25ea190ca1e825509d600443028601096a23fc274809f1426050416389db01160d1422b967d087225042e48dc90d0207d458593aa81170a44045822f074637740ed41418c021824302801109d2027c509927d0ee21dfc321943d04aa147425a88ff05160a0c02a926308ae59f416484390b921a040a4801d02820c0c1b1839e829309544988b0b06ee49f43b8877f25ea190c25a88ff060a00ac2c18bef071a05ec036821d043e052453081cd1281052625a8653138a029c4ea898313b9029e87c8fa7199244c204fc09f28ae14cc142409fa4fa1dc43bf92f50c8650f412a84eb07c2004428e86050c12180425a88ff013e0a2c141805508ae24c4928950305760dc46268bef07e2029c52381e5266234744d689d6814f1e0c1ec8edb0dda29e421193ed12b1027ea1e825508ae018692893550c42079a008c6050c020a34144801100c20954a1e80a7032e061c04f82c71712052426e808508ae10e4a15935503cf3944340414980c2116c04fc197010e02240088605013e079c0a484b511fe190c32285f883cf018412a84dd010a113c7378ad48293029c0308011051e0a3430286010291079676d89c5092a1bb20a4d565096a23fc04f8bcb01ba0224043802b032e064c22984f909a207920a3c14909ae051a0f2c12309f20f9c2698147828e17249aa8d911311037e4a881f2814f018412a82892af60184144860901be029a07fc0ff03ca4314580848b092a2c0c97a8b0883cb2c6c2458495164a4bd459a40ff95e6122c24a8af525ea2be206fcbcb096a1bd4a8c877d285602da053cbcb00c218240598e6515be2b841e18ae90e0e2b6a030c01105120a3c30084b511fe299c32e865b03ce02240438bcb0326061c030809f094e037c8608be303fe03fc16f87232b324d7c5384061830e065c0c980870112079c2428289051e01cc28e8605096a23fc0f481e5220a4d7c0f692cf0676029c03083ac83db4d7c5e582931712085c158942b03da0e741348ae115ca2b745718aef0c82298a0f6c003073638e20f4c289051e2e440f2cbcb03ce18241e181e483cf14cc32d865d14ce07b40f381e883db064c49641e997960a3432e86050c12180425a88ff0b9237345e18b2f16860b1c06e898883cf065c144828f051a181430084b511fe4414abd935f0d7236343a281e7054a129c34541e7896a23fc8828d8d032e0b1c1628ceb013e018461c41e594ce12c42428609096a079c22c80a700c216840f284a70aaa1a8472c406188da01820f3c6091bd20a240088a670326022416f942b1cfa214427c41e5896a23fc04480871796061c2cb80e32c025ba44ef96b8838b1834aa241a98016183447d415980ce0a243048605050e19746f482830c0212d447f845902b2231449685c882b311645e59353034637a425a88ff02b254641638621015a37d20acc27114e1019e04e84ed013a13ac033845905121824143828302b2116c258865b2d422f2c25a88ff218213840b0816302b607146ee83a30352276c1e18df704ee372421f8c20838b0b2c163874f05460d9c7b995a08353377457083a310810566033809d09d609fa033c09d031e2f2c0c184eb0506182430282870512180425a88ff0ca62c5403380dd09c213b4610853302b64304139827700de2d8c0718de90352071c1a981c502b2129c11b41c5a802111c61641a98dee08b40e28f731c950566304809d0a7a2f2c25a88ff0306063c58a8c2104ee08c4144828304e6038c5b1806f09d6194c0ac844d1cce400420741598c120a241438283013a13ac25a806709da060c0c78b1501ba23fc610806f179609dc13980e316c606a4860853d0a66147405884b502b20afc0f98a95088e25441dc8c1482b3250c25a8653058a0ddc0ac81cd28022cb4a9941cd93aa1bb44e2887d1379056625a86531c7e259c37689c50c2a4acc2c588b714de49a4173829680cf060c0c78b1511fe251c3f580671949055e3be84b10de902ae13880e2813b012c1438289201a2f2c0b1815b013a02ac50f80e28157012c570409da72a038a046ceb91e723b7c1778f4c8097181414382890c0212d447f900d013a30840258bd32d425c743968445094e1f9a025c0ab011a12d447f809d1842056c0b1816105122f2c02582830c12055c12a8c6907ba0b4427790c10545055e1448bcb0c120a1c806931d0c02196c0ab94390399055e32d865d050618243028601096a23fc0ac81570546305c1538c4b1431055e0ab83c282b30b1c4fb8157962602be11d8970815712d447f809d18420a24302804b0506180405580af015a0b1c4ed961f08960562057c04b08ae012c25a88ff013a30843048605050e0a24806931d015e18045e5808d02b6058c141865d0cb6055c2e4867d1aea073660b83c282af05845e586530c1a0a9c30f82af07361d5ca098c89215a23ec79140ab896a23fc5e996a10e5a129c4a7408d896a23fc04e8c21011a))))) (q (q (q (ReplayFast.packedGroup 6 0xbc4167906c8133007c1e48011005a250c32980a111821f6c09790bd217e1c4445e88c700d2114c3028601096a23fc04c85c90cc21a32050d2b30c5a4504388913e813742f476c90bf216e103c38881111475026630684390c565a8445f88c10f421f6c0978ed91fce42cc20795e080d301a400f83c9005a250c0088653171a11341e88981116e230445d92690fb604bc85e8ed91fce42fc83d90b3216a00c4388824700ba03bc04d932521721e2c1a98131256e4212034c4b511fe18246f4801f00221814300845b04fe116432e815900ea24b42e488c5068a29c2016c6091bd2007c1e480110c0212d447f802d08b6116432e84ed0016491431082c71c5e000c0a08a9114c500b604c802d0142137c2768068814318246f48601096a23fc3b88c4b0dea28b40054069803e0f2432986090c0a004404c802d01423f9c85c81331db242f40ab84b52bde421433580690c5a22dc45f886b262e13140a980cf0a8642d40c3844d022242da034c01f0792181430495ef210a3f9c85c813320f6004476c90bd02ae12d4034887510de1ef442680cf0ace1594a7190b5089a50f437a90b70efe04447b98a50819f007c1e480111db200c40a74069a17219ac7f38133217a13140a985650ac242d422690b7022201a458389d08143174409787d10faa21ac45d92b30c5a18ac89f913b201216ac09991030aca4a2204cc6091bd2007c1e480110c0a180425a88ff0ca6137c27680a10ba204bc3ea88bb0c5a18ac30685c9001619d4067865d013205440aa8f2f23fa45ac8fb91cf0fbe04441bd8a0482ab1c5c943916082a32c1438b903c825f0964b2980331d89028685e8ed91fce429485c80310e2e0754099862d29fa22fa016c0a10c1237a400f83c90022180425a88ff0ca657cc15f81510e021dc4001812f0c5a1bd4005802d116e113443584df0c1a22bc85c90bd210a56fc85a4153a17a56fc85c41518c1237a471780638c0a0afc25a95f3003e180447f85c90016033c32e8062828312d447f86530e0241a430688ae826b1f5c2d5878e81af1c4438b91d0813300cc4c9408ba1fa5322030c0d700ad007e00f84a700c2113c0cb4061803e129c045401f813213ac0088653003e197432d845108962e3426e8061248a04d47708ebb1c663cea09ac1351eca414c6d08ff2826b1804329815102a60f54309814111f6169404f8f7b21c2432409a809502660174ac64153896a23fc329922f0352434a0a8c5cd0282434c47192268283184c95a88fb117e027c9b88f7a80c313ac14184e900c205047b2892520a601e4017834c828300c40a08b591fb64484917879d1839050601881411f8e489c8878107026607a20a0c5cd00624ad445f93170f4247bc0a9807702660502030cecd1d763cec7a88f491dda08f479b401f813213ac0088609003e13a426e815100c23d0a0a8c44f0c12194c030905b246648ec910803102661734309862b02934ff40a940a7857a498a030c4b5014d007e04c80110c1212d4030801f1e86029e0ab80d880c3004404c8457287a095430286090c020a2c26e828300aa13a403093552b4202b434085c70dc901864a084b50ca6029c5e581f8803f004404c894108ae50f412a84eb0c0a182430084b502924d0c2028505267e5a8400d801f09d2018429782c7016e2eb20a4d245128212d40ab80d91f9e436c906938b00ba583a04cc0990292113c2288196813305242288db10132085c38884b511fe1a0c86089350b9a18140a484dd08a250f422786010ca6055430685c10c4e33ac45f88c1117a4c5c3ed88c7113627fc0a890d703920c820aac6010c0a052404c82170e2212d447f8683218224d40aa84dd08a2113c01886530b9219842e6871111da234446693171176054c31381330c2648720a4c4dd0132055410b821b0ca6055410b80310132079c0a48231287a12d447f8683218213ac008860902f60a2c73284b5179606e49a9855b01bd08c604c821702aa00c425a88ff0d0643040f384eb0c0a1804329844b096213740a4822d046205ec14584b5179606e406f423182aa026410b821b826619940188cda842f137404c815503ce13ac329821708a2044418e9056842f02640aa81e709d6085c22584b1094e180430284b511fe08b434190c109d618243298107020a3d847ae8b8d0e22266c2a28f5b116e328c6358c85193e233c2308548842f0444682409989d6026427480788133055401881e70022181430084b511fe13a426e90c1043608b410b823108a212c43cb8283020e3f547e48f87171a04cc02d8fc10bd602647c68237039207546e482bb1f6108de02d8545026600c40a787b30f6e1ed43ee8835119e224c3cd895d2b5615ac397807c846300440f3815509d2086c10b84dd0436115c3008605096a23fc1168111246a488c86e854524c60374160956123c1086e227844b1579085e274815503ce194c10b8451020e3bfc7e4421789d205540f38653022223ec309922282ab13a40aa8451089e137410b943d0aae004430484b51e963d1479e86f50a8a1df40cb9636842f0044274815508a2113c26e8711096a23fc8608653063a3cfc30484b50dea1df40cb893482ab13a40f384eb0022194c10b815509ba3d2c76581d307ae266a0aac4eb02aa01e4086899b1d9222dc22588351a9a3b1a0aac133006e074c3e58155262e) (ReplayFast.packedGroup 6 0x42ec8728f79265241f4416860d1176002c4cd90e6809712d447f86532a763ed48ff80391aa239ac306800b2401007e3048de9003218143008011096a23fc329801f2a7601647e291ed0ba24e2c6a887d90c1a1e84396807f0096299c0048f39011b041c588407fa43e0ecc4328085240a2fec79c4059803e54ec3048de90032004432980591f6a184c47d80a11d71016600f86531c65012e253801f04a60064300801114ce023403f8059009634c200fc6091bd200640088653003e0a347bc90d10c2641f485d80a1810a299c034c02d08f5007e0088d0d0032181430084b511fe106c00f904108ae197403490d11e723f141e4810709ca48ac05e81fe80d318140088019003e115c32e9041096a23fc20d8d0d179618040348f790792139405e822d01be3f5a034c4a70022027400c86010ca6025402c8f4f1dbe17341e48613256a13947a688b7228a3d1a02cc107005e36143d3879b00ee01642048caa803f068c143828b20ea3de48688edf248a1c0a00cc011096a23fc00c822f02c22a3caad4019803e00643b886050c02182425a88ff04aa197cb358b42803f007c00c84b511fe312c3b8806914ce114400881a307121c7a034c4ef0e3d006600886051796007c68686010c1212d447f8019005a01a4228865d0cb6112c253808b080a4cfc33b85c10df602849e4828b03464c74700924b1b220e7c1ed80cf232215440f640cf839a37dc4e240a18c1212d4684833e80d3006430280690c865c7494540698142180400c8069080a181425a88ff0e5a1bec304801f002210341f78d0d287a09543118517052612ec22b8ba1054a02cc06c864b0a4a279a050c601003201a42028605096a23fc39686fb08120074b50840d003e0fbc016801117963434304844f2b42356c12a851709ca068c14582c7067d01a600f8019005a0044302860100d212d447f872d069e253c21c8c21278e5872016c601002212d447f94e5010a021c0448a6716ee00b456b4019803e004425a88ff003202141478a670c86026eb2283bd090100660088019003e13949bc8068803300449e381a3050e026c101807124f20a2c5e5801f1a1a12d447f8069286e0954228801918ba22aa00cc60905460062034c0111a1a01a204dc0111a1a5234034401f8022343400f402d896a23fc62e8a812cba1cf493f401f803e0224043828901360f2430286010022182425a88ff1bd200b42048a7718ba39f4015801900c7032c608402d8c1237a4044808705120a3c1e48bcb0c0a180400884b511fe49fc253806315ae1cf43b88023265a1e4c1e78319028e587200fc09b1796181430084b511fe1cb400f80e3005a4cfc25380fd08725872016c6091bd2004462e802d00ce058c73e402d850e00b200fc09b0c02181425a88ff0e5a183400883c90ca6007ca9996a2803f02841438bcb0c12194c367801e8143004403a804b0345026e04d80698c122f2c00884b511fe37a40348b13002a0a142a586d3184234c493c409b8c122f2c00884b511fe0a3c1448b1300d21f1c1de927880d3038c034851f0a4a09ec52782e7170501960228d6f15fa01943c9409983162352045c20b0406084c0f187cc80d301a429189fc80d309ec52582e716fd019e5e593c724f2038a031d2f528560062016c0110512019c0d1401f816614944d34019896a2f2c19f4011803200b400f83c9011600443178601096a23fc329806908b50046016953b01160064016801f0792004430084b511fe194c47b806300d3197432d81c50015018e0168011003e0f2404588f700c60a1c19a80190c121804329943d08a6236c41688bb0c5a1c0437a81570eb21dfc1a2811a80c70264008801f00ea018c00f83c900223b8401685cf19de4324753809a80c71824045802d02ae004400f83c9013223dc6f480190c0a180425a88ff0ca641e4aa288db0c1a20a441685c9001604ac45d86710cea19cc3bf87710cba18b438b806900c63dcc768907f083a2f12034d0931536420c8558a1703c900663298011003e0f2401680990142033c3048de9128612d4034803507d620b445d832d256618b44cd90d521021c5c86580192162116c86e959d057e10744f040698ca6004400f83c9005a026403480a0819f194c008801f079200b404c80a1128633bc034cee3133622fc418929500d23afa050c02d003e0f2400880991dc2250c0508cef21910286016801f0792004404c8ee1006a18246f4865301360064abf90d2813700b400f83c900223b8401a86090ca61bd486d877f083a044424f80e308ba4cfa00cc6050c0212d447f865d094e101400c8400813354ec016408b803e0f24034402d803e0f24016806980ce3392016c01f079200b44a184b511fe18246f480110c0a180432980690116197449685c926aa187c4c08757116e230409587db025e3f9c85f8a71061e05d4b2b9084811701a400f83c9005a250c3048157002214743028601096a194c22986f508b64d543bf8661011604bc3eb87d5118e1fd445d809906ee0afc92882cd05e2026c07f8b39016d026e8fc88ed23ed026631680d724064ac48e7408b80d21814300801f08a64d5425a88ff005a43041e480110ca642f476c8fe7217e42dc04d80311336044445f87a109f2132c0454069803e0f2401689430022194c03480a111821f6c3fb812f1db241ec85b81110132)) (q (ReplayFast.packedGroup 6 0x61e0418a1112c60d449618155173e2fb43b7933b17ca2f243978bd9010234b43c682a10d2105560aa933b17c90556380957d25862e7c0418a1103362a140c3851d0a722f245ec96cf0e5e055414e8a1317a1066eabe80832d9e065e1a88174830f55f49618351010628444b28961032e061c9fd8baa832f1b0c551418797760dfc2b38761010628449fb889d113e2bac13188551186284c5e880e5030e1c643418be727aa0b7c144900c830f1ccc374846317be10ac37f417b866a05d606e81ba82b314fc5f380151465055e5758395070e05565f689611756259431d41538c62053a0a8c03d1cb504865138120829f004430541478e22477a0a0c47b0fce21940bb8582825f176cac493bb0c1504a637e8630824f2f4c148406589d623fc2ed8085171610e44d480652c6a0d5a08dcb890ed9042607a8c210d75037e1d583a707522fc206cc20d1bf9023e0e9803729c101e620c8d46801f023c03c8f552046003c80e80d90896406c04a8613051a3b046c287a50f5e20d4460953711d61c2480f40d9a02e173c03c84591eaa0364760810701be232c9f340df9d82023c2ee9017001e4074209841f203240842f88d4908d201d424d85310c150366146808f80f23d548118fe3001e4074177901b08960aca03cc0d9011e405c811800f203a113480d82b31fc6037c30990170b9e49b415b8711202a035c03c40df917e20c41468ffb11b5036604790172046408406c800f203a113480d8613051a3b0420f927b0e221c5c03c95ad2029023e00784512039003e06f9017001e3d54047844f2035023e811842b01be405c2ed8485011e407c10484e3204201e400880ff0e2204242108ec10512021404180b92856182c1c0957d1295042606f9017011e407c271807920461c4424285db01fe082400890210b0e042422e845f203217c424d860b0a1e531c4df8c708213037c80b808f203e138c03c90230212218c45c8e4e8213037c80b9023011e082481085872979023e81180df202e023c03c84e92042161c2a284bb0856176c2428011021217c430594c7149201c42ac4109a04640842c3842b090a40640e584150b364e4c633408fa046151425d842b01be405c2ed868309ea1c4404780ff045a0044305819f0a76519207fc08311fd023e0078f5501be405c2f285f301fe09147fb400f811e3b0405880df202e0a3404280831fc6004422e85d1021a003c32c938b2d8227ac62f87d90392406c43484371ed612842c29022811f020c08486592046286c09386590212046c8118a1b202a023c7f18485010600bc2e687111292401431080ad05760ad44f58be113dd049e80a807901ae00448108421146d046e058848508ad023e2e88109005e09645fd86290fb21f543d688690fea22ec32c809b258255b4315862d05e61084047860f04460dfc97088e50602128206fc0df083a044433d96b31fc60a0c7fb40df81be3b02089c5f1019d03fe2279023115a406a075c08311fe16bc2dc827881bf0a3406cd53b1fc5035e36e80cf0022246c7c840cf802204a2064c53d0d3502f62499660816f1b44462800a814300ec01a80411d550276a1094a8813704242e8825d11e21f64004890a81171c4c91d407f89d65332038c201279901b604188ff0e5a17c453b4069820e5b82033c5d50cca58542a288c911a621ac3ed8a93098901663bb8059096a23fc2ef8451089e27cc27188651c1e17fc0454059959619cc321891e8097012c75a84151d65012e21084191f7100b625a88ff13e6190c9a1806d2691007e6c68c008033310c5b040118022182425a8de9003e00b4227845100960064034808480970db40504019896a23fc008841b0c02007c0168451287a0954510844f1a1a0064302804b264e157402c90d91dbe439408881ec80b3004402581a3050e019c19a801f005a114422786091bd200645e586050c02194c02c93671dfe487a02cc44f08a24f1cb0e81a3066a12d447f841b287a095451083ef07c234345238935090e02dc0df89a525ae087c4728821108601641f88865084a1cb4306875280b312d447f80711b4a00ac9a3811319d5012e00f802d08a2095422783ef002234343048de900322f2c3028601096a23fc329809d02b61394826932d045a038c1d988651bc2066c30988fb1e823d347a385452c6d00b600f801100322f2c30286010c12194c1e4802d089a50f412a8a21009603244ce8573013a49e407196b51dd654ec2e891f51e5a0444b70404b8c02007c016844d287a095451080a30022181430484b511fe021c610899c805b0f2400f86091bd200643008011096a23fc32984530cba00b4043804b09f6002c30680592a7643445c08ff080b354cc85d404b8ee63082016c0eb152d007e02c860900961bd43b8943d003e00446868de900322f2c3028601096a23fc22d80bd00fe0a3c042802d013501fe03f825311fe587c4ed81ed1a1248dc7a6872d0ba22fecb70921717a6447205ec3ef019d0166304804b0dea1dc412a943d003e00446868de900322f2c3028601096a23fc02c83ef017a033eb3e843f010a269421e872d0b92133c971836b080a08344cc931c817b01fc05e828d05160a0cb0f924303da27148e140bd9c7a07b487240a1851a4ef203fc161024d016622d804b803e18246f480190c02004425a88ff0ca6197422583c90096) (q (ReplayFast.packedGroup 6 0x2b040088283081e1c0404182cf89121d8c8a142b7911a116215ad3570dcd0ace8f58b1d220103ee07d8a6501ee3292030c1610b2e2f8c12f806084eb09d4a1541118bb60442005c00b0db2072a158c0a5015a120a157c90502c217ea156d4e5263a28c2153c77b10e50a960418498804b0b2c0128a62824f58d409341bf8be206fa151c4191a02351a14cc1431d110a5e227845108f509fe240844d0905042629f827f27aa03e4084427f8c922f9c326847684fb0e1c14d4223a5e2088a13dc39501a1088e11185632ab109e63578680840718dc3b4885a83f7080c0aa417f83561bac0fd409985d61b8a00fcbeb053e007a022c04502fe0262120d553107a48d2066c2cd0482366c06640afa63a40340574277a1b247747a09237247248c4137c0330b5909ae5dd837b175509a698382830f8d096e01582731cf9095648d80b8848f00d41f542458022078a11fc08313d901b6299806c8433004c10c423d8d322422075c34501d508de297849c846b39ec9b54231849e2de210fc1ed0b1a125c522421b872650ba10bc39d00060e6a104d10112ba479a0dec1bd1775080e30d861f0dad080622d84f108b1027e04f8ee0835306a404841ff8ef2181c5648872808307fc02080391f6507fe1b790b6814302847588ed9005e3dba0fcc439090507a61d18026833323fc0cc84b883cf267c37341e58d2621dc56441e38696073604196ce823739ec0b18c2102b6046a0cfc699033d04a637081290daa374a05cca57270d009e042802708a212a4253828f051a0a24a4582cb156d009e2a381cd0172078c01383ed0092113c43b84c303ca13d426984cb0b062e1a0f2c44f09861d342728e971cde04f45a58932804f078c327853f004d078e0e681e3089e079a0f1c1cd0172151c024844f0986311423d8ad709ea13340f240b9839a01242a384e909de138c2ef844f0986078c05c94e51cde1d342a3945515ae383457e8177282638ba0e6c28f0399079e23d853303cb02e4a7241e39f4611f4339867503c107364b482890022020cb6783c71ab1072e2ec814e839312e421d84828333160c0cc4143a66a1aea003c6c506220cf4403880d02561e840038d7c81cf175436294b301cd01962ed80530106021403288ff002226a40a141c58be214320cdc5dd022317c40a7409b97163082048c0910136066c27b4091a36e0244789808311fe04448cc8085051a0124008909f0372113c7d291c30ba2196408680391cd65b048e281d309de003a0dcc143017204bc323847717cd04460488f13051246dc32c83e101223c4c04188ff04b643dc04d909f1bb60e141ba85f12c6a41ac89791af029e11d4a1580112a064d5437e8b270ef627ea04dc091051a3c4a048c0912332044414190f700b63f7c088809b038a0af40dc41c58222026c12d931483731d9c89781110506380c04891990b9e00d43f787f8822313dc048c09b08a246dc08880730022013c12d844f235e470c30986590ea6427c1418091238a1c449298c0301aa1c9c52f4091813611448db844f235e184c3a9909f0cb2470cad6800509c6463c00791bd0e2e07542a2862d012215ba0a1c141025d026e0a1909f1f4a00bc12d85d103724e2c0cd87d5236e22ec04d8a7f29d6105c89791af234a093c31085f10b92053c26a8475133e471472791c2837346640a1909f0ba23e9403981071b4219ec2a791af236e469455d84f082873e9403981c5219a498c8cc828321ee016c008802f1b4e5acc0dc91b7082644bc8d281c908ba11a40a191ae839303048d285f104b6053c4cf91b7093609bc1d841c59f4a01cc86681b9225e0aec8c781c50176075c8e141c5805e1e9c3cd82832a7e43da0dfc4d526a906e601795090f4a49a414185e721ed066e228844b04d5061e76a953b1e11060e1f7905882cf17cc0a7406b80d600440b8817301065b3c56d8ae513b62b84abe93db0d5a02cc4708ae882b3276425c406b830e01ac144824d050e0a0c105820302e205645be406b8406084c143828304160a240b88b7d010605b403581830336068c28e801102e6059c13280b3157e14f45ed86cd11be235c452880106462e745cc946f1401060e14482830be60b1c0a78a1f0bb6015a035c5f305120a0c0b9806b050e060c0dc94c9029e176c0d4825a8373060c1438203051209340658c5a830f0a1c141820b04060a240b88b7d0022084c2f985d9030e182a0d4ce470945066e97383c50e7e26120c3c5d9153a1a4c11a82e082af0aeca0341558b7216c40a7413792c605545f6876f026e2f640408d2d0be21e343478696826f2bac0aa8bed00062a140418a11044e04dc5cf81a904ca055ca36819b100620043278a13102220744af829317564c6c0d5872b0781055e0ab8bbb026e2e7c575818714260a8419b80b302aa2fb430385ec82af2bacabe8e2127b6522c0598a8517ca14840ab4187826e2e7c575808314222f440c38be50e5e2f220c3cbd1079a2eec19b8186835350ac0cdcbd11792367c0c3c187016504de575808312c609c4632966f03364cbc5f58b3926be36345ec87450e9a0a745e88137220a2c8c5ba8261025a003c5e483f30b12425a0cdc17b16722f441a08bbb17d60a745d58c6517b20a4c1388d8d265e39ec542931b2cde4d7c882874d05ea59041718b7506b201cc35d8813179214744218489272d) (ReplayFast.packedGroup 6 0xa2479580ad23ce01740418287050642dc06080d505c20814109816916ba244c5128fb281ab02941448f2b015a479c02e945704e209cc1438283216e0044575824d05aa035415582a9002a08e4a4581131a761474004887123f2069c57286552912521456d970115c5035605282891e5602b48f3805d01060a0c85b8287002209340608a251f660d0cb0681a30b6204a48ce40ad815a08e400a40ad814a09cc1448287049a035407e81c501f20304170847f015a044e5b58163034503f606a80a504e60a24143824d043a03e4a1281c102c6067207cd6a101490356052827301fa4d0a052c0c12202035485b80f1059a50ac16f82e3040a084c07c80a50186006414781a71e56016c01989ab0bd64d0c8f340c3a8560b3404188ff216e44048cb829120d6479cabc87e30fba1ff43e8949d2072058c061879322ce2e6c8f940f18022035e0418d5881ab1aac22d40cf87b60ed44fd40c3827a15f45c48a2a81731dbc15a40b7823e54ec77140ab961e3d12050c46505bd0256237891e811f00d4a404059884210648d040258c061b6400c8009049e1a3c4dc40198bb21b7c0088287010623fc004868302aa053c12a80b90696295c490806d0be20a3c9b482af004a06040ad8163046a016499a8019039245c2012c0090dbe0044147825501720abc9b485d9029e17c40aa806d1242295c1a5828705161a0c99393c71b5e016413f81210049016604182d3010652a44bd898b068a08ac59b870c805b25743cc95e0802b00440e640098a7a002406784df00221b742f980830bb224840aa84e904ea0b8c25c820d10f6114c22492770171002603780d70bd1001604a84e9000a3c3c00a8009024a025422b865914c23ab4277800f1e2a074c05d87a710c623fc2ec80910b0e10542508f0b08ba17c408886d9298e02dc0168a42801302540028f0f0012176422784e901ba03540488f1511fe138c20a8f0b0be204441168059298e1a6410f4015812a13bc00780051e1e0024047844f1e1a005478a84e31daa196478885d102a24ad42a28f07116e0afc41a94e31ddd023e04a84ef001e001478780091d5a29840928f1503a6272462680d7012258e46304005811e0012004c009030e0284047c44b1e2a023c78640a180220282004d26300222bac32c8f0f000b001400440a19e1e027632c8aea812b001404a80098012116204ac45b000b3c2404f95ad000a3c1c7fd88db105a22ec78a87172c9e43c47868659089a3c3a047c4511d5a13bc00784e30f963c42004cead08963c242e785d9013a093c31080ad2ca220a443580090be64d5433986751e223be4a91854308d6002a004c44b1e12173c7568f152ca220cc3d7809d01420b0c00480bb1dca112c78485cf0022594441688bb10521f7404e85d9012a02ac047905e81571b7406785e504da0bac31687010171028675681d703a63c1c0078157013f54ec76a409d889a3ab4008803b0b9e0f84777809d16323b9204ec24d0be602740058b57018102762f985d90c3a18645648153042a0a0c0d4409597f23c241f2882924d20a0c77285e71dde1f7404a81131e1655e416680e31ed2522a04ac7850bb202440478f0b1a8e3c4427381a2811f11a40df405780222baa00acf0d1e2a015c27584dd002a003c788887510de151409987bd109a538c77780a71d5a00dcaf340579e1a3c543098057012a114442988351d5a1ebc45b88eb1e2e13bc047800e812b3c343098f1500ae114475680952a6e3c4427184e51e2e003c475803703a6536a02bc0911e2a3c3c32c858700222bac4c3805504960a0c0dc8c6d013a165200ac4eb09d213740078f171b823c42000c5f3029e0a1c39383950bb61774380801500220a2402b82cd00020afc3c680d50b8650043b1953b2251000602b85dd0e4e09c41398607051200541ca85db02ba000404f82010351027e1bb851d108a02cc8378a7b17622e640e789ca8003015c2ee82890bb6028407885b304e20c1c13980150b961c0404f851d04021ee41df94011c7e39ac5fb82590cae19542d586110fa21f6409587ad1062254c8ad904f0cce1a1c00082f8813f080482f405781e2176c2ee8b4701aa0044393839513f500563938395002a015c30380ab1db5005607885db0bba052c163801504e2288a00ac5dd02960a2439385db02ba004430380150a3a0e541638377013e1bcc15b409f8106271476d81bd090a1bb425c84590ed20bb4853842b1a9210dc53c889d11122edc0d685630a9a171471488e3013d00562ee814b058e03c43318289049a030c0d18273002a30820a5c0110e4e0afc1448395049a582c06d80cb143a0b8412d815b02d103c61c7872681870a1c167406f8022287202bc5f3049a015c2ed8101029d015e078806f0f1a015c15f872680af01bc1388011050623a4078878d054218e42d983072d4211fc056864f17a60a1c144824d0186015c12d89a103464d4c35a814a818703c403796a108fe193c3c680ad049a058c0ad825a80df03c45e98287002217f4037838f147214e41c7929f256e004452b95bb09f101be1438bd30bfa4a7c0378b55050609340b282cb058a055412880c313f50b3e0088b55143903c6078828900220a1c5aa898713f503c6393801105060a2438082d101e20b8415f845a81e3515c166840f01e20b5416742d185060a241439457059a)))) (q (q (ReplayFast.packedGroup 6 0x476c2e6828b21520174026804323a501de2ed815500d901a638b808a80430a1c010405fa47248dc9188f4104de4362017cf1f215246348ee91e123b61994073402189de0a0c272805f0a8e014c019829b17ce4ec42ce8f530022020cb6781f313f61d3c139885d027a0dac4a8802e800f0104003802109de13ac91c84e5246e48c4332805f00d2574446987db2c9248e42e6825721b101a60109239246219947e680691a7e4362034ce8700ed017e361803280430084019c5db02cd0086277851d00ca16740b08083004213bc28e824d00a60d4498e8be70bb617cc27280b900be3e7c5e985b503da0044abe8a45073e0e8c17582ed021226f45b44021850e0082017d23b0abe436a010c16109de09342ed85f300420404abe839f0746042407140218bb6053a003c04109d6176c02984e50066020c0b088ff271213bc0ad8065263a001c01081110be203cc3618caf17ce243c7cf8141060a492c3b7844f06a60d7c330807700d200bc91d8e7503d900be0468fcf22a218540178941097902360f6810712ee3e2a03bd239246e25dc8a7402180a613ac272803302c213bc0328007201a056c9c48011010623fc2ed8a59004248dc03b924b0dca170452b80b9054e0e8c0f680cb2c3d01de2ed8caf01d6053a010c03309d613bc032900d010623fc0ad805314b213949bc93890022176c0109105195e03141728a26804300cc27584ef00ca403404188ff02b6014c52c84e526f2058400393890bb60c1492586e506be198403480770146023420c8020811b483490780e72186494c991838f011a3ee2010c01109fe008488c80e720e2494c134838713f1028e91a923301ce435c9299323071e3f2c046c10703d901de87a91b500b24684010c4ff0bd60ff41514007a7124d7c04680a5000e3c3c02c8076800f001c774911921d6442488986c508322182003c0211e7e482491a91790832001a010c0210d8a028c780916f083214b4a68807880433d140108211241d029604188ff022203cc9d08be7028210e413c878681470c4436287fb1735023688a8091246248dc8bd83110ffe2e742b18a7480ef43d404891b522ba2ac48d040699e1e3d147a18f3f1de61b144bc405f82ee100a019c4eb00be445419a84eb26ce0a2c86c85d1009a1f643d087d10fba016c019828f01060d4403b81112c3e482c39282bf15a6453a02fc019010623fc008805309ca13ac2ed805d06a206040c693790696017c0c2854b1712308202fd389144d01761a8811080871f443c280788083017c8cb828700860104052878d22020174795805b059a00640d3828b216e013401989ab0b4e1f5445d91f900d23ecc15f92652395017e020833500be0a0c0938043014a0234509829f00820174795833500be0a0c85b85d1009a1f4443584fd014603b4056813d027e459ca6191f2815b0cd402f8043014a0234509829f0082028c076812d050642dc2c490388147010402180a5066a017c141805d02c64162046c041066a5a8402fc0a50082010c02e82910f1a0af422d405d8d6241aa021c06f014a0174008808d051217a41c383350082010c0938b91220242dc2e882570fae202c1db83392afa0c4452b805e811b010c85b805d0ba2095c3eb880b076e0cd402082910bfa0c3c19c405da32e0044041834b13f5010e1419101014a00441468f2b010627ec2f482c105763ecc89c810721310106008804100860d2c8cb4043866a0294021948b063e55f41c3873d051a42dc1448a570ba24404921830704ae459c3e883110fba0822021c0a50022010c141828b2202465c02083b700ba1f8c405948b2afa0ce41c38a57061e0c4402fc30722cd01760088043014a010414191011e56479c5699139057617a2020c0411439010e00880410106029402180b108aa0b1c1658f6913f5010e85b85d11e5600cc12c87d90f42479c7d980431d0247d400491f90ba23cac01982590faa22ec0464043a16e1744795803304b21f5c40c80110082020c05291cb058a379c0219197003247e438981fb05720d4c1c183b713f5010e2e8803304b21f5445d87d710321f643d0804123ce3a041dc91f5001247e4389838306a6542c306926480830104a2b82cd23ce029412f826105060a3488087c71e56016cabc87e50fc21e843f68043057a28ac16e88f505be0acc10684d880873ecc97d8442808342dc16691e70ba201048cb8287051e4404795805b0491010685b85d10a960104058945723ce029419a80431e56017419394d307ba1f4493480a301b63cac85b803300ba534c3ec87a100ee043c082800923f21f4409585d1064e0cd4148824307a6020c47f8e27134a00ac02f8b5d025a05340c7857d027e1e4409c916723e6090416a866b062637cc89c829503620d543e781d107ea1efc0ec8a7c81470b34052829f014602b202fd0b72072174404188ff005604b4a5f4043a16e1744166808311fe0294021828922021f1c2f5805f134a26ac061803d031640e2056d1390ff247aa046c0a5057e44e42cc91f6808342dc0208fb3059a479c2e882590fa21f643ee87a12af244041448f2b00ba0232052c0a5050642dc2e880d5227202b414382891e56534c3ea88bb00222bacaa787010106596c1e6968723ee116c22987110e2e159c05191f92396298c00485d92bbe08cc0d740d5815a494422940ad814a) (q (ReplayFast.packedGroup 6 0x4412056c0ff1d1102ae04181f2814b03fc99a40a381fe0f3a04ec0ff0f0d026607f8476812f03fc0e1409581fe27d2047c0ff10ed023607f8c20811703fc4d2407f8106240203ec08311f901e60418a0280eb020c50a407181062812034c083141501960418a0e805703fc015405f8106276a02ec0ff0b91016604189f080ab020c50840518106270a026c08314190116a518e7e806b1c9ca0984e30a35005e34c80b8801b003400b8ed7006a014200bc5dd05060a2c0088ee71e0e013402a80091e4e066c52b8f1b00ba150402c804506223bec1848307002e494c1da948b143901167838ee70106257402287e31df61ff4b2b40598516151c02c404595b601141838a0104be0ed41758b3e80bb013402a819b1e36004452b80091e4e0a2c78382831dce020c275836d1e323abc02e895d0fca20c44a9405d861e0c449258efa80ab01340088f23277a01547938215004e13bc35340559e46013414594c51e0d013629f8d290a7e009c301828b001a020c983836d009a3c9c27384ef0db21b441648715012a079a026c53f0c060a6c1458f0705063b9c00885dd0106151c3418be7276201343bc947d03fe32d43578d8d127e311c02a404d801a020c02684b880ab0c4477d4045a91606f2006c00d0cb23c7a006c0451dae003457d8011024a076c508400d808a3b5c78f8f2500aa3c6402e86591e42017c2278f1d0a8a00441418aeb1dce0af40068ef080bb015478c8f1f0cb2017202fcea903ea04940ed801113a5017679284e31e4e1c9c388805b80222fb202acf1f1e4a011476b83e10e1e236c41688bb08b6196472790791e4e350c7784045808a0146a9d8f18808b01141298f1f0596012e008809c808b3c7c32c85d104a63c7c2278f251e3a4ad445f88c1112e1f6c0258f2700323c1c02296530a81012e44d854109d613947918f210b0e15149b7403588a2112c75780351e49011676b84eb1e463c9427784e51e4e3c8436287110cca17d201fcd7121ad00d61778f1c806323fc022402d805a3dd4a9d8030805b0a2c0168281007e3f4401680351ebe00c475a804b1f96068c02886b51f7100fe01a8009254500b601a8f5f1f0200b47e8805d006200247e6803f00b6107ca408e82805b3e0401a8f5f0bba00c402a830f00be0a3475a802d1f7217c40e281fd029d017e0188f811f9a15fc02e40559f0201740188fa1006a3d7c3dd8f93009607dc7e540518ba6104c97e95e0809700d47af80310ba6330498986c3009500b6209802c806b0a0c01880551f9a00247e885d3051a3ad401a80510bba0f847c0807500b6017c419882f0f46231c03e84131f7207140cd81fd0d861b84a5b8f93027a27941828ca1076a046422a405f851a00c402a8fcd00123f442e982471d6901561468eb50062107c1418f81011e1c2a025c19b0b1d00c602f8f7500623f340038f5f00aa3f447d980650d861b147d0828f02223ad4025820e80cb001c7af80551fa2017c7ba889b0fae231c34487111f9d017e14680310516001c0d140559f66017c0188fcd00aa0a3412585df004e138c02581110be2007407986930b9210e4504405f800e3d7c7ba805f0b1100c60038f5f00123ecc7e8803109ba3f3c7e586650266336a02fc1331f96138c7d94031829a29cc018805d851a3ad202cc1550506177488240538106281a00ec01d02ee102a021ca15141e15845064025804a06340c784ef00a613940218083267612e46e28be702b606645e9823901060136a1589fa8087020c99d83e10932001a012c3510047010c99d8083004612e4225802509d613bc04188ff0bb6139499a8dc500ba178a012c0230106112c22888ff0a7e06840d186bb009201640128b648047008c02980490a7e068a011d33b010623fc2ed853f004601343a6873f0e8e2f9c03f81e5010a34a2026c04d024601c40d186bb16e6025a011c08311fe008c00e88f280870d44021813d00a64cec041853f09de13945f38dc5009a066402ec5f105590136277805307c2020c47f800700ca52a40d2816f15ad010e021853f069201340fb84f480b306840d18be702e658d4103404d86920512021c53f06a21aea013c083004d00be00e80870e9e2b0410c4027804e00442e1401f84be0984138801e804f2f2c5708027063e1dd42f493db069638841c38b4514260a4c24c864a804f0c7c9ed85e92afa2b845a294a9069638843ba838701661d6411c88ff0682492453d8bc7004e2f341128b990b2222743548bc1179227345d340278a3a28ca010cfbd240a485c17790c6800f001c02084eb004e00840a3802109de01a2013c02109de01a48f0402180860084277804d004e3c7c8c691dd23c243ec02d86c50b9a176c27291db005e199434288d1280a1e845788fab03b6034a026c4ef009a48ec02180210e4e01941489263130e2bc473a8fd103ae05844eb404d89de1c9c02685db00ca139402f9405130e2bc4b0f8a14809b13bc3938043004213bc2a380530bb60194272804d002202cc14d808302c2033c1e5404d8bb61b0c362811102aa3c3c8da91a100b212dc337404389de008427280430e4e06441458011010609dc02e8079011a022c05585d10099023688c8b0f20e101e638b8a9b161e48ea026c08b009a1f445878785246a01e4907408ba186435c6f084ff1476026463a4043804e3c7c8ee91e121f6) (ReplayFast.packedGroup 6 0x17401a404f80761214215804f00ba3c5cad6845680bb393c78a404f80763c540168f09116e22fc41a889729c6151478884dd0122161c51496491d5900ee78a802d1e12003438b804f1e1a001478b85cd00ce017401d800f1dde0754aa780ef117e3c4444b8ab909ba0242033c0051e2e00b4784804f1e1a3c540068ed502a2003c03384e51e2100ee0168f09000a017400780a700750176027848515f6115a027c00d005a3c24027800f089e3c5475681d7005a3c2438b848509d602442c3857111321ebc53080ba809f00b47848005089e00ee78b8f15090a3ab453088ee805b00d40168ead00763c5446d882d117623ac2d59320805b00b457d809e805b0f8401a8187001e3c2402e800d009e00b415d93591df20d7c31e8a4d0682085a02ec00f1e1202fc756804f830e3c2400780051e2e4a54417882d118e22ec45a8aad001900d60028f16805b3bbc7848ead01261854994907d12de20a49348b0c8047112c7864007805a001c9b48bbe800f00d453c8adf004615945db8237000d008e56f806d000f013c038800701ca00445dd8bb1176a4e6c42c88d91086124422e852300ba008c50e406d800e00445dd8071006a29e411b852f176e06b4a4b937d02e60fc439e85172c2212ec3288856809f4cec059400797662ec40088007008312946d84035808e00b65d88011000f2eec5dc806d0186031403881cd143a023c2c880831142227408388d910aa001c1f8878d2c220a745d98ba5167250ac04c8b9714f22a645df810f01661aa436386830001001e5dc81cd143a023c041807301362ed40b9802d14f2001c5ae402d80e22ee40e68a1d011e020c04d8bb5010201b406180c50b22227442a8bbb005a2a1c5d983b12c22104c03b8040805b2eec0388bb9039a2874047808301362ed40b9854b00da030c0628591113e1f0444e888910aa041c5d28a99177e02145d983b112b65844016842b082601040278035176e025c4aa4035977258141bb8034810b02145dc409b80e22ee40e68a1d011e020c0368105177636f45d98b39150e0264a2b8b9701be29e407c816b12462eda047c51d0a4a0eec059817301022fd43c682a10139020e50e81cd177201b406180c50b22020c44e8bb311122a1c5098293011e29e404cc1cd000e05d2047cba51776030c0628bb902f22efc08780b311ba0fc4042d4570e5203e42158bb70ac61bc2041cbb900da030c062859111461ec4450884300e211740728115016200445dd83b1040610ac22a83e1085101b63b2875f0166043c5df401990be0192002c0190009018e1a8813680bb2ef4038404986fe0eba01fc5d1271604d49d94007807e0044117816106a20a3c14582872ab64c9c9e3816d02de001c07f80c7143a359c5b3890c807f0d4401f85db02220044ac4804702c2012402e80dd002901760aa822f02c207bc53293ef08ae57f47334049876211442258a65090500fe1a881890022011c11782870516055401f83b1048a50aca1f80dd151500fe22d80dd00130044003c1e30022035c01f801500120f3411c80110182082c109816d02e60b8417182890346058c49382850562001a01fc009002a08e406089a3034a021c08d4009802a030400480f1014200ae170828904e603d404681688013004406b803f002a0f34015832f2afa002428e801115d602cc56d805f15d21aa485388a110f214cc0718ae5285605ac28180332dfd00fe00a802b065e522c1b2823903264c1c3ad8ce505aa2df2015c015267a0a4c28e831f0e76522c1bb897d079a004457583a100be2b7457490a7113a203c0d993b915cd00960b181610eb602a409d809701ce071a011c2710a4622cc9cb833500e6007c1484007891a0ec400383e10105007600e8019002e0104146828916b6008c01580250d8600fc84d907121120c4446d833d101220aa01fc0172a760102012c009004900ae02093851fda03a48444023803a0a340088017004600240208027004b072c2f8953b1585008e14485d90032119c33a85d9013a1a3c47a860300320fec50e80d72e22036c5ff401d802e0104a9d801d0512005c020828d16b643747f69071252a4d64414883321121f743de80232186257418781f7007d008e00b8041252a20a443594e72c6a2b3486b401d89f6005e024828f0512176c042828d0022119ca158087002e05540888a572b1201b414b8023013610dc21d844b01da06ec056811901c20072011c017022202140089589052e176c0aa806d051250ac024828f08ce0a340978373094a03f407080f701f602940808cb1003b137406a8e5115d6033c531823f05d6044c5678ac7135e2b4200bc0870022012414785db051a021429f86032afa008c0128101002e08bc04780990b82017400e802b00c607a204cc06d013a58d44948482811f180c29f84390876027404c8d8b023d017602e808f03f103fe16e806e81070f740134031810600c2021c083008503ee07f80fa803f03fc00f411f81fe2cf2005c0ff0015018607f8060823303fc14c410981fe0422089c0832d0d043e07f819e820303fc0a140fd8106066204dc0ff0135036607f80d881f3020c0ac40f38106098a063c0ff018d01ee07f807a81db03fc3aa40e781fe0702071c0831329036e07f86fc81ab03fc0f040d3810637ea067c083138103160418c528187020c2df40b981fe))) (q (ReplayFast.packedGroup 6 0x34c4b6802b005d0016000800d003202cc018802d00520edc0068001000a01441128009002200944ac88a9104a4b84011876a805b00a41db806f003200140008009004a0cd458b966f265e2fac1388745052600b415080b9274a003a018c52500a500bea09896c805700bc9ab4029800200240038029189e01d2014c00d000200140288009004a2a6401a807880330034000800500a2009400c8075153201e400680010012009413e8007007218cc02c833502110066000800500a20024012800d04f6034411e800706ee01341119604802f065c004400580060034004821b000e00140008025002e0ddc06e80d9003205ec9cf4017a85e0022002c009043601ba000c00100de00441758009000200146278b528017086c00440058012086c2f4838700020034008802505d629b45a0856700090006008800100610016985889f0f8222744078229074a361c0bc9479016a04c4014964680030014004957d0bd20d2c00b82bf0002002a00bc34b063e1cfc0154005801250ac2f4834b0142001415f8291002e00ec22d4039859a01ba011c023007100d61c385e8804700741bc80788023020c008800700ae0034011805b006a011401f8387072601b49f58076806b00442f48006804700440038c4f00ad004602b83b7006601bc008805b00460cd40498beb02e209c4b3782a1065617649ab4023876e004402d800300ae0074040803301660034b448026803b0e3c0114011876e015c01a8077003a0ddc0118010806b0edc0378033008a00fc006863327d60cd4049806d005a2faa00ec3b700de00cc02b800d02c208bc01a939f066a024c9408b390076007201ac561260200f2019c3b700c601ba011c02d004500be066869d00f50066021811d27dd003657480190096003419a8b5517d208e401a8a83006600bc5e78065063e522c1c38ba905d62d34a158a1300be09cc1499383102a211c0468b5102462f7414287e9276d00d62de800c80670194110821b150500be03280e5009618dc006833500662ea47108a8316aa2fa41b4875d005e2e741a08034805f1bac0d583a9005e0c6c18a81eb06b500be37583a9036a00bc40b831328f100ce5768034801b00341a58018801b00d400c8ae90066003411c805f033a022c12f818280bf0c7c9248ae88067006418f8ae90e7e058c0ad874f00690036019805f03260194059804b178e017c28e82ed000e01cc012853317ae22cc46f881b084e4e5c17583f1179e2d34a2b808f00e600341f0828d15d2099c6ec8b552781017e05980910e82017c09182390031017e146818b002602341188773058e2ba2019c04b00ca55f4018c2ed000d00be110817e804b32440414023805e0b2200dd35f2486057c9ab40059ee20282000c289050e006c002810700d60a0c2f981cb006609cc02a805f00460b1c000829305aa0a7403c80611be201441e68e9f00c9006e141827104e60a1c00d8023021a040c08580090166009c2f981cb058e0b2c000829305aa0a741bb805b01562e8c5d783cd1c4208e41d58be9151200c405e81ab066622a418981b6804717cc0e5805f000201d200dc28304e20a1c380801b00be2c5c16383cd1c422bb41498083001d006e083800901660a0c14485f3039600cc042827104e60b1c16a829d060e006c7698ed91dc64d643628ebf004a3b7a00dc271010a0a0c14482c7053a0c1c2f981cb029e00cc05b80b32a76006c77e400b80660a0c0058f9b2a763db2005c27105060b1c14e8085060e17cc15082d7001609cc14480330046021ca9d8f8e810f02cc01982d5010e54ec52940878d8a54ec9438fb5004a3d62011c0271d5608044dd401b8d8a54ec9438f2d00463b12009c0130036021c04a40318a3a357c9778031022d00e601c805a802300441354093802206f2031c01100c5023e00880f8810b004452b408380220a9200cc01100310206008970a80ef0044542407180222e7a036c0111755019e0088b4e80bb00445e8405580220152027c01117b1012e0088be4808b00444b0403f8022259201ec01117bd00be01782c4807700441d8403985da01d2017c02f058217a40374035802205f4032402f851a0af457d828b05063672016c01101e5008e0ca8163005e0b54012400f80ea0194028817900f10036002800d004642542e88009010e00b47cd82c704ba08c43ec800f1f7e466a016c08700124254065811f011a04b4a5f800e80470a34002400d802e001601c8f0f005a3c2401e803500763c34011800f006e001476a802d1e121734562800d1e2a3f740e987211d0e3bba011c02d1e1200e47878023005a3c240028ed51e2a2bec7568613007e3c5c2728f1114d623aa01fc02d09de3c22002c0051e2e011401f8eac808b00e4787802d08a23c2201ec4511d5900ee01c8f0f005a112c7844039807200ec01e8ed50576012a01ec005007a3ab478b803f9fba00fa01ec02d1e12001478b8fdd007200ec26d844f001e251478640399e2a00b47848eef009e3b542e880391d5a00f4007844f1e1a001478b84e51fba03bc788403d800a013c76a803d0ba23bbc78b8fdd008900e60278ed50072174477780051e2e3f740868948809f3bbc242804f001e2bec7568a610cb233241418ee4809f013c7ee8034809f3c540168f09009e3c3402e88bf0f5a019c2278eac80cf074c01b94b880bb) (q (ReplayFast.packedGroup 4 0xcc0598027000208ec0028171068a03ac004804f0a46002c02e840507e614f407680c9015e2e2c58a828d0041002e020800080130d1411d8537251a4fc43e98a390026028c04480e712e10016000936900b6011c03b837f01661d840018227076e01c4049924d1046207c3e18847118600140278237007a1ba49db8565035a1a8c95581dd03be04cc95a803702910016001822700024da402d837f249a208440288790a4651b49c7826500ba0b9ca1580668007000c99d8000800700049ed80150006001c000805101660154002833501da5aa492482e900b10016000805526d201d4b64882100922364026823700d222cc0294003808e000600280b1000200240018335001601bc007800d162e007c0dd8df0801b003c005806f00060cd4004801702120032007c00b00de000c00280b1000200240878335162e007c138801b0595002e001833500122d5400540038012000c627800b8016002401a800d800201d40088025001a01449fb889d101e159c002807f00fa1da403c800f03560df430a87c50c4a19540f8803728f219a4a8481310f4a04ac9ee87ce800700140588001001200940068007000601d43198051045e05849f78e8b00863a7403c400380de001c0008009004a0034001801d00a201e41bc939f2d56158c28e804d047a) (ReplayFast.packedGroup 0 0x800327b6001a001c00305da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37816 : (runProg 6 (evenMask 217) (s37816,get4 s37816 0) p37816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h24 h26 h54 h76 h84 h88 h90 h100 h102 h106 h110 h116 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37816 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R Z7064 u110 110),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),(R (R Z4813 u26 26) u90 90),Z7762,(R u79 Z742 79)⟩,⟨Z1808,(R Z5609 u100 100),Z1808,Z1808⟩,⟨(R u116 (R u84 Z2680 84) 116),Z6492,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3726,Z7201,(R (R Z167 u12 12) u20 20)⟩,⟨(R u84 Z999 84),(R (R Z5110 u26 26) u90 90),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2028,Z5828,Z2028,Z2028⟩,⟨Z2961,Z6636,Z2961,Z2961⟩⟩,⟨⟨Z353,(R (R Z3995 u26 26) u90 90),Z7355,Z353⟩,⟨Z1277,(R (R Z5363 u22 22) u100 100),Z1277,Z1277⟩,⟨Z2205,Z6062,Z2205,Z2205⟩,⟨Z3177,Z6811,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z594 76),(R Z4514 u100 100),(R Z7623 u110 110),(R u76 Z594 76)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5496,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6210,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3300 127),Z6925,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3616,Z7113,(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R Z4849 u100 100),(R Z7799 u110 110),(R u15 Z760 15)⟩,⟨Z1836,(R Z5709 u100 100),Z1836,Z1836⟩,⟨(R u113 Z2745 113),Z6538,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R Z7234 u110 110),(R u65 Z226 65)⟩,⟨Z1053,(R Z5149 u100 100),Z1053,Z1053⟩,⟨(R Z2054 u38 38),Z5867,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3018,Z6687,Z3018,Z3018⟩⟩,⟨⟨(R Z400 u88 88),(R Z4272 u22 22),(R Z7394 u110 110),(R Z400 u88 88)⟩,⟨Z1364,(R Z5393 u22 22),Z1364,Z1364⟩,⟨Z2248,Z6103,Z2248,Z2248⟩,⟨(R Z3225 u118 118),Z6833,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u76 Z614 76),Z4634,Z7653,(R u76 Z614 76)⟩,⟨(R Z1551 u90 90),(R (R Z5519 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2510 49),Z6254,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3357,Z6975,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,Z7137,(R u1 Z45 1)⟩,⟨(R u79 Z794 79),Z4879,(R Z7845 u110 110),(R u79 Z794 79)⟩,⟨(R u102 Z1907 102),Z5742,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2837 127),Z6567,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z275,Z3817,Z7257,Z275⟩,⟨Z1119,Z5191,Z1119,Z1119⟩,⟨(R Z2105 u42 42),Z5966,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3068,Z6736,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z446 65),Z4328,Z7452,(R u65 Z446 65)⟩,⟨(R u84 Z1425 84),(R (R Z5419 u26 26) u90 90),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u76 Z2287 76),Z6143,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3251 127),Z6864,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4752 u22 22),Z7677,(R u79 Z658 79)⟩,⟨Z1629,(R (R (R Z5543 u26 26) u90 90) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2534 113),Z6292,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,Z7008,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3689,Z7162,(R u65 Z115 65)⟩,⟨(R u84 Z903 84),Z4903,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1989,(R Z5774 u100 100),Z1989,Z1989⟩,⟨Z2912,Z6603,Z2912,Z2912⟩⟩,⟨⟨Z300,Z3864,(R Z7279 u110 110),Z300⟩,⟨(R Z1179 u88 88),(R (R (R (R Z5330 u22 22) u26 26) u90 90) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2166 106),Z6010,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u116 Z3114 116),(R Z6760 u110 110),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R (R Z4409 u26 26) u90 90),Z7578,(R u106 (R u76 Z498 76) 106)⟩,⟨Z1479,Z5443,Z1479,Z1479⟩,⟨Z2351,Z6182,Z2351,Z2351⟩,⟨(R u63 Z3268 63),Z6895,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z697,(R (R Z4789 u22 22) u100 100),Z7717,Z697⟩,⟨Z1712,(R (R Z5579 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u113 Z2576 113),Z6412,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3501,Z7040,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3582,Z7072,(R u1 Z8 1)⟩,⟨(R u79 Z746 79),(R (R Z4818 u26 26) u90 90),Z7776,(R u79 Z746 79)⟩,⟨(R Z1814 u100 100),Z5639,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R u84 Z2691 84) 116),Z6500,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3733,Z7220,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5114 u26 26) u90 90),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2036,Z5833,Z2036,Z2036⟩,⟨(R (R Z2988 u26 26) u42 42),Z6652,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z366,Z4034,Z7363,Z366⟩,⟨(R Z1285 u90 90),(R Z5369 u22 22),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2218,Z6068,Z2218,Z2218⟩,⟨(R u54 Z3185 54),Z6819,(R u54 Z3185 54),(R u54 Z3185 54)⟩⟩,⟨⟨(R u76 Z601 76),Z4530,Z7634,(R u76 Z601 76)⟩,⟨Z1529,Z5503,Z1529,Z1529⟩,⟨Z2467,Z6215,Z2467,Z2467⟩,⟨Z3320,Z6934,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,Z7119,(R u65 Z32 65)⟩,⟨(R u15 Z767 15),Z4855,Z7807,(R u15 Z767 15)⟩,⟨(R Z1844 u52 52),(R Z5714 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u54 (R Z2775 u22 22) 54),Z6542,(R u54 (R Z2775 u22 22) 54),(R u54 (R Z2775 u22 22) 54)⟩⟩,⟨⟨(R u65 Z237 65),Z3764,Z7241,(R u65 Z237 65)⟩,⟨Z1063,(R Z5156 u100 100),Z1063,Z1063⟩,⟨(R u102 Z2060 102),Z5871,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z3025 63),Z6713,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4292 u22 22),Z7424,(R Z404 u88 88)⟩,⟨Z1382,(R Z5404 u22 22),Z1382,Z1382⟩,⟨(R (R Z2264 u12 12) u42 42),Z6108,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R (R Z3229 u110 110) u118 118),Z6839,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨Z618,Z4678,Z7659,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5528 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),Z6263,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3375,Z6981,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R Z7141 u110 110),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4889,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,Z5747,Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z6575,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3842,(R Z7261 u110 110),(R u102 Z282 102)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5315 u22 22),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u106 Z2110 106),Z5986,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3094,Z6741,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z452 65),Z4362,Z7460,(R u65 Z452 65)⟩,⟨(R u76 Z1430 76),(R (R Z5425 u26 26) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2304,Z6150,Z2304,Z2304⟩,⟨(R u127 Z3255 127),(R Z6870 u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z671,(R Z4758 u100 100),Z7688,Z671⟩,⟨Z1655,(R (R (R Z5548 u26 26) u90 90) u100 100),Z1655,Z1655⟩,⟨(R u113 Z2540 113),Z6312,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3463,Z7015,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3694,Z7176,(R u65 Z127 65)⟩,⟨(R Z938 u20 20),(R Z5080 u22 22),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2004,(R Z5780 u100 100),Z2004,Z2004⟩,⟨(R u49 Z2927 49),Z6611,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3875,(R Z7289 u110 110),(R u15 Z318 15)⟩,⟨(R u24 Z1191 24),(R (R (R Z5336 u22 22) u26 26) u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u106 Z2176 106),(R Z6016 u110 110),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u63 Z3127 63),Z6772,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4413 u26 26) u90 90),Z7592,(R u15 Z529 15)⟩,⟨Z1490,Z5460,Z1490,Z1490⟩,⟨(R (R Z2369 u38 38) u42 42),Z6190,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3272 63),Z6901,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z711,(R Z4795 u22 22),Z7736,Z711⟩,⟨(R Z1736 u42 42),(R (R Z5583 u26 26) u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2609 49),(R Z6436 u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3517,Z7044,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7102,(R u1 Z18 1)⟩,⟨(R u79 Z750 79),(R (R Z4823 u26 26) u90 90),Z7782,(R u79 Z750 79)⟩,⟨Z1820,Z5655,Z1820,Z1820⟩,⟨(R u54 (R u49 Z2705 49) 54),Z6515,(R u54 (R u49 Z2705 49) 54),(R u54 (R u49 Z2705 49) 54)⟩⟩,⟨⟨(R u1 Z199 1),Z3743,Z7226,(R u1 Z199 1)⟩,⟨(R (R u84 Z1017 84) u88 88),Z5136,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2040,Z5854,Z2040,Z2040⟩,⟨Z2992,(R Z6659 u110 110),Z2992,Z2992⟩⟩,⟨⟨(R u24 Z372 24),Z4042,Z7376,(R u24 Z372 24)⟩,⟨Z1343,(R (R Z5374 u22 22) u100 100),Z1343,Z1343⟩,⟨Z2230,Z6079,Z2230,Z2230⟩,⟨(R u54 Z3194 54),Z6823,(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R u76 Z605 76),Z4544,(R Z7639 u110 110),(R u76 Z605 76)⟩,⟨Z1536,Z5507,Z1536,Z1536⟩,⟨Z2479,(R Z6220 u110 110),Z2479,Z2479⟩,⟨Z3325,Z6963,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z7123,(R u1 Z37 1)⟩,⟨(R u79 Z786 79),(R Z4862 u100 100),Z7818,(R u79 Z786 79)⟩,⟨(R Z1894 u38 38),Z5727,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u54 (R (R Z2779 u22 22) u38 38) 54),Z6547,(R u54 (R (R Z2779 u22 22) u38 38) 54),(R u54 (R (R Z2779 u22 22) u38 38) 54)⟩⟩,⟨⟨Z247,Z3771,Z7247,Z247⟩,⟨Z1070,Z5182,Z1070,Z1070⟩,⟨(R u102 Z2070 102),Z5954,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z3049 127),Z6721,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4304 u22 22),(R Z7430 u110 110),(R u1 Z414 1)⟩,⟨Z1392,(R Z5408 u22 22),Z1392,Z1392⟩,⟨(R u106 Z2271 106),Z6130,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u63 Z3235 63),Z6847,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4688,(R Z7663 u110 110),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5532 u26 26) u90 90) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),Z6274,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,Z6991,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,Z7147,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4894,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1963 102),Z5751,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2855,Z6582,Z2855,Z2855⟩⟩,⟨⟨(R u102 Z286 102),Z3848,Z7267,(R u102 Z286 102)⟩,⟨(R u24 Z1135 24),(R Z5322 u22 22),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u106 Z2116 106),Z5992,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u116 Z3099 116),Z6749,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),(R (R Z4378 u26 26) u90 90),(R Z7470 u110 110),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5429 u26 26) u90 90),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2319,(R Z6156 u110 110),Z2319,Z2319⟩,⟨(R u127 Z3259 127),(R Z6880 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z688,Z4764,Z7696,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5563 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u54 (R u49 Z2548 49) 54),Z6330,(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,⟨Z3488,Z7021,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3703,Z7181,Z139⟩,⟨(R u84 Z948 84),Z5098,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2010,(R Z5785 u100 100),Z2010,Z2010⟩,⟨(R u113 Z2943 113),Z6625,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3883,Z7333,(R u79 Z334 79)⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),(R Z5341 u22 22),(R u24 (R (R Z1205 u20 20) u22 22) 24),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6031,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u127 Z3152 127),Z6782,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4418 u26 26) u90 90),Z7600,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1496,(R Z5465 u100 100),Z1496,Z1496⟩,⟨(R (R Z2374 u38 38) u42 42),Z6198,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3292 127),Z6908,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4799 u26 26) u90 90),Z7747,(R Z720 u110 110)⟩,⟨Z1765,Z5587,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6448,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3525,Z7048,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,Z7109,(R u65 Z23 65)⟩,⟨(R u79 Z754 79),(R Z4828 u100 100),Z7790,(R u79 Z754 79)⟩,⟨Z1827,Z5662,Z1827,Z1827⟩,⟨(R u113 Z2738 113),Z6532,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3749,Z7230,(R u1 Z211 1)⟩,⟨(R Z1046 u22 22),Z5143,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2050,Z5862,Z2050,Z2050⟩,⟨(R u106 Z3003 106),(R Z6674 u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z383,(R (R (R Z4258 u22 22) u26 26) u90 90),Z7382,Z383⟩,⟨Z1350,(R (R Z5379 u22 22) u100 100),Z1350,Z1350⟩,⟨Z2240,(R Z6088 u110 110),Z2240,Z2240⟩,⟨Z3200,Z6829,Z3200,Z3200⟩⟩,⟨⟨(R u76 Z610 76),(R Z4576 u100 100),Z7647,(R u76 Z610 76)⟩,⟨Z1546,(R (R (R Z5511 u26 26) u90 90) u100 100),Z1546,Z1546⟩,⟨(R Z2503 u110 110),Z6234,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3351,Z6971,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,Z7130,(R u1 Z41 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4866 u100 100),Z7826,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1900 102),Z5731,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2815 63),(R Z6554 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3811,Z7251,(R (R Z270 u22 22) u38 38)⟩,⟨Z1075,Z5187,Z1075,Z1075⟩,⟨(R Z2081 u100 100),Z5960,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z3057 127),Z6726,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4316 u26 26) u90 90),Z7446,(R u65 Z434 65)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),(R Z5415 u22 22),(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,⟨(R u76 Z2278 76),Z6136,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3247 63),Z6858,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4710,(R Z7669 u110 110),(R u79 Z647 79)⟩,⟨(R u24 Z1617 24),(R (R Z5538 u26 26) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2530 113),(R Z6279 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,Z7002,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3683,Z7153,Z88⟩,⟨(R (R Z887 u20 20) u22 22),Z4899,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5764 u100 100),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u54 (R u24 Z2875 24) 54),(R Z6588 u110 110),(R u54 (R u24 Z2875 24) 54),(R u54 (R u24 Z2875 24) 54)⟩⟩,⟨⟨(R u102 Z291 102),Z3860,Z7273,(R u102 Z291 102)⟩,⟨Z1171,(R Z5326 u22 22),Z1171,Z1171⟩,⟨Z2128,Z6000,Z2128,Z2128⟩,⟨(R u116 Z3108 116),Z6754,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4400 u26 26) u90 90),Z7567,(R u76 Z486 76)⟩,⟨Z1468,Z5439,Z1468,Z1468⟩,⟨(R Z2343 u110 110),Z6170,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3264,Z6891,Z3264,Z3264⟩⟩,⟨⟨Z692,(R Z4784 u22 22),Z7707,Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5574 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6336 u110 110),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3495,Z7030,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3719,Z7187,(R Z163 u12 12)⟩,⟨(R u84 Z952 84),(R (R Z5104 u26 26) u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2019,Z5823,Z2019,Z2019⟩,⟨(R u113 Z2953 113),Z6631,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3988 u22 22),(R Z7339 u110 110),(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),(R Z5348 u22 22),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6038,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3163 127),Z6806,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4458,Z7612,(R u79 Z555 79)⟩,⟨Z1503,(R Z5471 u100 100),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6203,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3296 127),Z6912,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4807,Z7753,(R u15 Z727 15)⟩,⟨Z1787,Z5604,Z1787,Z1787⟩,⟨(R u113 Z2634 113),Z6463,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,Z7057,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,Z7067,(R u1 Z4 1)⟩,⟨(R u79 Z743 79),(R (R Z4814 u26 26) u90 90),(R Z7765 u110 110),(R u79 Z743 79)⟩,⟨Z1809,(R Z5613 u100 100),Z1809,Z1809⟩,⟨(R u116 (R u84 Z2682 84) 116),Z6494,(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩⟩,⟨⟨(R u76 Z172 76),Z3727,Z7216,(R u76 Z172 76)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5111 u26 26) u90 90),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2029,Z5829,Z2029,Z2029⟩,⟨Z2965,(R Z6639 u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z3996 u26 26) u90 90),Z7357,(R u24 Z356 24)⟩,⟨Z1280,(R Z5365 u22 22),Z1280,Z1280⟩,⟨Z2212,Z6063,Z2212,Z2212⟩,⟨(R u54 Z3182 54),Z6813,(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4516 u100 100),Z7626,(R u76 Z595 76)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5497,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6211,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z6926,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,(R Z7114 u110 110),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),Z4851,Z7802,(R u15 Z761 15)⟩,⟨(R Z1839 u52 52),(R Z5711 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2750 u118 118),Z6539,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,Z7237,(R u65 Z227 65)⟩,⟨Z1057,(R Z5151 u100 100),Z1057,Z1057⟩,⟨(R Z2056 u38 38),Z5868,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u63 Z3019 63),Z6688,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z401,(R (R Z4274 u22 22) u100 100),Z7416,Z401⟩,⟨Z1366,(R Z5394 u22 22),Z1366,Z1366⟩,⟨Z2250,Z6104,Z2250,Z2250⟩,⟨(R Z3226 u110 110),Z6834,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u76 Z615 76),Z4636,Z7654,(R u76 Z615 76)⟩,⟨(R Z1552 u90 90),(R (R Z5520 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2511 49),Z6255,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3359,Z6976,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,Z7138,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4880,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,Z5743,Z1911,Z1911⟩,⟨(R u127 Z2840 127),Z6568,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z276,Z3823,Z7258,Z276⟩,⟨(R Z1123 u88 88),Z5192,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2107 u42 42),Z5968,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3071,Z6737,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),(R Z4332 u100 100),Z7454,(R u65 Z447 65)⟩,⟨(R u76 Z1426 76),(R (R Z5420 u26 26) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2295,Z6144,Z2295,Z2295⟩,⟨(R u127 Z3252 127),(R Z6865 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4754 u26 26) u90 90),(R Z7678 u110 110),(R u79 Z659 79)⟩,⟨Z1648,(R (R (R Z5545 u26 26) u90 90) u100 100),Z1648,Z1648⟩,⟨(R u113 Z2535 113),Z6306,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3456,Z7010,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,(R Z7163 u110 110),(R u65 Z116 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5074 u22 22) u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2001,(R Z5775 u100 100),Z2001,Z2001⟩,⟨(R u49 Z2917 49),Z6607,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3866,Z7282,(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R (R (R Z5332 u22 22) u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2170 106),Z6011,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u116 Z3115 116),Z6763,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R (R Z4410 u26 26) u90 90),Z7581,(R u106 (R u76 Z500 76) 106)⟩,⟨Z1480,Z5452,Z1480,Z1480⟩,⟨Z2352,Z6184,Z2352,Z2352⟩,⟨(R u63 Z3269 63),Z6896,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z702,(R Z4791 u22 22),(R Z7723 u110 110),Z702⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5580 u26 26) u90 90),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2577 113),Z6416,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3503,Z7041,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3585,Z7075,(R u1 Z9 1)⟩,⟨(R u79 Z747 79),(R (R Z4820 u26 26) u90 90),Z7777,(R u79 Z747 79)⟩,⟨(R Z1815 u100 100),Z5640,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6503,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3735,Z7221,(R u84 (R u76 Z184 76) 84)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5116,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2037,Z5834,Z2037,Z2037⟩,⟨(R (R Z2989 u26 26) u42 42),Z6654,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u24 Z367 24),Z4036,Z7365,(R u24 Z367 24)⟩,⟨(R Z1286 u90 90),(R Z5370 u22 22),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2223,Z6071,Z2223,Z2223⟩,⟨(R u54 Z3186 54),Z6820,(R u54 Z3186 54),(R u54 Z3186 54)⟩⟩,⟨⟨(R u76 Z602 76),Z4532,Z7635,(R u76 Z602 76)⟩,⟨Z1530,Z5504,Z1530,Z1530⟩,⟨Z2476,Z6216,Z2476,Z2476⟩,⟨Z3321,Z6939,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z7120,(R u65 Z34 65)⟩,⟨(R u15 Z768 15),Z4857,(R Z7808 u110 110),(R u15 Z768 15)⟩,⟨Z1871,(R Z5715 u100 100),Z1871,Z1871⟩,⟨(R u54 (R (R Z2776 u22 22) u38 38) 54),Z6543,(R u54 (R (R Z2776 u22 22) u38 38) 54),(R u54 (R (R Z2776 u22 22) u38 38) 54)⟩⟩,⟨⟨(R u65 Z238 65),Z3765,Z7242,(R u65 Z238 65)⟩,⟨Z1064,Z5168,Z1064,Z1064⟩,⟨Z2064,Z5872,Z2064,Z2064⟩,⟨(R u63 Z3036 63),Z6714,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4298 u22 22),Z7426,(R Z405 u88 88)⟩,⟨Z1388,(R Z5405 u22 22),Z1388,Z1388⟩,⟨(R (R Z2265 u12 12) u42 42),Z6112,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R u63 Z3232 63),Z6841,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4680,Z7660,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5529 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z6270,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3376,Z6985,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,Z7144,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4890,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1951 102),Z5748,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2849 127),Z6576,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z283 102),Z3843,Z7264,(R u102 Z283 102)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5316 u22 22),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u106 Z2112 106),Z5988,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3095 u52 52),Z6742,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z455,Z4364,Z7461,Z455⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5426 u26 26) u90 90),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2315,Z6151,Z2315,Z2315⟩,⟨(R u127 Z3256 127),Z6873,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z680,Z4760,Z7690,Z680⟩,⟨(R Z1656 u88 88),(R (R (R Z5549 u26 26) u90 90) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2541,Z6315,Z2541,Z2541⟩,⟨Z3465,Z7016,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,Z7177,(R u65 Z128 65)⟩,⟨(R Z939 u20 20),(R Z5087 u22 22),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2006,(R Z5782 u100 100),Z2006,Z2006⟩,⟨(R u49 Z2932 49),Z6612,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3880,Z7325,(R u15 Z320 15)⟩,⟨(R u24 Z1192 24),(R (R (R Z5337 u22 22) u26 26) u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u106 Z2177 106),Z6026,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u63 Z3128 63),Z6774,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4414 u26 26) u90 90),(R Z7593 u110 110),(R u15 Z531 15)⟩,⟨Z1491,Z5461,Z1491,Z1491⟩,⟨(R (R Z2370 u38 38) u42 42),Z6194,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3273 63),Z6904,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z714,(R Z4796 u22 22),Z7741,Z714⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5584 u26 26) u90 90),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2610 49),Z6445,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3519,Z7045,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,Z7106,(R u65 Z19 65)⟩,⟨(R u79 Z751 79),(R (R Z4824 u26 26) u90 90),(R Z7783 u110 110),(R u79 Z751 79)⟩,⟨Z1822,Z5657,Z1822,Z1822⟩,⟨(R u54 (R u49 Z2706 49) 54),(R Z6518 u110 110),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩⟩,⟨⟨(R u1 Z200 1),Z3745,Z7227,(R u1 Z200 1)⟩,⟨Z1023,(R Z5138 u100 100),Z1023,Z1023⟩,⟨Z2047,Z5856,Z2047,Z2047⟩,⟨(R u106 Z2994 106),(R Z6660 u110 110),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u24 Z373 24),Z4044,Z7377,(R u24 Z373 24)⟩,⟨Z1344,(R (R Z5376 u22 22) u100 100),Z1344,Z1344⟩,⟨Z2236,Z6082,Z2236,Z2236⟩,⟨(R u54 Z3195 54),Z6824,(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨(R u76 Z606 76),Z4548,Z7642,(R u76 Z606 76)⟩,⟨Z1540,Z5508,Z1540,Z1540⟩,⟨Z2498,Z6230,Z2498,Z2498⟩,⟨Z3326,Z6964,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R Z7124 u110 110),(R u1 Z38 1)⟩,⟨(R u79 Z787 79),(R Z4863 u100 100),(R Z7819 u110 110),(R u79 Z787 79)⟩,⟨(R Z1896 u38 38),Z5728,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,Z6548,Z2806,Z2806⟩⟩,⟨⟨Z249,Z3773,Z7248,Z249⟩,⟨Z1071,Z5183,Z1071,Z1071⟩,⟨(R u102 Z2071 102),Z5955,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z3050 127),Z6722,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4306 u22 22),Z7433,(R u1 Z415 1)⟩,⟨Z1393,(R Z5412 u22 22),Z1393,Z1393⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6131,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u63 Z3238 63),Z6849,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4694,Z7666,(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5534 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),Z6275,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,Z6994,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R Z7148 u110 110),(R u65 Z70 65)⟩,⟨Z864,Z4896,Z864,Z864⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5752,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨Z2859,Z6583,Z2859,Z2859⟩⟩,⟨⟨(R u102 Z288 102),Z3849,(R Z7268 u110 110),(R u102 Z288 102)⟩,⟨(R u24 Z1136 24),(R Z5323 u22 22),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u106 Z2119 106),Z5995,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3100,Z6751,Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R (R Z4380 u26 26) u90 90),Z7473,(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1447,(R (R Z5430 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2339,Z6166,Z2339,Z2339⟩,⟨(R u127 Z3260 127),Z6884,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z689,Z4765,Z7698,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5564 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z6332,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3489,(R Z7023 u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3704,Z7182,Z141⟩,⟨(R u84 Z949 84),Z5100,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2013,(R Z5786 u100 100),Z2013,Z2013⟩,⟨(R u113 Z2946 113),Z6627,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3885,Z7335,(R u79 Z335 79)⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),(R (R Z5342 u22 22) u100 100),(R u24 (R (R Z1208 u20 20) u22 22) 24),(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨(R (R u106 Z2184 106) u110 110),Z6034,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u127 Z3153 127),Z6786,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4420 u26 26) u90 90),Z7604,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1497,(R Z5467 u100 100),Z1497,Z1497⟩,⟨Z2401,Z6199,Z2401,Z2401⟩,⟨(R u127 Z3293 127),Z6909,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z721 u110 110),Z4800,Z7748,(R Z721 u110 110)⟩,⟨Z1770,(R Z5598 u100 100),Z1770,Z1770⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6454,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3546,(R Z7049 u110 110),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z7110,(R u65 Z24 65)⟩,⟨(R u79 Z755 79),Z4832,(R Z7793 u110 110),(R u79 Z755 79)⟩,⟨Z1829,Z5698,Z1829,Z1829⟩,⟨(R u113 Z2739 113),Z6534,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,Z7231,(R u1 Z213 1)⟩,⟨(R Z1048 u22 22),Z5144,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2051 u38 38),Z5863,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u106 Z3005 106),(R Z6675 u110 110),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z390,(R (R (R Z4259 u22 22) u26 26) u90 90),(R Z7384 u110 110),Z390⟩,⟨Z1351,(R (R Z5380 u22 22) u100 100),Z1351,Z1351⟩,⟨Z2241,Z6099,Z2241,Z2241⟩,⟨Z3210,Z6830,Z3210,Z3210⟩⟩,⟨⟨(R u76 Z611 76),(R Z4578 u100 100),(R Z7648 u110 110),(R u76 Z611 76)⟩,⟨(R Z1547 u90 90),(R (R Z5515 u26 26) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2504 u110 110),Z6242,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3352,Z6972,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,Z7131,(R u1 Z42 1)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4867 u100 100),(R Z7829 u110 110),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1901 102),Z5739,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2824 63),(R Z6555 u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3813,Z7252,(R (R Z271 u22 22) u38 38)⟩,⟨Z1107,Z5188,Z1107,Z1107⟩,⟨Z2083,Z5962,Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z6727 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4320,Z7447,(R u65 Z437 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5416 u22 22),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u106 Z2280 106),Z6137,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u127 Z3248 127),(R Z6859 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4714,Z7672,(R u79 Z648 79)⟩,⟨(R u24 Z1620 24),(R (R Z5539 u26 26) u90 90),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 Z2531 113),(R Z6280 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,Z7003,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R Z7154 u110 110),(R u1 Z91 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4900,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z5765 u100 100),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u116 Z2891 116),Z6598,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u102 Z292 102),Z3861,(R Z7274 u110 110),(R u102 Z292 102)⟩,⟨Z1174,(R (R (R Z5327 u22 22) u26 26) u90 90),Z1174,Z1174⟩,⟨Z2135,Z6004,Z2135,Z2135⟩,⟨Z3109,Z6755,Z3109,Z3109⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R (R Z4404 u26 26) u90 90),Z7568,(R u106 (R u76 Z489 76) 106)⟩,⟨Z1470,Z5440,Z1470,Z1470⟩,⟨(R Z2344 u110 110),Z6172,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3265 63),Z6892,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z693,(R (R (R Z4785 u22 22) u26 26) u90 90),Z7712,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5576 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6348,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3496,(R Z7033 u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3721,Z7192,(R Z164 u20 20)⟩,⟨(R u84 Z953 84),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2024,Z5824,Z2024,Z2024⟩,⟨(R u113 Z2955 113),Z6633,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3992,Z7346,(R u79 Z344 79)⟩,⟨(R Z1260 u26 26),(R Z5349 u22 22),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6039,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u127 Z3164 127),Z6807,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4462,Z7613,(R u79 Z556 79)⟩,⟨Z1504,Z5484,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6204,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3297 127),(R Z6913 u110 110),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4809,Z7754,(R u15 Z734 15)⟩,⟨Z1788,Z5605,Z1788,Z1788⟩,⟨(R u113 Z2635 113),Z6474,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3555,Z7060,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z7070,(R u1 Z5 1)⟩,⟨(R u79 Z744 79),(R (R Z4815 u26 26) u90 90),Z7771,(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),(R Z5616 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 (R u84 Z2686 84) 116),Z6495,(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩⟩,⟨⟨(R u84 Z173 84),Z3729,Z7217,(R u84 Z173 84)⟩,⟨(R u84 Z1004 84),(R (R Z5112 u26 26) u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2030,Z5831,Z2030,Z2030⟩,⟨(R Z2986 u42 42),(R Z6640 u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u24 Z359 24),Z4008,(R Z7358 u110 110),(R u24 Z359 24)⟩,⟨(R Z1282 u90 90),(R Z5367 u22 22),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2214,Z6064,Z2214,Z2214⟩,⟨Z3183,Z6817,Z3183,Z3183⟩⟩,⟨⟨(R u76 Z599 76),Z4522,(R Z7629 u110 110),(R u76 Z599 76)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5499,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2454,Z6212,Z2454,Z2454⟩,⟨Z3318,(R Z6928 u110 110),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,Z7117,(R u65 Z30 65)⟩,⟨(R u15 Z762 15),Z4853,Z7803,(R u15 Z762 15)⟩,⟨(R Z1842 u52 52),(R Z5712 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u54 Z2764 54),Z6540,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,Z7238,(R u65 Z232 65)⟩,⟨Z1058,(R Z5152 u100 100),Z1058,Z1058⟩,⟨(R u102 Z2058 102),Z5869,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 Z3023 63),(R Z6699 u110 110),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4276 u22 22) u100 100),Z7422,(R Z402 u88 88)⟩,⟨Z1371,(R Z5395 u22 22),Z1371,Z1371⟩,⟨Z2259,Z6106,Z2259,Z2259⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z6835 u110 110),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u76 Z616 76),Z4638,Z7655,(R u76 Z616 76)⟩,⟨Z1553,(R (R Z5521 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u49 Z2513 49),Z6256,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3372,Z6977,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,Z7139,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4881,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,Z5745,Z1913,Z1913⟩,⟨(R u127 Z2841 127),Z6571,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z277 102),Z3830,Z7259,(R u102 Z277 102)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R (R Z5313 u22 22) u26 26) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2108 u42 42),Z5972,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3087,Z6738,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z449 65),Z4356,Z7456,(R u65 Z449 65)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R (R Z5421 u26 26) u90 90) u100 100),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2300,Z6147,Z2300,Z2300⟩,⟨(R u127 Z3253 127),Z6868,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4755,Z7681,(R u79 Z660 79)⟩,⟨(R Z1653 u88 88),(R (R (R Z5546 u26 26) u90 90) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2537 113),Z6310,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3458,Z7011,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,Z7166,(R u65 Z118 65)⟩,⟨Z917,(R Z5077 u22 22),Z917,Z917⟩,⟨Z2002,(R Z5778 u100 100),Z2002,Z2002⟩,⟨(R u49 Z2920 49),Z6608,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3868,(R Z7283 u110 110),(R u15 Z309 15)⟩,⟨Z1181,(R (R (R Z5334 u22 22) u26 26) u90 90),Z1181,Z1181⟩,⟨(R u106 Z2171 106),Z6012,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u116 Z3117 116),Z6767,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4411 u26 26) u90 90),Z7587,(R u106 Z503 106)⟩,⟨Z1481,(R Z5454 u100 100),Z1481,Z1481⟩,⟨Z2358,Z6186,Z2358,Z2358⟩,⟨(R u63 Z3270 63),(R Z6897 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z705,(R Z4793 u22 22),Z7733,Z705⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5581 u26 26) u90 90),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2594,Z6428,Z2594,Z2594⟩,⟨Z3505,Z7042,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3586,Z7077,(R u1 Z12 1)⟩,⟨(R u79 Z748 79),(R (R Z4821 u26 26) u90 90),(R Z7778 u110 110),(R u79 Z748 79)⟩,⟨Z1817,Z5647,Z1817,Z1817⟩,⟨Z2700,Z6512,Z2700,Z2700⟩⟩,⟨⟨Z194,Z3739,Z7222,Z194⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5117 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2038,Z5835,Z2038,Z2038⟩,⟨(R (R Z2990 u26 26) u42 42),Z6655,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u24 Z369 24),Z4038,Z7369,(R u24 Z369 24)⟩,⟨Z1287,(R Z5371 u22 22),Z1287,Z1287⟩,⟨Z2224,Z6075,Z2224,Z2224⟩,⟨Z3189,Z6821,Z3189,Z3189⟩⟩,⟨⟨(R u76 Z603 76),Z4538,Z7636,(R u76 Z603 76)⟩,⟨Z1534,Z5505,Z1534,Z1534⟩,⟨Z2477,(R Z6218 u110 110),Z2477,Z2477⟩,⟨Z3323,Z6945,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z7121,Z35⟩,⟨(R Z784 u12 12),Z4858,Z7811,(R Z784 u12 12)⟩,⟨(R Z1892 u38 38),(R Z5716 u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u54 (R (R Z2777 u22 22) u38 38) 54),Z6544,(R u54 (R (R Z2777 u22 22) u38 38) 54),(R u54 (R (R Z2777 u22 22) u38 38) 54)⟩⟩,⟨⟨(R u65 Z239 65),Z3767,Z7243,(R u65 Z239 65)⟩,⟨Z1065,Z5171,Z1065,Z1065⟩,⟨Z2065,Z5915,Z2065,Z2065⟩,⟨(R u63 Z3037 63),Z6719,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,(R Z4300 u22 22),Z7427,Z406⟩,⟨Z1389,(R Z5406 u22 22),Z1389,Z1389⟩,⟨(R (R Z2266 u12 12) u42 42),Z6120,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u63 Z3233 63),Z6843,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4682,Z7661,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5530 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),Z6271,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,Z6987,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,Z7145,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4891,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1954 102),Z5749,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z2850 127),Z6579,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z284,Z3845,Z7265,Z284⟩,⟨Z1129,(R (R Z5317 u22 22) u100 100),Z1129,Z1129⟩,⟨(R u106 Z2113 106),Z5990,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3096 u52 52),(R Z6744 u110 110),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z459,(R (R Z4372 u26 26) u90 90),Z7468,Z459⟩,⟨(R u84 Z1438 84),(R (R Z5427 u26 26) u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2317,Z6152,Z2317,Z2317⟩,⟨(R u127 Z3257 127),(R Z6874 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z681,Z4762,Z7692,Z681⟩,⟨(R Z1657 u88 88),(R (R (R Z5550 u26 26) u90 90) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u54 (R u49 Z2546 49) 54),Z6316,(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,⟨Z3467,Z7017,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,Z7178,(R u65 Z129 65)⟩,⟨(R Z940 u20 20),(R (R Z5088 u26 26) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2007,(R Z5783 u100 100),Z2007,Z2007⟩,⟨Z2935,(R Z6615 u110 110),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z328 79),Z3881,Z7331,(R u79 Z328 79)⟩,⟨(R u24 Z1202 24),(R (R (R Z5338 u22 22) u26 26) u90 90),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 Z2178 106),Z6027,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 Z3140 63),(R Z6775 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4415 u26 26) u90 90),Z7596,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1494,Z5462,Z1494,Z1494⟩,⟨(R Z2372 u38 38),Z6195,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3274 63),Z6905,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z718,(R Z4797 u22 22),Z7743,Z718⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5585 u26 26) u90 90),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6446,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3521,Z7046,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z7107,(R u65 Z20 65)⟩,⟨(R u79 Z752 79),(R (R Z4825 u26 26) u90 90),Z7786,(R u79 Z752 79)⟩,⟨Z1823,Z5659,Z1823,Z1823⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z6519 u110 110),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩⟩,⟨⟨(R u1 Z201 1),Z3746,Z7228,(R u1 Z201 1)⟩,⟨Z1043,Z5140,Z1043,Z1043⟩,⟨Z2048,Z5857,Z2048,Z2048⟩,⟨(R u106 Z2997 106),Z6671,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z375,(R (R Z4136 u26 26) u90 90),Z7378,Z375⟩,⟨Z1345,(R (R Z5377 u22 22) u100 100),Z1345,Z1345⟩,⟨Z2237,Z6083,Z2237,Z2237⟩,⟨Z3196,(R Z6825 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u76 Z607 76),(R Z4568 u100 100),Z7643,(R u76 Z607 76)⟩,⟨Z1541,(R (R Z5509 u26 26) u90 90),Z1541,Z1541⟩,⟨(R Z2501 u110 110),Z6231,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3327,(R Z6967 u110 110),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,Z7127,(R u1 Z39 1)⟩,⟨(R u79 Z788 79),(R Z4864 u100 100),Z7822,(R u79 Z788 79)⟩,⟨Z1897,Z5729,Z1897,Z1897⟩,⟨(R u63 Z2811 63),Z6551,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z258,Z3774,Z7249,Z258⟩,⟨Z1072,Z5184,Z1072,Z1072⟩,⟨(R u102 Z2072 102),Z5956,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z3051 127),Z6724,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4308 u22 22),Z7434,(R u1 Z424 1)⟩,⟨Z1394,(R Z5413 u22 22),Z1394,Z1394⟩,⟨Z2274,Z6132,Z2274,Z2274⟩,⟨(R u63 Z3239 63),Z6851,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4696,Z7667,(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5536 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),Z6276,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3413,Z6996,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,Z7151,(R u65 Z71 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4897,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z5762 u100 100),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u54 (R u24 Z2863 24) 54),Z6584,(R u54 (R u24 Z2863 24) 54),(R u54 (R u24 Z2863 24) 54)⟩⟩,⟨⟨(R u102 Z289 102),Z3854,Z7271,(R u102 Z289 102)⟩,⟨Z1167,(R Z5324 u22 22),Z1167,Z1167⟩,⟨Z2121,Z5996,Z2121,Z2121⟩,⟨(R u116 Z3105 116),Z6752,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R (R Z4384 u26 26) u90 90) u100 100),(R Z7479 u110 110),(R (R Z484 u26 26) u42 42)⟩,⟨Z1452,Z5431,Z1452,Z1452⟩,⟨Z2341,Z6167,Z2341,Z2341⟩,⟨(R u127 Z3261 127),Z6889,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z690,Z4766,Z7700,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5565 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6334 u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3491,Z7026,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z154,Z3706,Z7183,Z154⟩,⟨(R u84 Z950 84),(R (R Z5102 u26 26) u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2015,(R Z5787 u100 100),Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z6628,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,Z7336,(R u79 Z340 79)⟩,⟨Z1235,(R Z5344 u22 22),Z1235,Z1235⟩,⟨(R (R u106 Z2185 106) u110 110),Z6035,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u127 Z3154 127),Z6788,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4426,(R Z7608 u110 110),(R u79 Z550 79)⟩,⟨Z1499,(R Z5469 u100 100),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6200,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3294 127),Z6910,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z722 u110 110),Z4802,Z7749,(R Z722 u110 110)⟩,⟨Z1771,Z5600,Z1771,Z1771⟩,⟨(R u113 Z2632 113),Z6456,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3547,Z7052,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,Z7111,(R u65 Z25 65)⟩,⟨(R u79 Z757 79),Z4835,Z7797,(R u79 Z757 79)⟩,⟨Z1831,Z5704,Z1831,Z1831⟩,⟨(R u113 Z2743 113),Z6535,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,Z7232,(R u65 Z221 65)⟩,⟨Z1051,Z5146,Z1051,Z1051⟩,⟨(R Z2052 u38 38),Z5864,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u106 Z3008 106),(R Z6676 u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z392,(R (R (R Z4260 u22 22) u26 26) u90 90),(R Z7388 u110 110),Z392⟩,⟨Z1355,(R (R Z5381 u22 22) u100 100),Z1355,Z1355⟩,⟨Z2242,Z6100,Z2242,Z2242⟩,⟨Z3216,Z6831,Z3216,Z3216⟩⟩,⟨⟨(R u76 Z612 76),(R Z4582 u100 100),Z7651,(R u76 Z612 76)⟩,⟨(R Z1548 u90 90),(R (R Z5517 u26 26) u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2505,Z6246,Z2505,Z2505⟩,⟨Z3353,Z6973,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R Z7133 u110 110),(R u1 Z43 1)⟩,⟨(R u79 Z792 79),Z4877,Z7836,(R u79 Z792 79)⟩,⟨(R u102 Z1905 102),Z5740,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2826 63),(R Z6556 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3814,(R Z7253 u110 110),(R (R Z272 u22 22) u38 38)⟩,⟨Z1108,Z5189,Z1108,Z1108⟩,⟨Z2102,Z5963,Z2102,Z2102⟩,⟨(R u127 Z3062 127),Z6730,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4324,Z7448,(R u65 Z440 65)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R Z5417 u22 22),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6139,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u127 Z3249 127),Z6862,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4716,Z7673,(R u79 Z656 79)⟩,⟨(R u24 Z1623 24),(R (R Z5540 u26 26) u90 90),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2532 113),Z6290,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3420,Z7004,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,Z7157,(R u1 Z92 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4901,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1977,(R Z5766 u100 100),Z1977,Z1977⟩,⟨(R u116 Z2902 116),Z6599,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u102 Z293 102),Z3862,Z7277,(R u102 Z293 102)⟩,⟨(R Z1176 u88 88),(R (R (R Z5328 u22 22) u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2164 106),Z6007,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u116 Z3111 116),Z6757,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4406 u26 26) u90 90),Z7571,(R u106 Z492 106)⟩,⟨Z1471,Z5441,Z1471,Z1471⟩,⟨(R Z2345 u110 110),Z6174,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3266 63),Z6893,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z694,(R Z4786 u22 22),Z7713,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5577 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6410,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3498,Z7037,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3722,Z7194,(R (R Z165 u12 12) u20 20)⟩,⟨Z969,(R (R Z5107 u26 26) u90 90),Z969,Z969⟩,⟨Z2025,Z5825,Z2025,Z2025⟩,⟨(R u113 Z2956 113),Z6634,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z3993 u26 26) u90 90),Z7353,(R u79 Z346 79)⟩,⟨Z1273,(R Z5350 u22 22),Z1273,Z1273⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨(R u127 Z3165 127),Z6808,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4496,(R Z7614 u110 110),(R u79 Z557 79)⟩,⟨Z1510,Z5486,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6206,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3298 127),Z6916,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4811,(R Z7755 u110 110),(R u15 Z735 15)⟩,⟨Z1789,Z5606,Z1789,Z1789⟩,⟨(R u113 Z2636 113),Z6476,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3559,Z7061,Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3581,Z7071,(R u1 Z6 1)⟩,⟨(R u79 Z745 79),(R (R (R Z4816 u26 26) u90 90) u100 100),Z7775,(R u79 Z745 79)⟩,⟨(R Z1813 u100 100),Z5628,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 (R u84 Z2688 84) 116),Z6499,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3732,Z7219,(R u84 (R u76 Z175 76) 84)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5113 u26 26) u90 90),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2035,Z5832,Z2035,Z2035⟩,⟨(R Z2987 u26 26),Z6651,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u24 Z365 24),Z4018,Z7361,(R u24 Z365 24)⟩,⟨(R Z1283 u90 90),(R Z5368 u22 22),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2217,Z6067,Z2217,Z2217⟩,⟨Z3184,Z6818,Z3184,Z3184⟩⟩,⟨⟨(R u76 Z600 76),Z4524,Z7633,(R u76 Z600 76)⟩,⟨Z1528,Z5501,Z1528,Z1528⟩,⟨Z2465,Z6214,Z2465,Z2465⟩,⟨Z3319,Z6931,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7118,(R u65 Z31 65)⟩,⟨(R u15 Z766 15),Z4854,(R Z7804 u110 110),(R u15 Z766 15)⟩,⟨(R Z1843 u52 52),(R Z5713 u100 100),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u54 (R Z2774 u38 38) 54),Z6541,(R u54 (R Z2774 u38 38) 54),(R u54 (R Z2774 u38 38) 54)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,Z7239,(R u65 Z233 65)⟩,⟨Z1059,(R Z5153 u100 100),Z1059,Z1059⟩,⟨(R u102 Z2059 102),Z5870,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z3024 63),(R Z6700 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4282 u22 22),Z7423,(R Z403 u88 88)⟩,⟨Z1381,(R Z5403 u22 22),Z1381,Z1381⟩,⟨(R Z2263 u42 42),Z6107,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R (R Z3228 u110 110) u118 118),Z6838,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u76 Z617 76),Z4642,(R Z7656 u110 110),(R u76 Z617 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5522 u26 26) u90 90) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),Z6260,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3373,(R Z6978 u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3658,Z7140,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4882,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1917,Z5746,Z1917,Z1917⟩,⟨(R u127 Z2846 127),Z6572,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z281,Z3835,Z7260,Z281⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5314 u22 22),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2109,Z5984,Z2109,Z2109⟩,⟨(R Z3092 u52 52),Z6740,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u65 Z450 65),Z4360,(R Z7457 u110 110),(R u65 Z450 65)⟩,⟨(R u84 Z1429 84),(R (R Z5423 u26 26) u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2303,Z6148,Z2303,Z2303⟩,⟨(R u127 Z3254 127),Z6869,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,Z4757,(R Z7684 u110 110),Z669⟩,⟨(R Z1654 u88 88),(R (R (R Z5547 u26 26) u90 90) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2538 113),Z6311,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3460,(R Z7012 u110 110),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3692,(R Z7169 u110 110),(R u65 Z126 65)⟩,⟨Z937,(R (R Z5078 u22 22) u100 100),Z937,Z937⟩,⟨Z2003,(R Z5779 u100 100),Z2003,Z2003⟩,⟨(R u49 Z2921 49),Z6610,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3874,Z7286,(R u15 Z315 15)⟩,⟨(R u24 Z1190 24),(R (R (R Z5335 u22 22) u26 26) u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u106 Z2172 106),(R Z6015 u110 110),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3120,Z6768,Z3120,Z3120⟩⟩,⟨⟨Z512,(R (R Z4412 u26 26) u90 90),Z7590,Z512⟩,⟨Z1482,Z5458,Z1482,Z1482⟩,⟨Z2364,Z6188,Z2364,Z2364⟩,⟨(R u63 Z3271 63),Z6900,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z708,(R Z4794 u22 22),Z7734,Z708⟩,⟨(R Z1735 u38 38),(R (R Z5582 u26 26) u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2607 49),Z6430,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3506,Z7043,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,Z7081,(R u1 Z15 1)⟩,⟨(R u79 Z749 79),(R (R Z4822 u26 26) u90 90),Z7781,(R u79 Z749 79)⟩,⟨Z1819,Z5649,Z1819,Z1819⟩,⟨(R u54 (R u49 Z2701 49) 54),Z6514,(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩⟩,⟨⟨(R u1 Z195 1),Z3742,(R Z7223 u110 110),(R u1 Z195 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5134,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2039,Z5853,Z2039,Z2039⟩,⟨(R (R Z2991 u26 26) u42 42),Z6656,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u24 Z370 24),Z4040,(R Z7373 u110 110),(R u24 Z370 24)⟩,⟨Z1341,(R Z5372 u22 22),Z1341,Z1341⟩,⟨Z2229,Z6077,Z2229,Z2229⟩,⟨(R u54 Z3191 54),Z6822,(R u54 Z3191 54),(R u54 Z3191 54)⟩⟩,⟨⟨(R u76 Z604 76),Z4540,Z7638,(R u76 Z604 76)⟩,⟨Z1535,Z5506,Z1535,Z1535⟩,⟨Z2478,(R Z6219 u110 110),Z2478,Z2478⟩,⟨Z3324,Z6961,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,Z7122,(R u1 Z36 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4860 u100 100),(R Z7814 u110 110),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1893 u38 38),Z5726,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u54 (R (R Z2778 u22 22) u38 38) 54),Z6546,(R u54 (R (R Z2778 u22 22) u38 38) 54),(R u54 (R (R Z2778 u22 22) u38 38) 54)⟩⟩,⟨⟨Z244,Z3769,(R Z7244 u110 110),Z244⟩,⟨Z1069,Z5178,Z1069,Z1069⟩,⟨Z2066,Z5935,Z2066,Z2066⟩,⟨(R u127 Z3045 127),Z6720,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4302 u22 22),Z7429,(R u1 Z408 1)⟩,⟨Z1390,(R Z5407 u22 22),Z1390,Z1390⟩,⟨(R u106 Z2269 106),Z6124,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u63 Z3234 63),(R Z6844 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4686,Z7662,(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5531 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),Z6272,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R Z6988 u110 110),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,Z7146,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4892,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1957 102),Z5750,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2852 127),Z6580,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z285,Z3847,Z7266,Z285⟩,⟨(R u24 Z1130 24),(R Z5321 u22 22),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u106 Z2115 106),Z5991,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3097 u52 52),Z6747,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R Z4376 u26 26) u90 90),Z7469,(R (R Z481 u12 12) u42 42)⟩,⟨(R u76 Z1439 76),(R (R Z5428 u26 26) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2318,(R Z6155 u110 110),Z2318,Z2318⟩,⟨(R u127 Z3258 127),Z6877,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z686,Z4763,(R Z7693 u110 110),Z686⟩,⟨Z1659,(R (R Z5562 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u54 (R u49 Z2547 49) 54),Z6328,(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,⟨Z3472,(R Z7018 u110 110),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,Z7180,(R u65 Z130 65)⟩,⟨(R Z941 u20 20),Z5091,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2009,(R Z5784 u100 100),Z2009,Z2009⟩,⟨(R u113 Z2940 113),(R Z6616 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3882,Z7332,(R u79 Z331 79)⟩,⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),(R (R (R Z5339 u22 22) u26 26) u90 90),(R u24 (R (R Z1204 u20 20) u22 22) 24),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨(R u106 Z2182 106),Z6028,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3151 127),Z6781,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4416 u26 26) u90 90),Z7598,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1495,Z5463,Z1495,Z1495⟩,⟨(R (R Z2373 u38 38) u42 42),Z6196,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3291 127),Z6907,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4798 u22 22),(R Z7744 u110 110),(R Z719 u110 110)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5586 u26 26) u90 90),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6447,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3524,Z7047,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z7108,(R u65 Z21 65)⟩,⟨(R u79 Z753 79),Z4827,(R Z7787 u110 110),(R u79 Z753 79)⟩,⟨Z1825,Z5661,Z1825,Z1825⟩,⟨(R u49 Z2719 49),Z6531,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3747,Z7229,(R u1 Z206 1)⟩,⟨(R Z1045 u22 22),Z5142,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2049,Z5859,Z2049,Z2049⟩,⟨Z3002,Z6672,Z3002,Z3002⟩⟩,⟨⟨Z380,(R (R (R Z4257 u22 22) u26 26) u90 90),(R Z7379 u110 110),Z380⟩,⟨Z1349,(R (R Z5378 u22 22) u100 100),Z1349,Z1349⟩,⟨Z2238,(R Z6087 u110 110),Z2238,Z2238⟩,⟨(R u54 Z3197 54),Z6828,(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4574 u100 100),Z7645,(R u76 Z609 76)⟩,⟨Z1542,(R (R Z5510 u26 26) u90 90),Z1542,Z1542⟩,⟨(R Z2502 u110 110),Z6232,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3328,Z6970,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,Z7129,(R u1 Z40 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4865 u100 100),(R Z7823 u110 110),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1899 102),Z5730,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2814 63),Z6552,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3810,Z7250,(R Z269 u38 38)⟩,⟨Z1074,Z5185,Z1074,Z1074⟩,⟨Z2076,Z5959,Z2076,Z2076⟩,⟨(R u127 Z3056 127),Z6725,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4314 u26 26) u90 90),Z7437,(R u1 Z426 1)⟩,⟨Z1401,(R Z5414 u22 22),Z1401,Z1401⟩,⟨(R u76 Z2275 76),Z6135,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3242 63),(R Z6852 u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4698,Z7668,(R u79 Z646 79)⟩,⟨Z1606,(R (R Z5537 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u113 Z2529 113),(R Z6278 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3415,Z7000,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z87,Z3682,Z7152,Z87⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4898,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z5763 u100 100),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u54 (R u24 Z2874 24) 54),(R Z6587 u110 110),(R u54 (R u24 Z2874 24) 54),(R u54 (R u24 Z2874 24) 54)⟩⟩,⟨⟨Z290,Z3858,Z7272,Z290⟩,⟨Z1168,(R Z5325 u22 22),Z1168,Z1168⟩,⟨Z2125,Z5999,Z2125,Z2125⟩,⟨(R u116 Z3106 116),Z6753,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),(R (R Z4392 u26 26) u90 90),Z7482,(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1465,Z5432,Z1465,Z1465⟩,⟨(R Z2342 u110 110),Z6168,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3263 127),Z6890,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z691,Z4767,Z7705,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5573 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6335 u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3493,(R Z7027 u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3716,(R Z7184 u110 110),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z951 84),(R (R Z5103 u26 26) u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2016,(R Z5788 u100 100),Z2016,Z2016⟩,⟨(R u113 Z2952 113),Z6629,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3986 u22 22),Z7338,(R u79 Z341 79)⟩,⟨(R Z1257 u26 26),(R Z5346 u22 22),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u106 Z2186 106),Z6036,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z3162 127),(R Z6789 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4428,Z7611,(R u79 Z551 79)⟩,⟨Z1500,(R Z5470 u100 100),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6202,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3295 127),Z6911,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4803 u100 100),(R Z7750 u110 110),(R Z723 u110 110)⟩,⟨Z1786,Z5602,Z1786,Z1786⟩,⟨(R u113 Z2633 113),Z6460,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3551,Z7056,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,Z7112,(R u65 Z26 65)⟩,⟨Z758,Z4847,Z7798,Z758⟩,⟨Z1833,Z5707,Z1833,Z1833⟩,⟨(R u113 Z2744 113),Z6536,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3759,Z7233,(R u65 Z225 65)⟩,⟨Z1052,Z5147,Z1052,Z1052⟩,⟨(R Z2053 u38 38),Z5865,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z3013 u90 90),Z6686,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z394,(R Z4270 u22 22),Z7391,Z394⟩,⟨Z1357,(R Z5391 u22 22),Z1357,Z1357⟩,⟨Z2247,Z6102,Z2247,Z2247⟩,⟨(R (R Z3224 u110 110) u118 118),Z6832,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4584 u100 100),Z7652,(R u76 Z613 76)⟩,⟨(R Z1549 u90 90),(R (R Z5518 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2509 49),Z6250,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3355,Z6974,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,Z7136,(R u1 Z44 1)⟩,⟨(R u79 Z793 79),Z4878,(R Z7839 u110 110),(R u79 Z793 79)⟩,⟨(R u102 Z1906 102),Z5741,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2834 127),Z6566,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3816,Z7256,(R (R Z273 u22 22) u38 38)⟩,⟨Z1110,Z5190,Z1110,Z1110⟩,⟨(R Z2104 u42 42),Z5964,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3063 127),Z6731,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4326,(R Z7449 u110 110),(R u65 Z441 65)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R Z5418 u26 26) u90 90),(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6140,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨(R u127 Z3250 127),Z6863,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4722,(R Z7674 u110 110),(R u79 Z657 79)⟩,⟨(R u24 Z1624 24),(R (R Z5541 u26 26) u90 90),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2533 113),Z6291,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,(R Z7005 u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R Z7159 u110 110),(R u1 Z104 1)⟩,⟨(R u84 Z902 84),Z4902,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1978,(R Z5767 u100 100),Z1978,Z1978⟩,⟨(R (R Z2909 u88 88) u118 118),Z6600,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z294,Z3863,Z7278,Z294⟩,⟨(R Z1177 u88 88),(R (R (R Z5329 u22 22) u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2165 106),Z6008,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u116 Z3112 116),Z6759,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4408 u26 26) u90 90),Z7577,(R u76 Z496 76)⟩,⟨Z1478,Z5442,Z1478,Z1478⟩,⟨Z2347,Z6176,Z2347,Z2347⟩,⟨(R u63 Z3267 63),Z6894,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z695,(R Z4788 u22 22),(R Z7714 u110 110),Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5578 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),Z6411,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,Z7038,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3725,Z7195,(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z998 84),(R (R Z5109 u26 26) u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2027,Z5827,Z2027,Z2027⟩,⟨(R u113 Z2958 113),Z6635,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z349,(R (R Z3994 u26 26) u90 90),Z7354,Z349⟩,⟨Z1274,(R Z5351 u22 22),Z1274,Z1274⟩,⟨Z2191,Z6058,Z2191,Z2191⟩,⟨(R u127 Z3166 127),Z6809,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4512,Z7617,(R u76 Z593 76)⟩,⟨Z1516,Z5495,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6207,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3299 127),Z6920,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4812,(R Z7759 u110 110),(R u15 Z741 15)⟩,⟨Z1791,Z5607,Z1791,Z1791⟩,⟨(R u116 Z2678 116),(R Z6479 u110 110),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3560,Z7063,Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37816 ok37816)
