import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s39274 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 81369229459476) (lf 57349)) (node (lf 86441664369572614215221262) (lf 1008922875703066708) (lf 1062960569982255178) (lf 86441664369572614215221262)) (node (lf 565315) (lf 837761897989619752) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 1044940126306500620) (lf 1597603) (lf 1597603))) (node (node (lf 9740061028098951421956) (lf 3391803) (lf 107756703416356) (lf 9740061028098951421956)) (node (lf 22542605918217) (lf 864770301614358544) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 8265069182209072152622) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 778288) (lf 1941613) (lf 1941613))) (node (node (lf 26939175854093) (lf 3195235) (lf 107763548586026) (lf 26939175854093)) (node (lf 3288719377) (lf 9150422813661565763608) (lf 3288719377) (lf 3288719377)) (node (lf 8929206032956583854226) (lf 927847081589702720) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662549) (lf 1044950569250971730) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268893331) (lf 954846689523949592) (lf 7453367412465659838520) (lf 10268893331)) (node (lf 11511308769138242404392) (lf 102259682131996) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 51133398294605) (lf 8265123246295321624660) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727732019261) (lf 990866690986704904) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1204363) (lf 3293461) (lf 101165002326036) (lf 1204363)) (node (lf 2214830097) (lf 8264825971336519286800) (lf 120960372670546) (lf 2214830097)) (node (lf 1026937276495052932) (lf 7822347321140702724136) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 14966489108) (lf 16443613413) (lf 16443613413))) (node (node (lf 6198790635083801870468) (lf 3227973) (lf 13556596772) (lf 6198790635083801870468)) (node (lf 57727649128457) (lf 954842294161932304) (lf 57727649128457) (lf 57727649128457)) (node (lf 59929625468941) (lf 864791189114060854) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943791) (lf 12348809272) (lf 16040943791) (lf 16040943791))) (node (node (lf 720655664502898824) (lf 3482023) (lf 1044936275599491120) (lf 720655664502898824)) (node (lf 12550824083) (lf 83571205832728) (lf 12550824083) (lf 12550824083)) (node (lf 134705007206611) (lf 954868682440998976) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130775) (lf 1044956066809110620) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330428900450345598984) (lf 92364077555752) (lf 129754720993336) (lf 10330428900450345598984)) (node (lf 16711622809) (lf 117653516156956) (lf 16711622809) (lf 16711622809)) (node (lf 123709890978005) (lf 12818571324) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007735) (lf 120955406614536) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 134150351650836) (lf 4630814725)) (node (lf 303139) (lf 7084306408210998558736) (lf 303139) (lf 303139)) (node (lf 15637995717) (lf 9150593959243499175976) (lf 15637995717) (lf 15637995717)) (node (lf 16577781927) (lf 115461539381284) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3408207) (lf 828753594659766310) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 963853888912588824) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 9150512902146787754038) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577299093589848621104) (lf 13154115652) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 14161191059) (lf 3219847) (lf 1098986069003108400) (lf 14161191059)) (node (lf 1499191) (lf 1008889887736987672) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 963886874261880908) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872496543863466164280) (lf 747672307484622856) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1946378259) (lf 1008906383028650038) (lf 134148203872316) (lf 1946378259)) (node (lf 1126004372998078634) (lf 1008923970718318620) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 828737104602660872) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 882782497342357516) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 107756703318052) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 8264925050528321617936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 7600923345159537033262) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425576) (lf 105014769352746) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5301739535) (lf 3473751) (lf 7748515307749944885286) (lf 5301739535)) (node (lf 26941189349415) (lf 783709903146827800) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033618214931) (lf 954865381221695546) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 1098987173548294214) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108257235091) (lf 756683906732064784) (lf 1044956066809086000) (lf 117108257235091)) (node (lf 7010591510958326464662) (lf 95662612267036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139091) (lf 8043735292514105196622) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 828737101985349640) (lf 2056315) (lf 2056315))) (node (node (lf 85835946946058649289785356) (lf 1116998268757737507) (lf 1062957271447371844) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 9150368779262130241576) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 860268902083624972) (lf 942187) (lf 942187)) (node (lf 17249018049) (lf 8117450174931155845132) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 155655) (lf 3260685) (lf 7231871355800711905300) (lf 155655)) (node (lf 1564833) (lf 1008926176385433690) (lf 129755928952906) (lf 1564833)) (node (lf 1614019) (lf 7896071247040891846696) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 860280997248581652) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001325703) (lf 3277117) (lf 120952453562404) (lf 92919001325703)) (node (lf 57727649128487) (lf 981863889644388368) (lf 57727649128487) (lf 57727649128487)) (node (lf 59929625469003) (lf 8265096203806836424750) (lf 59929625469003) (lf 59929625469003)) (node (lf 8389501029) (lf 127556167467056) (lf 8389501029) (lf 8389501029))) (node (node (lf 26939175837705) (lf 3342691) (lf 8560280135584721895466) (lf 26939175837705)) (node (lf 4362477585) (lf 7822284261949826400280) (lf 4362477585) (lf 4362477585)) (node (lf 64327672045651) (lf 1008911876090331200) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443547861) (lf 14765514844) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282159251) (lf 92363473354780) (lf 891813886658396216) (lf 12282159251)) (node (lf 16711622839) (lf 1008908577555300380) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 981902374833176662) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 882780299124572168) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597587) (lf 3473689) (lf 882786896194338836) (lf 1597587)) (node (lf 4362346521) (lf 783705503086903312) (lf 8707908153360427843666) (lf 4362346521)) (node (lf 56630687883271) (lf 927833890537193512) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892455) (lf 1062930883168428052) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3162439) (lf 127550328799268) (lf 5033271307)) (node (lf 128105521160359) (lf 963849493416689680) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523139655) (lf 8043645207327418089526) (lf 44535523139655) (lf 44535523139655)) (node (lf 1076488969238724782) (lf 1098983324787834936) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 87970662170760) (lf 3277173) (lf 5369200688) (lf 87970662170760)) (node (lf 133602945163411) (lf 9150512885654113337368) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470319253) (lf 963875881695756352) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781975) (lf 1062977062656868447) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462601) (lf 1116985074618007587) (lf 13153894460) (lf 101715094462601)) (node (lf 136901614182553) (lf 8322121756) (lf 136901614182553) (lf 136901614182553)) (node (lf 15034196186) (lf 1564767) (lf 15034196186) (lf 15034196186)) (node (lf 974943) (lf 8560280116893024223240) (lf 974943) (lf 974943)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 91263491948580) (lf 10000375941)) (node (lf 1368227) (lf 7895963147455695224848) (lf 1368227) (lf 1368227)) (node (lf 15570878660) (lf 819750794793762862) (lf 15570878660) (lf 15570878660)) (node (lf 8121032807) (lf 1826852) (lf 8121032807) (lf 8121032807))) (node (node (lf 15944059559941) (lf 3178833) (lf 990883183661023270) (lf 15944059559941)) (node (lf 12550758539) (lf 6420223625954293252120) (lf 12550758539) (lf 12550758539)) (node (lf 6510223439) (lf 8265105215404137693238) (lf 6510223439) (lf 6510223439)) (node (lf 1990771) (lf 1044942872669577284) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 3441021) (lf 990902974870536240) (lf 14161240211)) (node (lf 93694038668630720082395158) (lf 837761893560287260) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 116556554731596) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554745) (lf 882780298319003656) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550627475) (lf 105564055633984) (lf 15570108476) (lf 12550627475)) (node (lf 35738222026781) (lf 119855089664028) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095471648) (lf 909801897895477256) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105473) (lf 1098955282677366796) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3162419) (lf 393252) (lf 13356032135)) (node (lf 100616656707719) (lf 819734302119346192) (lf 100616656707719) (lf 100616656707719)) (node (lf 129207314800843) (lf 8265006131814288850990) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255266859) (lf 12819185706) (lf 8255266859) (lf 8255266859))) (node (node (lf 9731956875) (lf 3473755) (lf 909818389563260966) (lf 9731956875)) (node (lf 91277957943850287122137102) (lf 783709906368053272) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102158438020456222074355730) (lf 102262903504954) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2007157) (lf 14966931530) (lf 2007157) (lf 2007157))) (node (node (lf 14295441557) (lf 878307490117713936) (lf 1099008059235991600) (lf 14295441557)) (node (lf 9076653868811560468630) (lf 981880382318559260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 8043744299713359953998) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 990866690986606600) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663780156267462668) (lf 113262784528460) (lf 127556503011396) (lf 85837127663780156267462668)) (node (lf 35738222010417) (lf 819747496258879528) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990885) (lf 860280996711710732) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 8707773006888699510796) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3408145) (lf 8560054943508725055508) (lf 1138821)) (node (lf 1564827) (lf 6715299469142098378768) (lf 990907372917112912) (lf 1564827)) (node (lf 1613893) (lf 864783495753891880) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 882810540257738772) (lf 7315693637) (lf 7315693637))) (node (node (lf 92918464454789) (lf 3408193) (lf 909834881834975268) (lf 92918464454789)) (node (lf 31339370061861) (lf 7822347307946563190800) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928820162629) (lf 8265123225404600696878) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906717924) (lf 891817741525762098) (lf 15906717924) (lf 15906717924))) (node (node (lf 82208726765350394861289480) (lf 3342697) (lf 101159096746032) (lf 82208726765350394861289480)) (node (lf 63225878437907) (lf 9150449835259330035736) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327135158293) (lf 7896134310629814681664) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147495) (lf 15570108511) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429905047) (lf 5100560412) (lf 111063023042616) (lf 14429905047)) (node (lf 101717107875993) (lf 954868679756480540) (lf 101717107875993) (lf 101717107875993)) (node (lf 68725987057741) (lf 9150593986731289870426) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792889672658288700) (lf 8707745983091911983112) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 111060607123476) (lf 1409359877)) (node (lf 6510092321) (lf 927820693310242832) (lf 129757942218856) (lf 6510092321)) (node (lf 12027736550504384708614) (lf 954855488301465640) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 105015306240036) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3293511) (lf 14764703780) (lf 9597722763)) (node (lf 127555698237606) (lf 756688302966538264) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405532717255) (lf 954863182198439990) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449944113) (lf 120952655151164) (lf 7449944113) (lf 7449944113))) (node (node (lf 1812111379) (lf 3375481) (lf 129749620326448) (lf 1812111379)) (node (lf 16443187379) (lf 954846692208443416) (lf 16443187379) (lf 16443187379)) (node (lf 134704470204565) (lf 1008911877969543232) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 76974940848136) (lf 2039929) (lf 2039929))) (node (node (lf 101715631349897) (lf 819750793317302307) (lf 1098986069003108412) (lf 101715631349897)) (node (lf 67624059232307) (lf 1008919572671741980) (lf 67624059232307) (lf 67624059232307)) (node (lf 794719) (lf 666607518017028104) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 666609716033650700) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1543577607) (lf 3260711) (lf 990883183660941348) (lf 1543577607)) (node (lf 1315106069458231330) (lf 6715398548333900709904) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 15570862216) (lf 819750798014988334) (lf 15570862216) (lf 15570862216)) (node (lf 13282196222757368004648) (lf 129755190755364) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9887797112474035109892) (lf 3195219) (lf 8560118003799113007142) (lf 9887797112474035109892)) (node (lf 15906201741) (lf 756688305382555672) (lf 15906201741) (lf 15906201741)) (node (lf 53331750395921) (lf 1116992771468492854) (lf 53331750395921) (lf 53331750395921)) (node (lf 8255332403) (lf 909835989198389318) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944596496403) (lf 3359103) (lf 120952453726256) (lf 15944596496403)) (node (lf 101717107957927) (lf 954855485616750620) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553853078) (lf 117656066375756) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641238713) (lf 1044909887320260616) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698373275) (lf 927848738507571264) (lf 108864805060676) (lf 14698373275)) (node (lf 1423172670715281436) (lf 6715398561528040243240) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 123709958095008) (lf 9127583752) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658067521) (lf 828739302619283468) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 22541129293831) (lf 3326259) (lf 97861903990820) (lf 22541129293831)) (node (lf 6715398561535624495238) (lf 837748703850086416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173398212802) (lf 954858784151928878) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726091) (lf 105015306240048) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 3375457) (lf 1062940778772955174) (lf 11745222795)) (node (lf 1071961176664260774) (lf 7822239225953552613400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361361107) (lf 8265096210403906191418) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867109) (lf 1062960569982378058) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1677910035) (lf 1008895936393117712) (lf 11946033202) (lf 1677910035)) (node (lf 66524816023607) (lf 837769590141796380) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 8265123242996786741326) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 828737103596027912) (lf 16846315707) (lf 16846315707))) (node (node (lf 270351) (lf 119857706909772) (lf 8707854102468317904964) (lf 270351)) (node (lf 96718788228421268288176160) (lf 8264961092519480180776) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990887) (lf 882782499154460684) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 120955675049996) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3522833) (lf 9932505108) (lf 1138823)) (node (lf 1826959) (lf 7600743184681767469072) (lf 15838576720) (lf 1826959)) (node (lf 11953940565910645915652) (lf 981877083783921704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 909808494965243924) (lf 6778560549) (lf 6778560549))) (node (node (lf 11342520453) (lf 3522881) (lf 1062957271447273508) (lf 11342520453)) (node (lf 57728185999397) (lf 9150512881256066826256) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162573) (lf 7084387493895012302902) (lf 59928820162573) (lf 59928820162573)) (node (lf 909391) (lf 1062954527366152242) (lf 909391) (lf 909391))) (node (node (lf 82209907429036952849072136) (lf 3375473) (lf 101160438923312) (lf 82209907429036952849072136)) (node (lf 11289920815357025861650) (lf 963853888912982040) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135043605) (lf 927847084676726848) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 15839518828) (lf 7986798647) (lf 7986798647))) (node (node (lf 84626873552489231146975240) (lf 878297596123529256) (lf 1062950674377605176) (lf 84626873552489231146975240)) (node (lf 12953526425) (lf 1116998268757737500) (lf 12953526425) (lf 12953526425)) (node (lf 51132995575837) (lf 12818571300) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056891) (lf 9127460872) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 1062930883168305172) (lf 2483134469)) (node (lf 12953329809) (lf 79173158928400) (lf 12953329809) (lf 12953329809)) (node (lf 15503909063) (lf 963862687556223016) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 108864469516324) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3342667) (lf 1044956066809085988) (lf 11476787339)) (node (lf 1400875) (lf 864774695634042904) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 100063880249398) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7315529777) (lf 909834883244310596) (lf 7315529777) (lf 7315529777))) (node (node (lf 5570453523) (lf 3473785) (lf 13153894448) (lf 5570453523)) (node (lf 16376070322) (lf 963853891463200792) (lf 16376070322) (lf 16376070322)) (node (lf 1098995421161226388) (lf 981897974504865868) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528306077753) (lf 7748299118475156291592) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 828746454143238280) (lf 878307492130979886) (lf 990902974870536252) (lf 828746454143238280)) (node (lf 94905178124558541550600218) (lf 981901273039798300) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 74771018940424) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 882782497342259212) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9597689991) (lf 3244331) (lf 11408850980) (lf 9597689991)) (node (lf 1368103) (lf 7600842263873569800208) (lf 1368103) (lf 1368103)) (node (lf 43435877294091) (lf 8264979110216524578862) (lf 43435877294091) (lf 43435877294091)) (node (lf 16712016101) (lf 91265840939046) (lf 16712016101) (lf 16712016101))) (node (node (lf 1171471) (lf 3539285) (lf 990883183661121574) (lf 1171471)) (node (lf 15839084684) (lf 9150341748868272947224) (lf 15839084684) (lf 15839084684)) (node (lf 1728595) (lf 7896071256936496496698) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 14966898758) (lf 16443662547) (lf 16443662547))) (node (node (lf 46730922074117) (lf 3473791) (lf 14764703792) (lf 46730922074117)) (node (lf 135802102669479) (lf 92367298560028) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626206978131) (lf 1117015860944044108) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153058410315284664) (lf 747672310303211528) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537050976269) (lf 963877535526600768) (lf 945863679390908484) (lf 33537050976269)) (node (lf 516155) (lf 7600842277067709333544) (lf 516155) (lf 516155)) (node (lf 843877) (lf 1044940126038065160) (lf 843877) (lf 843877)) (node (lf 1056865) (lf 1062926485121630220) (lf 1056865) (lf 1056865)))) (node (node (node (lf 79790579942186610048679940) (lf 3506487) (lf 12348489764) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 7896071233846752313360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 1116988373153185838) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 111063492804656) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892968591) (lf 3490145) (lf 11408900138) (lf 13892968591)) (node (lf 35737416622121) (lf 819738703387082776) (lf 35737416622121) (lf 35737416622121)) (node (lf 133605092909203) (lf 981886981670387770) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936101522781798484) (lf 14094426194) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3691175955) (lf 89620398833688) (lf 12348522552) (lf 3691175955)) (node (lf 35737953443865) (lf 954863182198259740) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555817045) (lf 1008919574550937678) (lf 53332555817045) (lf 53332555817045)) (node (lf 1130536563082215610) (lf 8707691939896383438856) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 778267) (lf 963883580894396494) (lf 13288210502) (lf 778267)) (node (lf 140750441922744) (lf 837761894768394280) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925315) (lf 12818939916) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 8560280119092047478796) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 9932406804) (lf 90117)) (node (lf 1319067) (lf 1008923975214694486) (lf 115462277578826) (lf 1319067)) (node (lf 581699) (lf 864783492532666408) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1044912086343999500) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84122371432583) (lf 3440955) (lf 111055640952868) (lf 84122371432583)) (node (lf 57727112241189) (lf 927820693310636048) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458688581) (lf 9150512897748741242926) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389501035) (lf 1826864) (lf 8389501035) (lf 8389501035))) (node (node (lf 44531361898509) (lf 3228003) (lf 11409162282) (lf 44531361898509)) (node (lf 35737416572945) (lf 837753101896597528) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929206034056095482002) (lf 954868679756578880) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641205973) (lf 1062964973599031378) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10268893319) (lf 1008895936929988632) (lf 882806687403638840) (lf 10268893319)) (node (lf 12953526455) (lf 927843783054671900) (lf 12953526455) (lf 12953526455)) (node (lf 51133398294557) (lf 1008922873085821012) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889558077) (lf 1044909887320457224) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1335435) (lf 3326229) (lf 81369229656084) (lf 1335435)) (node (lf 4362346525) (lf 9150269686876188377104) (lf 127557442535506) (lf 4362346525)) (node (lf 1630279) (lf 8043708250025619996712) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1044940126843371540) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3260741) (lf 115454224498724) (lf 1138699)) (node (lf 57728185999369) (lf 8043744265628499492880) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947084) (lf 7600923349557583544374) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911055) (lf 14966784056) (lf 16040911055) (lf 16040911055))) (node (node (lf 720655664502898824) (lf 3506545) (lf 1062950674377408560) (lf 720655664502898824)) (node (lf 16308986035) (lf 7896134288639582126104) (lf 16308986035) (lf 16308986035)) (node (lf 121510330785941) (lf 8043744292016778559552) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130743) (lf 1062970465587003455) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345582600) (lf 927848736896958504) (lf 134152767569976) (lf 10330428900450345582600)) (node (lf 106115288604825) (lf 119852807847964) (lf 106115288604825) (lf 106115288604825)) (node (lf 123160135155924) (lf 107764958093380) (lf 123160135155924) (lf 123160135155924)) (node (lf 1007727) (lf 127552476479496) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 8560280123490093989908) (lf 9463472261)) (node (lf 319523) (lf 756683907336044560) (lf 319523) (lf 319523)) (node (lf 13356277897) (lf 1008898683830009896) (lf 13356277897) (lf 13356277897)) (node (lf 15503777959) (lf 115455096930340) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 91263492030502) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 1008889885857382424) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412365) (lf 927841587118587958) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577380159482921353264) (lf 14966882372) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 12013723795) (lf 3375485) (lf 13288128560) (lf 12013723795)) (node (lf 31339772796967) (lf 1116976278794076184) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248672278) (lf 981901273039798348) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259417144) (lf 74770012209160) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3959660571) (lf 878307492936286266) (lf 14093533244) (lf 3959660571)) (node (lf 1126004372998078618) (lf 1117010363385823260) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12987084341976450695248) (lf 882810539452432392) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1958111) (lf 76971183046668) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355835527) (lf 3440943) (lf 108856349163556) (lf 13355835527)) (node (lf 100617059377319) (lf 9150368766067990708240) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291179273090748661770) (lf 7822284274044454305838) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 882810541734133802) (lf 1925227) (lf 1925227))) (node (node (lf 5301723147) (lf 3490135) (lf 107763280150566) (lf 5301723147)) (node (lf 26941189349391) (lf 7822203197156533583896) (lf 26941189349391) (lf 26941189349391)) (node (lf 102158438020456222141603906) (lf 963872580610654266) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 945866978798223434) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408787) (lf 878294295977984016) (lf 1098999263142838320) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 927837185984806940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 8265096221399022469198) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615731) (lf 882780298319101960) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127537679366701088780) (lf 1116998268757762112) (lf 1098986069003206724) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 783718702461075496) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 666609717040283660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248821441) (lf 8707745985290935238668) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 155659) (lf 3293453) (lf 7748380189865518874644) (lf 155659)) (node (lf 1826977) (lf 684626310076760080) (lf 134153975529546) (lf 1826977)) (node (lf 1630403) (lf 8043645199630836695080) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 105013292957716) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268778631) (lf 3326269) (lf 127550328635428) (lf 10268778631)) (node (lf 31338833174537) (lf 1008885487811264528) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458688525) (lf 9150539919346505515054) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315693645) (lf 129749620613168) (lf 7315693645) (lf 7315693645))) (node (node (lf 44531361882121) (lf 3178857) (lf 828760191729549360) (lf 44531361882121)) (node (lf 11215908654132681310224) (lf 7896071238244798824472) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132995624981) (lf 1116998268757835840) (lf 51132995624981) (lf 51132995624981)) (node (lf 1117027414004498644) (lf 14764728412) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14429642899) (lf 95660598911004) (lf 108863999754296) (lf 14429642899)) (node (lf 106115288719529) (lf 1116994970222805020) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555767885) (lf 9150593984532266614870) (lf 53332555767885) (lf 53332555767885)) (node (lf 68726792364093) (lf 7748515291257270468616) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 107762072190996) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 837748699420655632) (lf 127558113624156) (lf 6509830169)) (node (lf 12027736550504854511682) (lf 8043735271623384268840) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986815079) (lf 105014769303588) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033287691) (lf 3211591) (lf 129749620490276) (lf 5033287691)) (node (lf 128104447402121) (lf 8265123208911926280208) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929465414) (lf 8265006136212335362102) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976937) (lf 107764957872188) (lf 7449976937) (lf 7449976937))) (node (node (lf 87970662154376) (lf 3309941) (lf 491568) (lf 87970662154376)) (node (lf 133603213598867) (lf 927825094444171288) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206597) (lf 9150566950839874437184) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 1099005865245966440) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954912905) (lf 1116985077504344104) (lf 990899676335603772) (lf 88520954912905)) (node (lf 9150449853405433495704) (lf 954876376337989660) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 14832845012) (lf 127556167467103) (lf 14832845012) (lf 14832845012)) (node (lf 909407) (lf 9003001974662858768392) (lf 909407) (lf 909407)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 882796790993436708) (lf 13221601413)) (node (lf 1400995) (lf 8264898028930557345808) (lf 1400995) (lf 1400995)) (node (lf 13289160840) (lf 7822239238048180518958) (lf 13289160840) (lf 13289160840)) (node (lf 8121032805) (lf 120959097602084) (lf 8121032805) (lf 8121032805))) (node (node (lf 42333143965709) (lf 3211601) (lf 1044926379994775590) (lf 42333143965709)) (node (lf 15772115115) (lf 6715371531134182948888) (lf 15772115115) (lf 15772115115)) (node (lf 53331750412305) (lf 8265123229802647207990) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679251) (lf 1062957277017636932) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 3473789) (lf 1062960569982206000) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 864783491727163420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951430) (lf 981902372551442508) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775456441) (lf 74772159692808) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698111123) (lf 105558217089088) (lf 15838576700) (lf 14698111123)) (node (lf 68723839311931) (lf 1117015860944044060) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450596896) (lf 945860934235734024) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067577) (lf 7231952416195958210572) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7305658333200028598407) (lf 3227955) (lf 120952453464100) (lf 7305658333200028598407)) (node (lf 127005875314855) (lf 9150404794865009737744) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410416439435) (lf 9150449847353957941294) (lf 120410416439435) (lf 120410416439435)) (node (lf 7181262891) (lf 11409285162) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956871) (lf 3490139) (lf 8707773021182350671910) (lf 9731956871)) (node (lf 96218744414351) (lf 7084369463003828371480) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 7896134307331279798330) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867123) (lf 990902975072010314) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14295408773) (lf 79169938022416) (lf 882803388868755506) (lf 14295408773)) (node (lf 1515577) (lf 1008901980485435420) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 8265105228598277226574) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332443) (lf 1044909887320358920) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127663781805736230924) (lf 116559171977292) (lf 129755526299716) (lf 85837127663781805736230924)) (node (lf 96716463925156082222497824) (lf 7600878305864728363048) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876163) (lf 105012756086796) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 9395896332) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3440913) (lf 828743699055116308) (lf 1204357)) (node (lf 1237135) (lf 6862873421732043227152) (lf 1062964968028782672) (lf 1237135)) (node (lf 11953940565911115702338) (lf 927833887450169384) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7315693605) (lf 882786897200971796) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731907717) (lf 3440961) (lf 107757508788260) (lf 9731907717)) (node (lf 26940786647049) (lf 7896134284241535614992) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 9150593962542034059310) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 909832140035276850) (lf 1957999) (lf 1957999))) (node (node (lf 82209907356971112272592904) (lf 3178861) (lf 882806686598234160) (lf 82209907356971112272592904)) (node (lf 11289668611578869858322) (lf 864774699660869656) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327672045637) (lf 8043708263219759530048) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147479) (lf 15571083368) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 10939367452) (lf 8707773031077955321912) (lf 1253401)) (node (lf 136901614297257) (lf 963875879145439260) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555702301) (lf 1008926171620704346) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792889672121417788) (lf 9002893888271801679880) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 945837291111841812) (lf 2483101701)) (node (lf 10805780625) (lf 963849490866077712) (lf 134155988795496) (lf 10805780625)) (node (lf 14430101703) (lf 8043744278822639026216) (lf 14430101703) (lf 14430101703)) (node (lf 16040927463) (lf 105015708942372) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403029131) (lf 3162443) (lf 15570108452) (lf 10403029131)) (node (lf 127554691580040) (lf 783709901133414424) (lf 127554691580040) (lf 127554691580040)) (node (lf 113813078204559) (lf 963870381587398710) (lf 113813078204559) (lf 113813078204559)) (node (lf 8657936489) (lf 129749620613180) (lf 8657936489) (lf 8657936489))) (node (node (lf 3422724115) (lf 3408249) (lf 891820483057057840) (lf 3422724115)) (node (lf 16443138197) (lf 8043744270026546003992) (lf 16443138197) (lf 16443138197)) (node (lf 1098999269653364932) (lf 1116998269026631744) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528440393833) (lf 666607514057605128) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6789122479188201341064) (lf 819750794189783086) (lf 13288128572) (lf 6789122479188201341064)) (node (lf 94902964506261946789871642) (lf 1117005965339246620) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778331) (lf 105012487553032) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 8559955859918876213260) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 1044926379994693668) (lf 2617319431)) (node (lf 10773348921001831055364) (lf 6862972500923845558288) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663051) (lf 7084387489496965791790) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 129749620613156) (lf 16712016103) (lf 16712016103))) (node (node (lf 9731940491) (lf 3277139) (lf 882796790993616934) (lf 9731940491)) (node (lf 1392780) (lf 7600815246673852039192) (lf 1392780) (lf 1392780)) (node (lf 5436448785) (lf 864793388137316410) (lf 5436448785) (lf 5436448785)) (node (lf 7718199347) (lf 945864786217418822) (lf 7718199347) (lf 7718199347))) (node (node (lf 46730922074131) (lf 3383707) (lf 129749620490288) (lf 46730922074131)) (node (lf 101717107957911) (lf 963862685005709340) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 1008926169741606988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 1098953083654012936) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15944730714125) (lf 954868679756480547) (lf 909834882237677636) (lf 15944730714125)) (node (lf 1423205656064114716) (lf 6862972514117985091624) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1153045214564941984) (lf 14966390792) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056889) (lf 101164465455116) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13745036271621) (lf 3359031) (lf 11945787428) (lf 13745036271621)) (node (lf 8486322024707362447522) (lf 864770298393133072) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 981897982089117834) (lf 963865983540887598) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726059) (lf 105015708942384) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706443) (lf 3408225) (lf 9002956955159259398182) (lf 13892706443)) (node (lf 1071961176664260750) (lf 8043600154838469885976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410819158163) (lf 954865383906115642) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867093) (lf 1564752) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1677910023) (lf 756694357796782104) (lf 990889780731052082) (lf 1677910023)) (node (lf 31339772715033) (lf 864791188308672540) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029609626) (lf 9150566958536455831630) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 101164197019656) (lf 16846250203) (lf 16846250203))) (node (node (lf 778273) (lf 123156241842252) (lf 8707908145663846449220) (lf 778273)) (node (lf 96718788228421268019740704) (lf 9150404808059149271080) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892547) (lf 891817738975625228) (lf 1892547) (lf 1892547)) (node (lf 3260675) (lf 127552744914956) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 990873288056373268) (lf 1204359)) (node (lf 8191210140627507527822) (lf 7822104113566684741648) (lf 16375513168) (lf 8191210140627507527822)) (node (lf 97926681115943859833552900) (lf 1008898681950797864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 945837291984273428) (lf 15906709733) (lf 15906709733))) (node (node (lf 10268844169) (lf 3547567) (lf 1098986069003108388) (lf 10268844169)) (node (lf 57727112224777) (lf 927820696397660176) (lf 57727112224777) (lf 57727112224777)) (node (lf 59929625468997) (lf 837769591349788726) (lf 59929625468997) (lf 59929625468997)) (node (lf 909359) (lf 882810542673657912) (lf 909359) (lf 909359))) (node (node (lf 82209907429036952849055752) (lf 3408241) (lf 945857082320945200) (lf 82209907429036952849055752)) (node (lf 12550856883) (lf 981868287690899480) (lf 12550856883) (lf 12550856883)) (node (lf 12544308438262509879316) (lf 7896161332227578953792) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986667575) (lf 16376127604) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330320810210796666888) (lf 878301994170105896) (lf 115461069619256) (lf 10330320810210796666888)) (node (lf 16711688377) (lf 105561438289948) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 12818571312) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056887) (lf 1044909887320621064) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 115458653700116) (lf 4630618117)) (node (lf 15100813457) (lf 6420223621556246741008) (lf 15100813457) (lf 15100813457)) (node (lf 14430036103) (lf 8265123222106065813544) (lf 14430036103) (lf 14430036103)) (node (lf 16040911047) (lf 108858027065380) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 3391821) (lf 1062977062656868388) (lf 13624270987)) (node (lf 10994520702000933650442) (lf 83567984214040) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 999912930287337614) (lf 7896134305132256542774) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7047094321) (lf 107764957970500) (lf 7047094321) (lf 7047094321))) (node (node (lf 10134659219) (lf 3506553) (lf 990899676335603760) (lf 10134659219)) (node (lf 134152768077972) (lf 8265123213309972791320) (lf 134152768077972) (lf 134152768077972)) (node (lf 9003002017000365523092) (lf 1008919572671742028) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259515496) (lf 81372987424776) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 828750302635278472) (lf 95662612267043) (lf 655420) (lf 828750302635278472)) (node (lf 94905178124557991190806554) (lf 1008922871206674460) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827035) (lf 105012487651336) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 909804095509135372) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10134560903) (lf 3260715) (lf 97859890708516) (lf 10134560903)) (node (lf 30239724216359) (lf 7822203192758487072784) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 9150422825756193669166) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835899561) (lf 12819152934) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1140973579) (lf 3359063) (lf 1062940778772791334) (lf 1140973579)) (node (lf 15839084684) (lf 756688308603781144) (lf 15839084684) (lf 15839084684)) (node (lf 50033618231379) (lf 8265006138411358617658) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 1044943972181205062) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981044251920580612) (lf 3506559) (lf 15570108464) (lf 10182981044251920580612)) (node (lf 100617327796375) (lf 819750793317302300) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 123153624596556) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933496) (lf 91268592222216) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129237020685) (lf 981891934036115520) (lf 13153992772) (lf 51129237020685)) (node (lf 516151) (lf 7822203205952626606120) (lf 516151) (lf 516151)) (node (lf 876645) (lf 1062954524547579912) (lf 876645) (lf 876645)) (node (lf 1056833) (lf 7453367388276404027404) (lf 1056833) (lf 1056833)))) (node (node (node (lf 9740061023700435124228) (lf 3522871) (lf 990893079265738788) (lf 9740061023700435124228)) (node (lf 1384489) (lf 8043645186436697161744) (lf 1384489) (lf 1384489)) (node (lf 44535388921925) (lf 95665833738286) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846250155) (lf 12818448432) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 101166478721066) (lf 7600842263877932630150)) (node (lf 3288719401) (lf 7084387477402337886232) (lf 3288719401) (lf 3288719401)) (node (lf 8929206034056162730178) (lf 9150593969139103825978) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936103172250566740) (lf 14093639762) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5838659603) (lf 83567984533528) (lf 990893079265771576) (lf 5838659603)) (node (lf 66524816023593) (lf 1116992771199516700) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555817037) (lf 1117005965608026190) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727732084845) (lf 882780298319200264) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 188431) (lf 1008919577168183374) (lf 129755660517446) (lf 188431)) (node (lf 1153027620231119008) (lf 7822257249148155150376) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925283) (lf 9396019212) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 9003001976861882023948) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 1044916484390027284) (lf 155653)) (node (lf 1319063) (lf 1008923977362178134) (lf 120959835799626) (lf 1319063)) (node (lf 614467) (lf 7600923341861002149928) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1062926485121916940) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454791) (lf 3506491) (lf 5369200676) (lf 92918464454791)) (node (lf 31339370061863) (lf 954842291477512208) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928551710789) (lf 927837189072076846) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742797) (lf 120959097602096) (lf 7315742797) (lf 7315742797))) (node (node (lf 26939175854089) (lf 3260771) (lf 990885382684540970) (lf 26939175854089)) (node (lf 4362477609) (lf 864774696439644184) (lf 4362477609) (lf 4362477609)) (node (lf 1744981) (lf 963875879145537600) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 1062964968028889170) (lf 16712114405) (lf 16712114405))) (node (node (lf 12282175639) (lf 1116976278525206552) (lf 107764488110136) (lf 12282175639)) (node (lf 12416639145) (lf 954865381221548060) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605901) (lf 8265123247394833252438) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366109) (lf 1062924286098374664) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597579) (lf 3375385) (lf 9932603412) (lf 1597579)) (node (lf 6509830173) (lf 684626316519211024) (lf 134154512400466) (lf 6509830173)) (node (lf 56630687948871) (lf 8265069178910537269288) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547845) (lf 1044916484390510612) (lf 16443547845) (lf 16443547845))) (node (node (lf 1812045835) (lf 3293509) (lf 655396) (lf 1812045835)) (node (lf 89464347826477860678582280) (lf 8265105194513416765456) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100344827939109294114897932) (lf 7822284278442500816950) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 1062954527768805432) (lf 16040911023) (lf 16040911023))) (node (node (lf 79724123619464) (lf 3539313) (lf 107756703416368) (lf 79724123619464)) (node (lf 16308920467) (lf 8043708241229526974488) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 8265105220901695832128) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880279) (lf 1062970471157170268) (lf 16577880279) (lf 16577880279))) (node (node (lf 84122774184073) (lf 1008898686447255592) (lf 909834881834975292) (lf 84122774184073)) (node (lf 136902151184553) (lf 123151745384476) (lf 136902151184553) (lf 136902151184553)) (node (lf 123160135155924) (lf 108864469721158) (lf 123160135155924) (lf 123160135155924)) (node (lf 1007711) (lf 129751499767816) (lf 1007711) (lf 1007711)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 8707908119275567382548) (lf 10000343173)) (node (lf 352291) (lf 7600815242275805528080) (lf 352291) (lf 352291)) (node (lf 15637995657) (lf 1116985074887098408) (lf 15637995657) (lf 15637995657)) (node (lf 9076870068535266164902) (lf 1564708) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 3490127) (lf 882796790993518630) (lf 1155085)) (node (lf 11745452171) (lf 1116976278524887064) (lf 11745452171) (lf 11745452171)) (node (lf 5436465229) (lf 9150539923744552026166) (lf 5436465229) (lf 5436465229)) (node (lf 13577380159482652917808) (lf 990899676537126980) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 14161207443) (lf 3391869) (lf 111056043720752) (lf 14161207443)) (node (lf 65424767508531) (lf 783718697226534940) (lf 65424767508531) (lf 65424767508531)) (node (lf 12618104422856248573974) (lf 1008922871206674508) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710125199416) (lf 828737101985251336) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107144219) (lf 102262903431226) (lf 990907372917112892) (lf 6107144219)) (node (lf 1126004372998013082) (lf 117656066375708) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12986944728738600452128) (lf 891817738707189768) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1958079) (lf 9395634188) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 111055640854564) (lf 11208417415)) (node (lf 96218610196615) (lf 783705508321542160) (lf 96218610196615) (lf 96218610196615)) (node (lf 99740291233316286277107722) (lf 7896071250339426730030) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742795) (lf 891817740988891178) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301723143) (lf 3359067) (lf 8707745999584586399782) (lf 5301723143)) (node (lf 91277957943850287122169894) (lf 8264925054926368129048) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102158438002440724053245970) (lf 1008908577555447866) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16309182643) (lf 13557555274) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268876933) (lf 878297594512916496) (lf 1062977062656868400) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 954858784151683100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139083) (lf 9150539936938691559502) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615723) (lf 74772159791112) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736280084) (lf 1116999922857476160) (lf 115461874925636) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 6863008542915004121128) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 105012755988492) (lf 1892581) (lf 1892581)) (node (lf 141303889002688) (lf 909804095912099852) (lf 141303889002688) (lf 141303889002688))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 9002758786880050085908) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 6198790635077291409424) (lf 8707908148962381332554) (lf 1269911)) (node (lf 1663171) (lf 8265006128515753967656) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 81370236190740) (lf 7047258149) (lf 7047258149))) (node (node (lf 11342520455) (lf 3350935) (lf 129749620326436) (lf 11342520455)) (node (lf 57728185999399) (lf 1116971880478769168) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710733) (lf 954858786836348974) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389501005) (lf 134153237332016) (lf 8389501005) (lf 8389501005))) (node (node (lf 44533509398541) (lf 3211625) (lf 882803388063301680) (lf 44533509398541)) (node (lf 1466419) (lf 8043645190834743672856) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 105561438388288) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 14967079004) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 95662008287260) (lf 8707755016679445807160) (lf 12282159239)) (node (lf 106115288719513) (lf 105558217064476) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725987057749) (lf 1008923972597448790) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419804) (lf 107761266884616) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1089541) (lf 3522841) (lf 8560172037099036901396) (lf 1089541)) (node (lf 4362346513) (lf 864770297587531792) (lf 129757136912476) (lf 4362346513)) (node (lf 12027664488512300269574) (lf 8265096200508301541416) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274567) (lf 12818186276) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885902347) (lf 3227975) (lf 134148203872292) (lf 2885902347)) (node (lf 128105521160329) (lf 9150593946049359642640) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929465358) (lf 9150449851752004452406) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976913) (lf 108864469516348) (lf 7449976913) (lf 7449976913))) (node (node (lf 1204243) (lf 3342709) (lf 120952453562416) (lf 1204243)) (node (lf 8929061901273685835922) (lf 8265096191712208519192) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330671253) (lf 981890280205271104) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 1099008064269221996) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715631349909) (lf 1116985074618228776) (lf 1044942872669356092) (lf 101715631349909)) (node (lf 1531963) (lf 963883575726948380) (lf 1531963) (lf 1531963)) (node (lf 15034196180) (lf 129755190755423) (lf 15034196180) (lf 15034196180)) (node (lf 115457138689183988937637950) (lf 8707908112678497615880) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 91264834125860) (lf 13221666949)) (node (lf 1466531) (lf 9150341744470226436112) (lf 1466531) (lf 1466531)) (node (lf 127556637982856) (lf 8264961095818015064110) (lf 127556637982856) (lf 127556637982856)) (node (lf 7047258153) (lf 127556167467044) (lf 7047258153) (lf 7047258153))) (node (node (lf 9887580933094851559428) (lf 3244369) (lf 828753596270444582) (lf 9887580933094851559428)) (node (lf 102816082649227) (lf 6862945483724127797272) (lf 102816082649227) (lf 102816082649227)) (node (lf 5436465169) (lf 9150593966940080570422) (lf 5436465169) (lf 5436465169)) (node (lf 7852679219) (lf 1062957271447494724) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 115454224498736) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 92364077334556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917328870719638) (lf 1008923970718318668) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956283625) (lf 9127100424) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627467) (lf 107215269232704) (lf 16375513148) (lf 12550627467)) (node (lf 68723570860061) (lf 123153624596508) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345474209) (lf 945830694914506760) (lf 141302345474209) (lf 141302345474209)) (node (lf 1056893) (lf 7305739392490930634764) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1122313) (lf 3277107) (lf 127550328537124) (lf 1122313)) (node (lf 100617059360903) (lf 7084387473004291375120) (lf 100617059360903) (lf 100617059360903)) (node (lf 129206509461643) (lf 864786794288775214) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040960235) (lf 14966669354) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 3277149) (lf 11140726822) (lf 11745239183)) (node (lf 131403384971431) (lf 819738700165857304) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092925651) (lf 8265069188806141919290) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528306159701) (lf 1044946171204460618) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 954846693886673028) (lf 954852740864573456) (lf 107764085456946) (lf 954846693886673028)) (node (lf 35737953558569) (lf 1116988373152940060) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675210) (lf 9150548944137946316878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 1098953083654111240) (lf 8255135803) (lf 8255135803))) (node (node (lf 270363) (lf 116561319460940) (lf 134153572876356) (lf 270363)) (node (lf 96718788228421268288241712) (lf 7822239234749645635624) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876131) (lf 860285394758287372) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 990868890010124300) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3457297) (lf 882786895388868628) (lf 1335429)) (node (lf 1564823) (lf 7084234350616960499728) (lf 14764703824) (lf 1564823)) (node (lf 11953868503918561476612) (lf 954855485617045544) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852564549) (lf 891817739512496148) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001325701) (lf 3473729) (lf 13153894436) (lf 92919001325701)) (node (lf 57727649128485) (lf 8043708236831480463376) (lf 57727649128485) (lf 57727649128485)) (node (lf 59929625501773) (lf 1008901982364893230) (lf 59929625501773) (lf 59929625501773)) (node (lf 909419) (lf 12819251250) (lf 909419) (lf 909419))) (node (node (lf 82209907429028706310520840) (lf 3244397) (lf 891813885987192880) (lf 82209907429028706310520840)) (node (lf 11289920815357227327522) (lf 927825091357147160) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51132995510293) (lf 8265069192104676802624) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 15839256684) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 5100822556) (lf 12348686392) (lf 13745439023113)) (node (lf 136901614297241) (lf 981890277923356700) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725987057693) (lf 1117012562677792858) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852565098911132447113276) (lf 909801896888844296) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 9932767252) (lf 4630585349)) (node (lf 12953329817) (lf 981863889643995152) (lf 134156257230956) (lf 12953329817)) (node (lf 15503843527) (lf 8265105207707556298792) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 12818284580) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 3195211) (lf 15838576676) (lf 11476770955)) (node (lf 1044936279962468488) (lf 819738698689249304) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717199) (lf 1008906378532192310) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315726417) (lf 891820491177246788) (lf 7315726417) (lf 7315726417))) (node (node (lf 5570207763) (lf 3424633) (lf 909834881834975280) (lf 5570207763)) (node (lf 16443187349) (lf 8265105198911463276568) (lf 16443187349) (lf 16443187349)) (node (lf 990909030104334484) (lf 954876376337989708) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528440295481) (lf 666607515668217864) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 720660063086346376) (lf 864786790262095907) (lf 111056043720764) (lf 720660063086346376)) (node (lf 94905178124558541550665770) (lf 113258019799068) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778327) (lf 74773166325768) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 76969035464716) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764803079) (lf 3375401) (lf 93461709930532) (lf 4764803079)) (node (lf 10773348921001831055364) (lf 7084333429808762830864) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 50033081294923) (lf 837765193303277614) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835915945) (lf 134153237332004) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9731940485) (lf 3342675) (lf 91264834306086) (lf 9731940485)) (node (lf 1933482) (lf 7822176175558769311768) (lf 1933482) (lf 1933482)) (node (lf 6510223377) (lf 7600923351756606799930) (lf 6510223377) (lf 6510223377)) (node (lf 16577896691) (lf 13289119814) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496389) (lf 3408255) (lf 134148203872304) (lf 15944596496389)) (node (lf 135802102669491) (lf 1008898681950502940) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 1117012562409111628) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 7231871349203642138632) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 33537051025429) (lf 954868679756505152) (lf 111063828348996) (lf 33537051025429)) (node (lf 1564735) (lf 7084333443002902364200) (lf 1564735) (lf 1564735)) (node (lf 1153045214564941984) (lf 990896930509520904) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034785) (lf 882782497342455820) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 22541129293829) (lf 3424567) (lf 101159096746020) (lf 22541129293829)) (node (lf 8486285992611741450374) (lf 7600923328666862616592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053955576127045770) (lf 981880382318805038) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 12818284592) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222791) (lf 3440993) (lf 127554489745446) (lf 11745222791)) (node (lf 1071961176664227982) (lf 8264961083723387158552) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605361377491) (lf 8265105217603160948794) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306045013) (lf 778320) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3691192343) (lf 878294296514854936) (lf 882806686598266936) (lf 3691192343)) (node (lf 66524279136297) (lf 100060658843676) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 981897976786665550) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 8117396129536604045320) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 136347495530563) (lf 9003056050843736145988) (lf 221207)) (node (lf 141300197695649) (lf 819747499480105000) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892515) (lf 909832137485139980) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 129751768203276) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 1098959680723877908) (lf 1335431)) (node (lf 1318945) (lf 7895891089861657165840) (lf 1062970465587003472) (lf 1318945)) (node (lf 15369674949) (lf 1116985074618302504) (lf 15369674949) (lf 15369674949)) (node (lf 16443580645) (lf 12819005460) (lf 16443580645) (lf 16443580645))) (node (node (lf 11342585993) (lf 3178821) (lf 13288128548) (lf 11342585993)) (node (lf 31339370061833) (lf 7896161305839299887120) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132458639373) (lf 9150422830154240180278) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 105015709139000) (lf 7449731119) (lf 7449731119))) (node (node (lf 79724190736521) (lf 3441009) (lf 12348489776) (lf 79724190736521)) (node (lf 12282388627) (lf 1008889885857775640) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509764628) (lf 8265096213702441074752) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130803) (lf 16375513183) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428900450345598996) (lf 864783498371137576) (lf 120958627840056) (lf 10330428900450345598996)) (node (lf 12416524441) (lf 113254932774940) (lf 12416524441) (lf 12416524441)) (node (lf 68725718491165) (lf 105015306608690) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056879) (lf 1062924286098538504) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 127553281785876) (lf 2483200005)) (node (lf 15101075617) (lf 6715371526736136437776) (lf 15101075617) (lf 15101075617)) (node (lf 127008023109831) (lf 9150566937645734903848) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 111063492804644) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476885643) (lf 3490125) (lf 1099005860212703268) (lf 11476885643)) (node (lf 10994736881380318601250) (lf 927825091356753944) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1071978770998050958) (lf 8043708257722201391158) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380159482921549904) (lf 945863680263340100) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 10403094675) (lf 3539321) (lf 1044942872669356080) (lf 10403094675)) (node (lf 16376021140) (lf 9150566928849641881624) (lf 16376021140) (lf 16376021140)) (node (lf 1098999269653250196) (lf 1117005965339246668) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 113643749955258445950943288) (lf 8559955857719852957704) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 828750302635262088) (lf 1008901984982138926) (lf 120952453726268) (lf 828750302635262088)) (node (lf 102816351084699) (lf 116556554731548) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 860285394489851912) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 76971182948364) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 101158828245028) (lf 11208302727)) (node (lf 30239724199943) (lf 7895990169053459496976) (lf 30239724199943) (lf 30239724199943)) (node (lf 50033081278475) (lf 837765196524503086) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638241449) (lf 11140849702) (lf 15638241449) (lf 15638241449))) (node (node (lf 1140973575) (lf 3408215) (lf 1098969576328626214) (lf 1140973575)) (node (lf 1933452) (lf 6715398552731947221016) (lf 1933452) (lf 1933452)) (node (lf 63227757764691) (lf 9150449853951027707962) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880275) (lf 1062958376529264710) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981046450943836164) (lf 3539327) (lf 15838576688) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 837765192095219740) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 136347764326476) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186360) (lf 8117315064743311228936) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51131384569877) (lf 1008911876090232867) (lf 990899676335702084) (lf 51131384569877)) (node (lf 516143) (lf 7895990182247599030312) (lf 516143) (lf 516143)) (node (lf 942181) (lf 1062924286098661384) (lf 942181) (lf 942181)) (node (lf 8657838145) (lf 882782498147827724) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9740061028098481635332) (lf 3211577) (lf 1044936275599491108) (lf 9740061028098481635332)) (node (lf 26940786663461) (lf 8265006115321614434320) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132727140427) (lf 7822347324439237607470) (lf 51132727140427) (lf 51132727140427)) (node (lf 15772246187) (lf 115461539381296) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 3539297) (lf 93463857561642) (lf 1187857)) (node (lf 35737416622097) (lf 837753098675372056) (lf 35737416622097) (lf 35737416622097)) (node (lf 8043744303020015894674) (lf 1008908579434659898) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641320661) (lf 14966997074) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3691175943) (lf 927831143637172248) (lf 1044936275599523896) (lf 3691175943)) (node (lf 66524816023577) (lf 100063880069148) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057755) (lf 8265105231896812109908) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084797) (lf 74772159889416) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 778263) (lf 1008919579315667022) (lf 13556645962) (lf 778263)) (node (lf 140750441922720) (lf 8264979106917989695528) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990851) (lf 14966423564) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 81367081975828) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3244301) (lf 747678906030800916) (lf 90119)) (node (lf 1319055) (lf 1008926174237950042) (lf 127556905664586) (lf 1319055)) (node (lf 680003) (lf 7822284270745919422504) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 105013292859412) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731907719) (lf 3522875) (lf 491556) (lf 9731907719)) (node (lf 26940786663433) (lf 963849490866470928) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 7896161322331974303790) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478797) (lf 120952655151152) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 44531361898505) (lf 3309923) (lf 134151828045866) (lf 44531361898505)) (node (lf 3288670225) (lf 7600923333064909127704) (lf 3288670225) (lf 3288670225)) (node (lf 51132995625029) (lf 981890277923455040) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114389) (lf 1098993770618060882) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429659287) (lf 92361661374492) (lf 8707746009480191049784) (lf 14429659287)) (node (lf 12416639129) (lf 963872580610506780) (lf 12416639129) (lf 12416639129)) (node (lf 51133398229021) (lf 9150566962934502342742) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727329366077) (lf 1098953083654209544) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1335443) (lf 3424537) (lf 990873288056471572) (lf 1335443)) (node (lf 2214797329) (lf 756683904920027152) (lf 8707854110164899299410) (lf 2214797329)) (node (lf 47834057990151) (lf 9150512894450206359592) (lf 47834057990151) (lf 47834057990151)) (node (lf 1099008067021611204) (lf 1062954525352886292) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 2885787659) (lf 3342661) (lf 120952453726244) (lf 2885787659)) (node (lf 101716168335497) (lf 9150548910053085855760) (lf 101716168335497) (lf 101716168335497)) (node (lf 1695823) (lf 7896071254737473241142) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 1062950674377728056) (lf 16040714415) (lf 16040714415))) (node (node (lf 87970662170764) (lf 3178869) (lf 111055640952880) (lf 87970662170764)) (node (lf 102816619585683) (lf 8265069170114444247064) (lf 102816619585683) (lf 102816619585683)) (node (lf 117112149942421) (lf 9150548936441364922432) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880247) (lf 1062970465587028060) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094462613) (lf 1008913530189774888) (lf 107757508788284) (lf 101715094462613)) (node (lf 136902151184537) (lf 136347495530524) (lf 136902151184537) (lf 136902151184537)) (node (lf 123160135155924) (lf 115461539487826) (lf 123160135155924) (lf 123160135155924)) (node (lf 974959) (lf 134149546344456) (lf 974959) (lf 974959)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 91262686642212) (lf 13221568645)) (node (lf 417827) (lf 7822176171160722800656) (lf 417827) (lf 417827)) (node (lf 15637979273) (lf 7084369475098456277038) (lf 15637979273) (lf 15637979273)) (node (lf 1908841) (lf 778276) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559947) (lf 3539279) (lf 11140464678) (lf 15944059559947)) (node (lf 15772016811) (lf 83571205439512) (lf 15772016811) (lf 15772016811)) (node (lf 44535523155985) (lf 8043744286519220420662) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577380158383141290032) (lf 1044942878508122180) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 12013756563) (lf 3416479) (lf 13556596784) (lf 12013756563)) (node (lf 65424633258023) (lf 819747494782369820) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 1117009263874179148) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 74770817515528) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959644179) (lf 105558217064483) (lf 14764703804) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 1008926169741606940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695200) (lf 909832137216704520) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 1062926485121531916) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355901063) (lf 3244337) (lf 5369102372) (lf 13355901063)) (node (lf 127005338443943) (lf 7084369458605781860368) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291233317385788735498) (lf 8043645202929371578414) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 909832139498405930) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301985295) (lf 3391835) (lf 9002893904764476096550) (lf 5301985295)) (node (lf 91277957943850287122169870) (lf 9150368770466037219352) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438020455122562727954) (lf 1116994970222952506) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9224480056519836713138) (lf 13556768842) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235077) (lf 864770297789153296) (lf 1099005860212703280) (lf 117108257235077)) (node (lf 9076653869361651826838) (lf 963865983540641820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 954876379022393422) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 9127198728) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280076) (lf 107215269625920) (lf 120959433146436) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 7084369471799921393704) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 76972189581324) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 111060070252556) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3375377) (lf 765693305882492948) (lf 1106053)) (node (lf 1269903) (lf 6420151563962208682000) (lf 14093533264) (lf 1269903)) (node (lf 1728707) (lf 9150449844055423057960) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 828743701672427540) (lf 7852630117) (lf 7852630117))) (node (node (lf 84122371432581) (lf 3375425) (lf 134148203708452) (lf 84122371432581)) (node (lf 57727112241161) (lf 79173159321616) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132727140421) (lf 8265105211006091182126) (lf 51132727140421) (lf 51132727140421)) (node (lf 13429788191944845590604) (lf 860288695843356722) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 44533509398537) (lf 3309929) (lf 11945787440) (lf 44533509398537)) (node (lf 63225610002451) (lf 8265006119719660945432) (lf 63225610002451) (lf 63225610002451)) (node (lf 46734814781461) (lf 7822347334334842257472) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147507) (lf 15570821224) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429642887) (lf 107215269134364) (lf 909828285167910968) (lf 14429642887)) (node (lf 136902151184567) (lf 927847081589604380) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555767837) (lf 1117010363654537302) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419772) (lf 8560172030501967134728) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 872488965) (lf 3375389) (lf 909808493958610964) (lf 872488965)) (node (lf 6509830161) (lf 79169937702928) (lf 134155183489116) (lf 6509830161)) (node (lf 12027736546106338197510) (lf 9150539916047970631720) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274535) (lf 6375735332) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033517067) (lf 3260743) (lf 14093533220) (lf 5033517067)) (node (lf 101166412513416) (lf 1008885489690476560) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929432590) (lf 864791192335286326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449944145) (lf 1564732) (lf 7449944145) (lf 7449944145))) (node (node (lf 1543675923) (lf 3252619) (lf 127550328635440) (lf 1543675923)) (node (lf 12416606357) (lf 9150539907251877609496) (lf 12416606357) (lf 12416606357)) (node (lf 134705007206549) (lf 9150593972437638709312) (lf 134705007206549) (lf 134705007206549)) (node (lf 9150697582724241866934) (lf 6789032397843495747592) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101715094446217) (lf 1116999921246863400) (lf 1062957271447273532) (lf 101715094446217)) (node (lf 33539064487979) (lf 981897974504865820) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 860264503768612872) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 9003056017858387312648) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1105927) (lf 3227943) (lf 11140382756) (lf 1105927)) (node (lf 1315073083908046852) (lf 756683910557270032) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 15570878600) (lf 9150404811357684154414) (lf 15570878600) (lf 15570878600)) (node (lf 8121032745) (lf 127550328922148) (lf 8121032745) (lf 8121032745))) (node (node (lf 9887797105876965343236) (lf 3162451) (lf 101166210285606) (lf 9887797105876965343236)) (node (lf 8633913991695749628042) (lf 7084306412609045069848) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510223437) (lf 1008906380411404342) (lf 6510223437) (lf 6510223437)) (node (lf 8255332435) (lf 1098986074036666436) (lf 8255332435) (lf 8255332435))) (node (node (lf 1220629) (lf 3539325) (lf 655408) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 927833887449874460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951382) (lf 1117010363385823308) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283577) (lf 990866690986508296) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111115) (lf 927847087293972544) (lf 1062977062656868412) (lf 14698111115)) (node (lf 68723839311901) (lf 136347764326428) (lf 68723839311901) (lf 68723839311901)) (node (lf 140752589668572) (lf 12818907144) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658067553) (lf 7453313345080875483148) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13745036271623) (lf 3309875) (lf 134148203610148) (lf 13745036271623)) (node (lf 127005875364007) (lf 837748700628860944) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314768011) (lf 927837185985052718) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846266603) (lf 1062942977796333610) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892722831) (lf 3318163) (lf 1044926379995037734) (lf 13892722831)) (node (lf 855780147877691534) (lf 7600878297068635340824) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211795902611) (lf 927843786141843514) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727329415253) (lf 1062960575552520266) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237015) (lf 954870333050617872) (lf 945853783786258482) (lf 1237015)) (node (lf 35737953558553) (lf 95665833492508) (lf 35737953558553) (lf 35737953558553)) (node (lf 8191345281055680184474) (lf 963883578277150798) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 828737102253850632) (lf 16846315739) (lf 16846315739))) (node (node (lf 270359) (lf 117658683621452) (lf 8560280149878373056580) (lf 270359)) (node (lf 96718788228421268288241696) (lf 7896026211044618059816) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 882810539720867852) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 1062926485121794060) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3490065) (lf 81369229557780) (lf 1597573)) (node (lf 1564815) (lf 684626313297985552) (lf 15570108496) (lf 1564815)) (node (lf 11953940561512599404548) (lf 963862685006004264) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564517) (lf 909832138022010900) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268778629) (lf 3506497) (lf 1044942872669356068) (lf 10268778629)) (node (lf 31338833158153) (lf 8265069165716397735952) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132727140365) (lf 1116988373421981742) (lf 51132727140365) (lf 51132727140365)) (node (lf 909415) (lf 1044940128856637490) (lf 909415) (lf 909415))) (node (node (lf 82209907429036952849072140) (lf 3285391) (lf 909828284765110320) (lf 82209907429036952849072140)) (node (lf 11289920813158002606098) (lf 954846689524023320) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327672045589) (lf 9150512907644345892928) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986896951) (lf 15838576735) (lf 7986896951) (lf 7986896951))) (node (node (lf 31337759285257) (lf 113260637044764) (lf 990893079265935416) (lf 31337759285257)) (node (lf 12953526441) (lf 1008911876090232860) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556749) (lf 1117015861212676192) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792886373586534460) (lf 111059801817096) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 990873288056635412) (lf 1409392645)) (node (lf 15100813465) (lf 1008885487810871312) (lf 8707908158857985982556) (lf 15100813465)) (node (lf 13893165191) (lf 9150548923247225389096) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 107764957872164) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 3244363) (lf 16375513124) (lf 13624254603)) (node (lf 127555698237576) (lf 837753097467166744) (lf 127555698237576) (lf 127555698237576)) (node (lf 131405532684431) (lf 1116992771199696950) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315726385) (lf 909834889686761540) (lf 7315726385) (lf 7315726385))) (node (node (lf 3422740499) (lf 3449251) (lf 107757508788272) (lf 3422740499)) (node (lf 12349489300) (lf 9150548914451132366872) (lf 12349489300) (lf 12349489300)) (node (lf 1098999269653364884) (lf 963883575726948428) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926621122665) (lf 7231790284410349322248) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 828750302635278484) (lf 864786790463569966) (lf 13556596796) (lf 828750302635278484)) (node (lf 94905178124558541550665754) (lf 963886874261880860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 860280996443275272) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 828739301008506892) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 93463857414180) (lf 4765048839)) (node (lf 1315106069256880132) (lf 783705505100316688) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 58829174317131) (lf 7822257252446690033710) (lf 58829174317131) (lf 58829174317131)) (node (lf 15638257833) (lf 828753597277077542) (lf 15638257833) (lf 15638257833))) (node (node (lf 79174300680324) (lf 3391829) (lf 11140562982) (lf 79174300680324)) (node (lf 15839084684) (lf 8264898033328603856920) (lf 15839084684) (lf 15839084684)) (node (lf 12396644407632502292496) (lf 7822284280641524072506) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16846332147) (lf 13288333382) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 3441023) (lf 14093533232) (lf 46731190542357)) (node (lf 101717107859607) (lf 1116985074618007580) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 119855089664076) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 7453232278088559411208) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51131384569883) (lf 963875884313002048) (lf 8707773037675025088580) (lf 51131384569883)) (node (lf 532543) (lf 783718699239850024) (lf 532543) (lf 532543)) (node (lf 140752589668512) (lf 990866691188293640) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658034753) (lf 76971183144972) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 22541666230281) (lf 3473719) (lf 101160438923300) (lf 22541666230281)) (node (lf 8486322021408760414342) (lf 7822284257551779889168) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173196812426) (lf 1008901980485681198) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943787) (lf 107764957872176) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 3473761) (lf 882798990016774186) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 9150404799263056248856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953375891) (lf 9150548933142830039098) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724918087124272316500) (lf 1826896) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5838675991) (lf 83567984271384) (lf 101160438956088) (lf 5838675991)) (node (lf 66524279136281) (lf 927841584031383580) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 9150593980134220103758) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 8560117987306438590472) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 954876381639639118) (lf 9003074065242245660740) (lf 221199)) (node (lf 106115624272032) (lf 7084387486198430908456) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990891) (lf 909804096918732812) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 134149814779916) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 801722102901522452) (lf 1597575)) (node (lf 2214830105) (lf 8043465042451602014224) (lf 1099008059235991632) (lf 2214830105)) (node (lf 14295801989) (lf 92367298854952) (lf 14295801989) (lf 14295801989)) (node (lf 15638241477) (lf 9932890132) (lf 15638241477) (lf 15638241477))) (node (node (lf 11342651529) (lf 3195205) (lf 111056043720740) (lf 11342651529)) (node (lf 57728186064937) (lf 8265096187314162008080) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551661581) (lf 837769594571014198) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 12819300408) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520417976457) (lf 3457393) (lf 990893079265738800) (lf 88520417976457)) (node (lf 16308953267) (lf 1116976278525280280) (lf 16308953267) (lf 16308953267)) (node (lf 121510330785989) (lf 9150539929242110165056) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130791) (lf 16376389748) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428896601853558792) (lf 92364077334563) (lf 127555697705016) (lf 10330428896601853558792)) (node (lf 16711622825) (lf 116553870311452) (lf 16711622825) (lf 16711622825)) (node (lf 105181121531399715726983244) (lf 105015709261880) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1056863) (lf 9002956938666584981512) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 129752305074196) (lf 4630683653)) (node (lf 1008911880453030032) (lf 6862945479326081286160) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8486466157489704943750) (lf 981877086065737768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 111057050353700) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624369291) (lf 3359055) (lf 1099008059235991588) (lf 13624369291)) (node (lf 10994736874783047434250) (lf 954846689523630104) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998018190) (lf 8265069186607118663734) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380159482921549872) (lf 13154902084) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 12013707411) (lf 3187075) (lf 1062957271447273520) (lf 12013707411)) (node (lf 16376070292) (lf 9150593950447406153752) (lf 16376070292) (lf 16376070292)) (node (lf 1761367) (lf 113258019799116) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 9002677715489687502856) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269787) (lf 878307492667850806) (lf 129749620490300) (lf 1269787)) (node (lf 855786745484361882) (lf 981902372551442460) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827023) (lf 860288693024784392) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 828739301008605196) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355786375) (lf 3326251) (lf 4026925092) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 8043564121643404345360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918146) (lf 864786791067549742) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712016041) (lf 14966636582) (lf 16712016041) (lf 16712016041))) (node (node (lf 3154255887) (lf 3424599) (lf 882796791798988838) (lf 3154255887)) (node (lf 1433647) (lf 7084333434206809341976) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 864793391358541882) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880243) (lf 1062958370959122502) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876947) (lf 756694357259911184) (lf 16375513136) (lf 10268876947)) (node (lf 135801968418967) (lf 864786790262095900) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510733439179) (lf 7896161339924160348238) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410180968632) (lf 8560036922513145774088) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 51131384569869) (lf 1008913531800387648) (lf 1044942872669454404) (lf 51131384569869)) (node (lf 1581247) (lf 8264925063722461151272) (lf 1581247) (lf 1581247)) (node (lf 942183) (lf 1098983321566609416) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 107761535320076) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9740061028098951421958) (lf 3359035) (lf 1062950674377408548) (lf 9740061028098951421958)) (node (lf 31338833174565) (lf 9150449830861283524624) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162635) (lf 8043708253324154880046) (lf 59928820162635) (lf 59928820162635)) (node (lf 9224444023324234301610) (lf 1564720) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9346855575561) (lf 3162467) (lf 882798990822244394) (lf 9346855575561)) (node (lf 4362477615) (lf 7822257240352062128152) (lf 4362477615) (lf 4362477615)) (node (lf 8929188018558074372242) (lf 1116994970491748410) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712114419) (lf 1044950575089516626) (lf 16712114419) (lf 16712114419))) (node (node (lf 5838921751) (lf 954846689523687448) (lf 1062950674377441336) (lf 5838921751)) (node (lf 66524279021593) (lf 864793387331960860) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555816989) (lf 963886876812034132) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019293) (lf 9127297032) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 778255) (lf 113260637421646) (lf 990902974870585418) (lf 778255)) (node (lf 1153027620231119008) (lf 9150422822457658785832) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990819) (lf 990868890211549196) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 81367887282196) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p39274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21a616282c708ed04ae49f8868824b04ac1038124a3ef0bec1828a548baf16e411e85d6a133426430b861323ed426684c860f2135412e14982872095478e8308281218906f60de91e10c2a487a0dec60f0c22478a0dcc1b9040a06f2986c14b0a050d361ed834ca6171fa444f52b987ae4ae2984c035082d4c1e205806301f210fa982c3511fdd4c0e8ed849b24294c06015925706520d9297fd1db093e3faa97ec0b708e54bee26a84c915054be644792f792a6218297ac5b10b92078c979c8f31063251c41852f1846a4bbe0c381baa5db1f642d88699095e4bae36292e9a4da22fa973c23925cb03b409452e38cea1aa213ac24904e9494e05b84749fdf09249294fe5a2a612148a24fdd9fca47847ee91d29fcb3f9424384851fdd3f96900849f1fc94b8633c847508e2008c3b78602a5bf0a048554f959f123e742428f9487ff0f7c1ff52dd8c3a1d4433052db83ee045a96cc40b047204a403180ef087d4b5e11c812aa5ab07142ae4fdd891a12147ee52d38d360bec36252d18d36096c17452778b7e03e493b52cf816e11da966c76f09e215c2965d2cb23c212747f752cb893612847ee4fed9fda487424f91dca59303b409252c78b6208c495c85c92587225c47cc8fb11f14b061ed836d25714afe11c8128a57308c41f952b787b6096c34d82e903f60d3a95ac04924f600aa959c5bb07c21ddc3e352a386f20dcc65042558c1a095248ac23303751ff614087f9a4961fd603d87f190861fa64a087fc84af18143f4919f0c3e41e48c282410082095c8bc88490ff2229442387f5125221143f889150fd2467c30f9185080241e4020861d2346186c8d086050f0e4acc20d868f254619948c852b38fd2467c30e91a30c3e461430d91a10c0a17ac2f38485256a126c8c8919d254611dc95d855f0d96466a958c23b11531f8c942475f8482210412a475b8ebe1ec43ad47e98fd222a2953d0fb10894a9646d895310491fa63f484110c8e1142951c5190a261434810919d233605049535297805e126408580ce8fd31fa495291a10c46461494b92b125464672958c49d09064aca951c605254a468495f9079223a4a8c42487f9114a188c8c284010fd2008495891a3256e46449538418a56f4a948d092970c464614954c47b23294a9e2f585e90a0a14349545297a54a4a5c8d052a3852a492a94bc6052562468c3f48623230a4a5c45287f9109241e412092bf256d4a5e2008417082600ec2828fd301664a8a3f4c7e9115109461208250909b090495347e9a5824ac48d185eb0bce4ae442087e9119e213402180451fa64084243849d0a3246448ce929708ed213695c88490ff2229483c80410802213495891a30c0a17b42f5802b2586408428c8418a58b121c8c852c390921fe445284012562468c30281412336143420c52b9a57241e2960d0790082100412092b123461814960804520424b0c94f52c1a0f20104120884d2562468c30285ed0bd600ac96092c3914a1fe442492b6a583100494f841b204214340a0919aa57f188c83c8041230921364269079008222a68c28623254a4682426c84d115241e295ec8a121f724bc48a48a980ba433c121860505060952426d079009e017c8c588410fd2213402e90cf048618b4141825f115243ec170911c9153017c8c5862d10821fa402788490ff2229445484030c0a4a948d0862305a246147e9842f082e129c243927f23214aee3c386f8a56318848d092b120f218948c292b98082181495c52b7a56e095295cd24b256f0a5488e52b5890a127c959d191016e3f4a958c8490ff2229483c8625230a01042008605082e12448ca52af8fea24a437c52ad8e5a06441b252ab8482095a954d19b0abe1402459c8b3127e2272953c03904ad4a9635b911c84a700ec122861904a54a8e200929f204200840088e9f1d46105c01d80351fa63dcc058816d254306ac0d2821aa53f185401f851908354a76288813502b94a6e30b8256a5331cb40c8854ea52f15542af919b080e1b2c09a84e6a52b0574949c847103f245c40f52918e8e1d343e3528f82ee1c4c946c1a10e864a2e41588fb12754a26103820505ea1efc1b3528787b605d438a834f0e8621cc4a98930a50b16e42eb527f881a49fa941c63905520d5c0328276a5031994244868ea4ff19f40608474a4fb1dd41e0527b827a04ec10d52798066041483452778d4e12f293ac3e50d4e0bd2939c3e505e549c62df86a7098149be2df84bc916323bc458526d92a62462935c93f116549a63f488a88a6310242984857927e215a45ac8ab1169499e0c3821a91a71fd446952658c5a10ba486c6510fdb1fb4486486d8fea21b2455c7ed1155244e459893f1225498e3e686c48a631894298842085df0f9417752618fa61cfa92fc93f109921ae435892f10b1497608d925b91ee49664908814831f062c0c7802aa4af06340c4802aa4ab16ec07780eb005613cc2b8856f0cf211d20c0c183030200aa1fec3df07f9494e0348276a4a321fc4a9894287e30f5c1f84085810a0244015524f8f6e1ecc16282f2a49b092400f85f304f1492e1208252a4931edc3d782c90789490e9218969060226e2923c2ff0612294a922d2450d721ad48975245a2621aec8e7524385fe0c244b2524180c2019410d523f85fe0c24531523d8096108291dcff5093a48b291cc23107dd) (ReplayFast.packedGroup 6 0x139620384e4885b100c216442f880610ba271c40709c513a620384e88abb16cc2ae44ad8b6e12b241dc89b1075226644d8898910f226c443487b913621ea416c89b1059206644d8818840323ec100483591f620d245ec8fb1179231647d88c4911b23ec475481791f6205a415c8fb1055222e446888a90972234425480d911a2032400c88d100121c64468870801b23bc006480b91de202a48fc921123d230e49088c290cb248443248df926e237a494c9471289239e4a388e691af251c46b48bb928e22ea440c947110124164a989048fef254c3fb48e592a6239246dc95311b522fe4a988be90ff254c43f487392a621ca48bc917125123b648b88ec9113245c44448cd925e233245bc92f116d219e4978866900f24bc40348cb9282232a43ec94110f923fe49f88fe8fcf24fc3f348cf927e233a3d6c9590f5925564ae87ac92a325543d6490992b61eb2483c9570f5924164a887ac8bc724142f149019202178a47fc8ff0bc520fe48485e2907b241c2f14201907a080241dc83f040120e641d82008fef20e4100400d8fee00323f9c7f300191fbe3f7800c8fd71fac00647e78fce00329c6c04d0a5a10821ddc3d907750ece1ec83b2876f0f641db43b987b20ee22adc5b30ab515062da85408a8716d42a145458b6a1512255c5b7095512be2db84ae88c310142304465880a119222fc40508bd139e20384e6a71716c42e345c38b62170a2e2c5b10b894dee204937aa49308c492445d38b72174a9a7c249269d48f6204923ca65716f4995535d84964d729abc40f26ad4c163219304a63708bc98d52b98fba4ae2993c66b264d4c7e11c931ea5fb103497e530d8dca4c32967c40d259d4a7e200929e909b184c4265253881a494a966c5bb259949f61f0927c85e30f9417842f787ca0bda260c5bf09814dde206923c8adb16ec2b644218812108223cc40d08f111ce206847288e3103423844bb8b7e12ea25cc5bf097112fe2df84be86c70f8c1b1436787c60d9a1b4c3e306d113ee20784fa878f0f841e343c187c20f021dfc3e1077d09de124827684e709241394279849209e2281c40f0a0513f620784fc84e3092413845538b7a154a2a8c5bd0aa1153e2de854e86c30f8c1b0436587c60d92927c0f1249d0cb6126832c859f092c167443f881610fa23ac40d08e911de20684768a03103c280454b8b7a152a2a6c5bd0a990fe61ef83f887ef0f7c1fb45758b7615d22b8c5bb0ae115be2dd856e8ae716ec2b945d18b7217422e7c5b90b9d17562dc85d4a6b7102c9bb52fb872a4bea9a6c40f26991806300935aa53316f494c52ad87c64ab2941c249250514c60268530924f249c37b5389833a4e1e47a8827926e209a179c27104ee18f41795385807e1062471c8fb11c521d649b8874a70708cc09453818dee403620c88a512554026804900ca6ff2084495537d80c24dd413a537b8c4610829bcc23703754dde0348643087d4dd607a80f10055106620084188be717cc00f8274a5f70f8c391818506c949262d887dd0b8d438626792faa0770734924500ba0161444286902aa01740ec28c91e489ff103c27f5009a012402c28c90e0a01314442869008a6e7061c879537184460f249b7c1c303c94db611288fd03ca20de44d8836a6bf08c49af45cb8b62172a9b5d1e9207a1454915536991ea24d649b893495d716c4112858f0b8d2b2e5759369159e0dc4565536986fa0ddc5f34aeb86fe0dd41bd8aeaa6cf18e4330536580ba4d6602280a090b3100401f815b10b2106227fc6e509fd32b66569358a1e716f439484390aa1439e2de884f269e1ca42a8500da01a43cc28790e6a6c708dc0db44ff829613fa9b0cb1f0196288a9afc5b10fba171c96183f0a6bb103433e8602a6b717cc00f827687870f841e145d3846e174a42fc667014e178c15f8909111a217a656ccad06f20dbc5f94cad981e0dcc656535995ee2b641b68b10a6af05042805355802e007c0505353803602829a8c1cd07894d3e02e8276a69b16ec2de84faa697190431e87c6a6930b0c1e04317848e0c5a9a3c3e914fe4d161808c6aa687103c0a084fea683342c5d383c919cd4cfe20784fe921f18b402a865100fa243c3ffc8ef0ffd4b46124863904e50fee1ef823507f549b606f83db0d361f6426a92d10d8a21869368860a67b037c17443c587c20f1217ac3e505e94cee3058650a673091405382baa66f0bc499ac6a50d42180a20ac40108294cce3058418a6634cc47b0810b1f7d4cc6086810f1e5d4cbe3dc87af0eb94cb63e68790a657061c2a75329840608340da5327848a02bc16053258c22106a452c8ef11493fbe101820d0375240e09a803d0a224a6c949815a904323bc4104859914e208e4468822909f190c7f744bd8b7203bc25e481587be1f8c11e83fa875b135411787d90b621a6c1ee80df075a23c447b8953124220e44308951102a247c99182e9022e046436186c5057218bc02980a7005e199c30382c110ba2164477892f0fee240c427800d0bc609840bc871704021eb40df876107894c8e34d83dd0602037c17353218f9a1d9c34685850f261b0c4a2894712354c7e0768126a63b1f441f7531b8b621f6426a85c8a63308e41fe5317880212443088416a62b215c4205313881616fc2de843ea62308ec97245d78fc6175a987c74b0ea61f1a90fc0af057d)) (q (ReplayFast.packedGroup 6 0x45aa7bc2c3078953d60bf871b040221e41a654f381ea09b417a54f182c2059c0155427845e509c08c54ef89d6153aa76c05304c1533e35394cea73b1da49ce54eb844a133ca2654e98ece1e4aa73c3010d8553960d0882b10f1538ea6081e4a9c31a349fe54dfa9ba2f2c2ce8d58a9bb16542c88ba6a9b706241b054d9918623daa6bc1910aa153569c5939b0f214fb63e793eca9a74dd417a54d18d261b1aa67c0f905e94e4e38d834c811302240dd81b902ce0602044c089012a06049c9802aa99b072c10d54cb8fc61752a64c7af0f6615cca63c20f24dd53161c583ff29631ec43d994b0a9874fec0f354c1906a22129fec1c30ed24ff40f352d591ee1e8c96a54bfa7f61e42a5ec2c524e552ee0c3931ca9730c341b254b7841e15caa5ac7ed120152ce13182f105de1efca5754b184c60bd4a57c21306cd52b62759298900b22ac40254ab85864eae07c93aaa9530b04029885d801a2172a53c06d04b2529632382b4a947021c01554a180964deaa4fc77505960f12a2fc3e128bd01660228059005552768e690250a3246a2a4dc059014152669cd938aa92f083c0945495904e224c1f95493886e12eaa48cf8521b60a048465467844a055ca338aeaa91f213c22753c984624f22a46c0e9024d522e0e883c29fcb3f9489b548991be23d2a43d3ad0959521621984489f373e6c7a582831eb1520e0ab81e2a903239c479547f87e2079ca3ec835112d51ee0708116a8f350a420c54778d1a4cf2a3ac207250951cea2582c307fa080c1039442a8e31eeca00546f91b623c42e547f382e605c418b886d0fe551b615c943d838650f2a35c1870aa150f61e6943ca8d305d40d048c191ce2302a33d3870345519621184aea8c71154a30c69d0959517e3b883c30dbf1b7c3e3545d8ca2516e3f68842a8b31ecc17a5457912e23e42e554558eea0f1299ec0df0d364cf2a29c1c30792079aa28c3cf0fa20fc29d6d3ad022d513e06f82fd022d51362ca87cf0b91512e16187af0f660f14a24c20f2801511e47b891f24b223c497b830701be1a6c969895d051e0462a22c2b926450eb618083aca8875004a20c7bb078950fe0e1943d8ed20ee2933c5bd24cd50ee3e8943987e250de3c9943592522242a19c7e328311b1e06c81f70d8d50c69db86c2a85f172c9c381a0a73b1f649ce931aa7ff1f6c9ff542d80da0964159542b83ee5022a14c84b114d509e92d85ca8123024406a8124a84b0fbc9da81a0a847495c1b35421813a0492a0fc0e7095d50763bb8574a83709641a75419846a0e8c1ff541782ae0672a0ac0d501a600aaa09c5750ae613ac2d654118e3605fc2a2540f89aa0c249e4540d830a0d929e1c6992785502e02480d6a8130fc49e78116a80f03ac09454058d360bfc9ff540381da50061619272a7ff4f549de86c2a7c31a343e6859d038a1d9c22a879327c215729fec79327f720dc4a753f981de04a2963d2c703cd4fde15c82d6a7eb081c10981b4a7e706141b353f1886a180a9f7c05d04e94fb69ce85c8a5b74b6c0f353eb8c7209d29f4c17703414f9e34c84ac8247083c09153e5838a16249f1c7670ab94f86446894ca7bf2134953868ea7bb10cc25d53db82ae07929ecc433097e4f5e3df85508d8f0ee415c92728d831b1c3ce86c0a7ab088c9e9c7db07e14f463c987a30d854f3e40b8896a79b03b493953cb8fba0fc29e4c7dd07e24f1e96185c8a78b06140db53c381c212b29e0c91f0d893f062488fc0a77f079c97985c8a77b226449253bb847617529dcc23b25094ede9d785caa76b20ac44b53b3838a1d9c26d855aa7631a6436253af91f2248a9d6c8bf101d4eae3539272a7531a7417453a78572031434082d6a74b046440c86c4a747234c4514927919e249a9d0c7670ab54e7e2439092a73b1e4c9cdc92911e54e6698d9397a4b604629cac8a510794e4e0b081b6a72305dc0ce538f920a23c202cc05900b6086a9c0c00d10794df630d8660a4bb135492e931aa6930804484533d822e1b0c40cc81912494cde00c80a0a66718549c045e3922e178a992c61b26cd4c762198550a6131d9c49f530181c2046297ac7cf25db16549c552e181e20bba96ac91f0d85221e44388fca5970ae41dc52c7818a0492960c7910c1e1e4a1d6c3e107594ade30a875ea4ab03a492a485f848a217a94dc3e326010bce12482f2a5130f9499b5287844a4bd2936c2fb256d1ff601987fca4cb09249be50e78492439a91cd00b23d9478e183926ca097412c8f145c78faa171a90fc3d7258d47de1bb92869fdb4b2c7f64cad89924bb2565c035266525761ee933c92b70f949a44959959632b24abc30723ed254e1eb931c92070904481494788024c924a2c40126112506335921e90d31034434493f8b664b5249bc209251124be2019264924300f494d48fb8c2e4aaa12ac24104a923be3ee92c091d710349704313848e0c4a127c241049d0fce1eb83f285cf0f7417342bd848a0af2160c24505810afe12282be88cf101423345c98b621722215c403085510c62018430869f0f6c1a742618486098212fc24304bd0ba61ee82e888c71014231434b87b60d2a1a4c3db06910ed61ec83b485cb0f7417242bb848a0aea18cc24706310c56123831491370f5c91c43ef87ae0fba1f6c3d707d90fae1eb83ea882f100420b44138802104a20dc4010835) (q (ReplayFast.packedGroup 6 0x184c95592a72501568e00c80d6ab4351f40f2559f8c3e4e32aced4792555566e2af92ceab331a6c483558f8c4a563aacbc87910560672acac3e307ca0f7cac9cc4706ee2b7aac8c6d90e15563e295923cab1b0f841f1958b82961b9419655898ce21a42ac3c61f2479561606293f6ab07093cabf80ce8007000c00282c110d60c629bfc15b26fe1bdaac0c0a701a155fe4038844aafb49bc21f557b8c5a01542185579813e06ea949c03d02b64a4c92555778c5a4ceaabad2ab0dee55ce48b8846aae3011c210556f8d9a1bdaab6c6d926ad55ae3db87c10ea955a61f183e52acf017413854e78d36539aab2c3d90ed22412ab1c873111d50263ed822d06125022ab0c89912a91b8e125824905e11b7e37186deaabf1da43c954bd80564dd4a5e555d807a093aaadc0cb0442079aaacd27305ea0b1c1338602aaaf1ec42a85555a50a554e103926eaaa308342ba546181ce5182aa7d26f097e11a49f8554d830e06d2aa5c7d50e7d550e38981770a8954d611a83f6a9ab00cc14b861700fa1fc63f8924aa9971f3ca6a543f8fbe1d629e7c0e901d600aa047c08f010600aa95ad3cf07e548a60e18769076d483611e94caa39f1cac1b450458f9e15f42e44fad845e132ca3d4ccf8e3605fc1a74c9d874a32721a5c23901da0d2ca9a92728c0316540f343bb82ee1c4c2a1434b847241f407682b92a6254dc12c834b0c0251cc2eb83fd07ee1f241cc83830776365c3468d5887770eec3468ba519ca32d458e83cd287e33ec5e5c87511050eee5a083bb188518061a5823920fa03b498f95372a62092c06283df05a251cc2eb83fd07ee1f243d787b507320e0c300884f199e4b9c02e934f2a865434a0a92b50c7221a45e581450c9e48a48e78fad208a48342ab81dd178d3e168468f85052644c2667cc43199e2b5aaa4c59d27f942ee4408950999f2d545fe821f27fa167460d43bb8c9e333a1a5c23920fa03b498f953705da54c406283bb2a020e6485d822506962b6c3e78595246e4ff4a008accaa8b212c41f52378d1a2b421a5d2370fb242ec112950107060e641b5823920fa0eec076931f2a6e096415c80c528e65474aa28b4315f22c0c590864f0e2a070c26785c9250e23d40a78875126a0d2c39e9547861a1ba419e55458d1a33dc57e5237a176089411c80ed263e54dca9895010706213c300839920fa0eec2e080c507be1f641fe87af0f6a51cca8e953b0c9e3eb431c934f25cd3eb616892370b523eb4aa1c24b01da0174a86941524fe05140e58574aa772d0c9fe8b00a17754041c18399047241f41dd80ed2a6e54c4a9d83fd158e1f244278ac5156a0f6c38a90bb158a193c2d8947315762adc267876922ca1a64a868abca2cb1af448f87aca1771a3455d4fada2ca3eb414990baaa7754041cc823920fa0eeca988ab0aa0308e41fb54e1852e41b2a6ec61908314e6e9cd8796a0fb0e6c64ec7e107fd0eeea70907d07761f3c115823901da4c7c05a953704b254c415c824b018a0354a3994dd07fa0fdc3d883830c02213c64e8ba716f6133c0ba85c911ea21d41a7871b2a662f0a64ed4dd045632743468ce719ef070c1e69500993b1f3c11593fd19ce3274a75817511ea21d41a7871b2a6633da9fec3cd27f95406a80943ea9c308e41b583f6a0fb08e4a7083f69eef3ddca9d907d05264482a9dc2a1053641727bbcf611eee0a547a254e1877608ac11c80ed263e54dc12c9531057203141b583832a76538411c80ed2a6e0bb4a00553b845605d467d88791056068403692e6a9c31f3ca9d8be517d22d1c2c883cd29c154eeaa195450c9e54eaaa2cc9b079a2dd2a9dc7cf0b22133c346938b11ea23dc49a891f2a761d0aaa1c64f2a862dd45b88591099e1a343b493ecaa871f3c2ca938b11ea23c4479893510fe24a43a1943f0f42326c3468792aa83221c9c5553b8f4e1af21ddd53b077554fe2e58cfb2a7b21ec47e553b84721f241fe43bb847203b4a9b825907760e0c1fb5539a4ae00ac18e8364aa6f0bd4a9ac7b307f9334619083c287774c7ca9880ed04720ff43d982f525ce01b4427950d07ee0dac3f082b9018a51cc66883bb099e132469f4cd199a235746bd8175098a50baa99c18f0aa10eee11585cb11ea23c443a893510fe33ec5fa8c9f16fa32e40e1864f0b261d143a192870dd21e840a7833d061a0eeaa98c2392a594ad605a824b256954be38a83770e79333e8fb8cceaa5b0e5c1fb552186ee5482a89c18f0a9d33ee1bb81750e2a0d3a5e5ccfb1b2e2f2c1e69512aa0b070c1e687692a094ec632793b0aa570f643b48699120954a60c88552aa4f1d9c9f6552584560682a91c7130e7d54860ba9514828b05240a2821a979316442c9857b1791547e275854aaa3b54742c88595157554765908593158d546e0b1802aaa3316442c9858b1779545e0ba8177196554563ea942f845650baa89cd771b2e36445e593e11ab12ab6a898aad09862a62a89c4d1098e35daa88c4cf2a1f132469e550d8d4e03e425f550b88861104159539382fe4e4aa84c44308820ada1dcc3b92a0f220444853cb84624f2aa82c87f0771540ea818aad099e2a32a81c4d509a63562a80d4c103cd4b562ce868d0f9a0894267944d25aa4fb2a7fc2210f9a032ca3b52db8442205c41a92daa9f7032c11084d129f553f60708221099653eea2694f9a4b6) (ReplayFast.packedGroup 6 0x37ce72d802d061e0f8c1f28df31dab1794752c5ef0d213a6672d802d061e39146ec862d0082492c42487ff108249a43408e991c3a3a9418883351bbd3a9675283e307ca017413c85f11da237d419c4ed187c20f8c765c13f06593a966fa8dde9d331f4c02a8daf00f610bc2188193044e133434c88611d2e0df4aca4e9782ee548c742d28b0339218618094e710c2257273cc3090602318a730c7890df139061b68cc49c2f19c49294df58c420f8c1f283350e1617c46f9c27304f2017415b4ddb8c421c2a6ecc0411c2e492a6d7c05500f91a1e16894b51be6121c7684311854e55a2187c30f1b5e3b1a187c30f0d0e37d478783111ca201046ec8ddb2ad20a9c13d8ea524961ce470bc8430fda55da6ecc0410c5a1b34123840100aa0a6cad78ed524d223fc20c8417085e144c28684a708ae3c947818eef0abe56aa188cf0f1c8a1b341f083e307ca0c4413d829b04e209ccab495c5003217bc33382cf1b6d1a1e18786871c9a3a5c020958d1baa3bfc13d8e168d0f1004ad98dd91c723a4476e8241008256346ea8ed304f61b2c286924b1082212442388a5122e2b2c4a386f92b861a1c47f4dd99cc256346ea827b1bb2394478180411c2f14346f5d479249537666ea827b2b1a18b420083e107c60f941888e410d9614346ec82790bde17c41968021027e0b3c7038e2b007e091433393950831376620083e107c60f940278019003601741968db30bee2b2c167889d1c5609146ec4dd587c20f8c1f2827104e6006c70b431180820904316840124964adc4248843114a1fb420c84172aee1bb434288fe861f56cc1f083e307ca0c3c6ea8e610622006c02e832d0be21b6c1398ecf1dc2377c72a8f2d04f600d46f543119cc20c446d7cecb0d6e39da188c3e107c60f9413c85f1065a04fc138827b2b1a56cc73c83111c723b4c6d78e149cf339447818e271b5f010412a842b8a1e51e2188c3e107c60f9413c85f1065a008431485ef04e209ec18884010482010412a88411092521c93488a52b82106420b8e790d0a11d46d788ff094e13742154e619d321adc7384deba90e492a6eacec71c9a3cac74b80412b1a0ccc77f8e230a1e5672187c30f1e1d372e05a82ce861f0c3cadd8ebf1e2a570473c94b51b96199c35b8e609b97570473c95c50d921b4c02083e307ca36bc13d827104e655a46e380190bde372c9348477113a157c20b849b1ba936be02083e307ca37ac6e5924b1092229420b84190936127c2828dd52b7a36ba6f5c04107c60f9402e82790bde492c42488a50d6e39f420b849b093e3a14acd8deaab8b570402084012b86091c480883f1156212c6e3827b04a9371ead983e307ca09c41399569009e00642f78dc51b8e11d4253892eab8756cc1f183e50c5218b413c805d1b8957062428041255656fe42488a5082d56ee72883118d6e38b2187c2472b660f841f183e52b7609ec14d827104e638dc71c8e551ca2013c00c85ef0be218a42008035059e38ac333830f1c7a11d4253892f24d222ac44e8901128a1b4cadf8e40861f199c200824707c20f8c24280af082e227447f87e706220c3c64d55bb9bea56ec72255bf87c60f9424d849f1c96379429095bd8abe02dc2808477003617bc13c5487806a21244528945262e127c2429486ab773afc76a95bb12893b560198ed4ab7700cc78a8491093e121412a948780aa210442492690ffe24bc03e807b044e038435b86ab290d56be019884104a952d61f083e528bb19f406082ce9cf31adc73c4ed5ab5e229a6ecc62d080652d2016ce5b2b6600b4302861f0c4a188c1f283e30bca09cc13d827900ba0f842f38019059e17a400d832d1bb2013c7878ed507c20f941678e691c8a00cc78d82450c5a100ca2e8255108252d693488ff125e19ac33384a708ea3bbaa2ec6cd1d2937666ef8ddb1b8a37646d98db71b7a199c201862d04821b3447f884104a13bcea5a8650805b00b46e784471cfe3c3c35d8ef2805b00b4a2e55b9801e1082adbc3090602317aadacb1f1ccf399c65b55af90960952ad4c01308415176104806d042e0f941ef81291de639fc0878e9394e60bfc52b4e6786de0ddc6854e178be20cb2016c02d1cb5234e46988ae9c031834a2e82549beb56cc76a4ded80660952016c02d1de52ab63db83e30f820f7c5564de98b6e039c1004de194220dc450a4aad87561c1c3aa402dab660f843e2821707c60f9425f8aad0842003c0088013005a0134023804b04e209e413d85ef0be2195c1678475065a37842408e171da2399c6e38e3d1d26100c12280a700aa04ccad3955c9bc338046f08df31bda37d46d78de51bd2100c123813300aa02bc12a95a7801a2122556d5b307c20f8c1f295a92b4e56bcad595b5155a4b4431c82a904f2006400d84750bee0cb419d55b58f7a0844292852b0ae156bead78f0908fa3b92ad9c3e307ca56c6321806904f156bead395a9042a0f8c3e083e50a56147c2a7935b155a4b442238639055209e40278f1b1b9e387474f8e4529ab065ca6a4aad8f6e082494295a90f821d542279569013a0a9c55695ad9d3e3c6c39c8f0eab4f56a43de8211271a149c2b895ab1e12125c23e95ad2b4e37d2ad6c49508fa3bbaad5c3e307ca11c423985ef003209e2ad4c7c5042e0f8c1f284bf086a10dc13c55a788fa08443de85711dca569633892cea54f)))) (q (q (ReplayFast.packedGroup 6 0x37e472281371d7e0cdc19e8e950082186495588410256215c6db82bb1c1221ec3f68e270bce17dc70586b71c461d4438542bb875e369415e82bb0bc2002c18c4da59b4a00b26dbc0410c324aac420812b10ae00b40998db7075e0c642f082bd05c239fa6dbce6910f61fb42f385f71e2a1c2c3a88e7f0d6e3c3a6d2c2e11c15366e3eb873f1b330fcc56ec89912792b2e18c8871107d22d63eb83f2915f1a0416a481b8bce17dc3854137826e39123e0c7e7103504de09b86191d7d0956009802101ad04de09b8e1d04aa3afcac687c10a1e3be23e0c02d008222ba37bc12d0f81095675f813704aa1bdc70e8e9f2b1a0cc40208f1b1b523be4055924a8def00b413e8e0b005a09f437b8e8d066239ca37bc02d04fa0104ac692ab1cfa366c055c6cb0a2204d4203802d04860f544208849108e233c410891709ca139c94e815b0dee1be438981770ece16240e2821f0f961d0c947893b00a6223410087e701561572433c5110d964aea185c545084612fa09bc02d1da217dc19781371bde3a6c024827f04a22104422885710ce1fb47318eab005a22d407e8e7705c20fa418548b59cee1fb4731802d04860b844a08eb7085702dc06b4137865e0cccac6830d085622d409b48e186e20df456e48b5808251e447d4137808200b409b88af84fe37aa3f6c3e107ca372a215cf1b0a1a3be212ac02d050622bc020842b06660cbc12a88430fda00b431786471b8d10ae70e88af008200b414182552b1a10ac77c48af9cee1aec75d487b87c20f943398dca90c300841964459916a118a22bc30106122b7a200c6d9267d0ec63c592a6826f3aa41998e8e80f356fc925402d9cb60f8c1f2802d026e4b44155840100f2116475f83b1008200d46d943b187c60f9431c82790032003c96882ab10c238b472a83331c6238d41f483b108ae03f406b445787c60f9496882ab0c7209e471a83331c6236cc027827b07c20f7c03d8801114e115c6698945075e184471582d11ca1115e10483e307ca4b44155861d0c7209e400d800f0552085443d852f08ad21ee1f183e5249a09243de82111c96126c2418e511c7a569433885710ddb1b6430143b19c5a0fa46d98d990c8e0f8410b83d504120f8c1f283df02421bb46f28a6714aa29b453983450cbe0ec424f8493268e1f4c34d916490c318641f183e525a209ec9258849114a1ffc1f183e50c7209e402792d104f6218403e83e307ca4b441558dce90c30f8c0c983e50c7209e400d800f083214140b6483d8bee0b3a22cc40108b23afa3e0c1350f8111661f183e525a20aac31c8279009e09ec7228e1d08b2065c6e747c187c20f8cac6832d0db63c1a22cc0410c321f0203cc40107c60f9431c82790032013c00792d104f60aacad9845900f2185441e8e391b66381c01a81970a3236bc9858418907b20f46e781971c3920f630a80410f83492c42487ff00fa373a03cce371b8639dc70886170066065c92588490ffe01e407e810901ae37ba22cc4591d7d1bb671681091bc9116630a83e307ca18e413c801b0032013c00792d104f60aa415584590dda035c07e8dcf0e6f00d439b46ed8c2a1bb47168db31bca00d4084873788324c2c03d46ed8c2a1a1e0208dea8cd30b741698673059d116628282150412115e0dd816c88030f8c1f292d105523a7a188c8b110790c3e95788ae82f7215c1604137805a04dc0bd860d0c1638da0bdcec70c32393209bcf0f1cb600b4722830f0f6e1f0409b873106221d5c310840110c210041f183e51bb2115c036817b0c520adc1394457ab660f8c1f28dc500ba3a9413c440184f60a6414d95691b7d0c4672d873107c60f94188839f04e618a4200817b0536373a0bdc04102f510061f28e5b07c60e7c13985e5062200b46e1829b10c105ee92588430fda4cea09bce5b005a3914120830f02f6116420080411b6e492c4208849108649a409587ff114a1fb46de89451596141428c850d1baa3b8499d87330e6e1bb447f8695026e01546d7842f086201ec262845701c20eec25688c311c104de1b58e5b2b660f546d286871c2a399419786691d223ab44aa83af10f60c6418a8137069d3b86ad983e307ca18a4316827304f238541ce8ed3801e006c0b64dd58dd256cc6ea862d1da6563419c4dd58dd2371ead6933a9b7b1ba41f183e51b9e017418882790be2377a6dbc041080209041f083e307ca09ec14d827104e655a46ea95c3003217bc6de82cf0d9a36dc955884124d223fc3358dc69bbf0cfc768833882f7396c0168e45061e05ec2828ddf1d9f0104ace4eb5914e212c9554ddf805a396c767862110c209ec14d95691b85218672d95b3005a3ad431682410d020f8c1f2825110822124421885724d21ffc3f686510fa61a442f786710ce609e475b8e63009e01744a0842f1b861a6c254803310c201ea0bdce5b1c8a377c0bd491192223b7642582509bbf0f8c1f2827b053609ccab48ddf1d3317942f8870a82f705ec22c4df58c421c2c6f9c5f70d2111660168ebe82f7396c0168e45061e56cc020924b1092229420c817b1dc211646fa8e1488b3188428795911da505ee72d802d1c8a0104187924b1092229420b8419108249a4200824107c60f943168dd91d32143c6f9836b02f6013c76a827882f71f4c21784310d32131438995231276238c462854303f605ec25684590019) (q (ReplayFast.packedGroup 6 0x1cfaa72c17529c958fe0c88366ac7b0e5c40a563b8fa647dab1cc041249501e602080789c6f18c471b5637840a4a12473c22303db0f3c4a941eb91ce22420f4c1c5298653a20d1c1e903da07aa0cfc1a303de067ab1ac1f503c942eea1e8769217558ce2ca944d25e607aab18c51910f558be9ad930705dd58b614f828520a550963eb9424ac4f1ecc3df9626ac572914b14c4c91495589e3828756ac4b019413b4f5180d209d27a0cf4105123d42b11cf4d050e413ab04c0f12c11558e3eb82292ac558863fd807aac3f485c35b92189e070fbc7818892ac3b1ecc3df875cac371c540ba9348ac3342cc144904e80b7017402d8368ac2f1f5411585caac2b05d4a175613891a12b2b08c2372509558e67d956307dd10c644e92690861583e0878736a84b08a4a12560da1661adc85a560b80da0682b04c0b505dd581e9c485caabe708c4b03476b8ed6119249cd5f3127104861098120a4934924961889aac0f1f74a2b889aa71f08e41ff476d8eda4e3ab02c1c3250d580e3d987bf0ea958060b4833eabff098c1b34e3984c638e2afec7150e854c2e9858944abf71af43a195f9926a2472afbc0ed05dd57d647b95f3923e1af2af8c2ed0d5157be2f485e506a237bc00d832ca4ab083c92a400b8da6002aa5ec6e32979556699a9558a9eb16d4a7a533d86024cf294dc5fd253550ae053942a9c6300e47184e3d8f9638f2433c60f10cd549e2be95268c03089430054ff89a653faa02c7db2809572e31995caab7f0894adf54f9845e53e243dc61910f555de2bf9576abdb00e492555eb807a492a20dc03b083538d601b8e349dc300ec7704de987ba37a2a31c0e728c5513e116944ea81f08bca0753b38b064eca2e3c5b10b8d57a63ea91f6abc71864af155c9831a57226f5c28f1bd538e60c28e38a4530f34914545184465142a26c2252899579e11b92eeabcb0dd438a926c91371f7444d556d8a5255b2af1c041082d5786101820f024d577e3058944abbb186428a887aabb73ddc148829f1ea157660538667057d575e2af8476abab03cc25d54d78e5a535aae9c6330c6a1f1aae8c7150699573e1618e5aab9b02d40589272a9d71724a6c84aea7371f64346939b29d5572e336861b0c05018e031821aab9309a41b354e1853a0a8ca704f319e62042c0878fc49e633cc40868f66ab8f3e640848feaab8b0e241cf82729b7700b4140827d1b75570e2df80ef04355706114819cab7f15fc9c555bd844608b41148a0aab7716c42da8d8aab671a7c30155af8f7649baa7cc30101be1354a7c931aa43f1f7490f55ad81c2133434c84aeab571b6c385487b808221eaa66c5bb299939363f08e4cab5308ec093559d8e0e1d6a755c6991d5556561d081b6aaef0714a94c22503cd514e11194529e5b0dc41b78b3e9e57492418288fd11324ae22dec5bd0b763c3428f8f2c89fb3cac27e546f8faa08aca3783baa9db4bf477444798cc6199423c8ee8a90f0e340db547f860e046294ac03d252a492a98acc21099230b24a0c8db126124861208921262a2502a3cc4c5184922c645888488ebf55cc925400584822b2c47f80050ebd50e6153934e8aaf141c241855688f316ec2df80b708f14976117925c9b2b15ec6ca542b83be03429e0c83712a94e5647f862f0c5a397a3fec0530ff94d3606282d680af12a402b431582560c5212fc62f00a60a3c12f534784621f741f992c324914cee29585a2a61b209446d85449cbf16f42df8e5f26b63b6295dc04d26f54ade9d786c2a55f16ec2df92fc80af015c318842ea54f08ac947c7d5271649369b48742a2cb0dfc94745a38b7216ec2d14f2d89fa4d34795c5e92b513c96311938c8837121c20d4f078bee140a072c4cf1629038e07180e50fcd3c0e49a87429dff1a6407093489d6b0c2475a4eefa86a1e3a770c49d08353b3e1b28367063e09ac3014ec7900e172275dc1350d964e0275bc5b90b7a16fc75b8aa5150e130c5494eb78b7a16fc75b84cb09a234da75bc5b90b7a16fc6b584c71a993ad63ed8699045a1334756cea507e53aae3ec84d52636201e9d786c48fdf201c3f74ea9a77a1af2752d3c111293a6ea1a87908fe31fc40404e91881e4c32747c5bb0b7e39de33884709ccb1f3c3cb4e638b3a134c06582210f9a0f3c184942b28fd396e3bb81d107892bee1e783cd15f539563e88767287139465a585d716a91b4636887690631393611a83a707fd392e12482b09c7b16c42c686f30b8e4da439f4e3987220d9a091c203024538de02b825e9013207c4044e3583b24a722abc5571a8538c60ec9295255538ae33884749c4f09044904e238bde09d270ac67d08ed3846150906e9c1702a424680ce9bdb0a6c6f64463815219942314e098c5a0154217486790ce076449588212539381e27388d3125d37be1a882769bd718bca764de58c5a1942231c48d08c5376639695289b7b10fc02f84508bbb0b240e683be801704e418c8dbd2555000e00185dd04a2210442b812b0015000e18a800310da211c1274dd5807a0ebc09982c110b6215c43688410632177495543138abe4d5a005c3150626178400582c09b8f0f3437c42bb9c8a3afc6df82ba9b8b1f5c1f78dc395ba1cfa6dfc61900821414ace4dbd825621026dbd4510fee223a6d2c22328fd21ee75a841a8fdb186476742bd8c32010495542bb9d5e) (ReplayFast.packedGroup 6 0x5e2685296a1220647f481a892124355e1e35d95e8ab47003cad1569f8f761efcb4f578581a65bca55acab906e22ad2ba1c09d2e8552662ca9498af070c6c2ee57818c421a42bbfc2c901855416a82888eaefb1f6c1f74d97817a5d5a6cacd951b2d59061159640aef71f5c1f74cdb972e336c1e68d30aebf5d7c5d4977787962e02bafd66f079233a2a6fc3c919dd365ea6f8d969b2b537c6ae94df1b295d0ebaf866d2e861aa4baf866d2eee10dcba9865d0d215de60a0816caeef19b422597758c461a421a4c17506915dce31d843eaee30bfc63c55278d1a549abb2d7650ae95dbe34693ecaedb03bc25d576b898a2ec2781c7d71e055da617f822904462acabb2c57309e616b2bb1c0eb00d55d7ebb28125292e18ecbb1840b086e034c16a975f04965052bb3c07b006600c48015765aeca113a3fcc0330ff15d962258409024a034c04880fd04f61efcbb2836b055e0924bac9731009e5d9c35c8fa50fea42d2bb3cf990fea4292bb2c7b30f8a1f0c3dd95d32ec603f4092865d0122112c21084092dea1efc34f80ef09764b3cbb2976704920aa4b9896b12b655d9eb9082af2ece092c16a5767ab6650542789713864a5c4abb2c27b009e01ac15490791ee61fd601987f5049d5d8eba886a8aec30194b98561fac3e1aec35c9230aebf1eec16a8cd12ead5d763468d0aaeb708c4112822b15715d66ae49538addf16d4b7757578cee0b3abaac197206904861028120ae7f1794b9f575385660adc1c29730aea319dc16a574f8d1a5522ba6c2ff15c15d2e5cd857f1a5954ceb5f953286530934301832928295bd610296f4ae932c3c10f8b96ae8f092c16b5745a3fa476c907855724295d0e319863d05655d06ba08d15098a3422ba0c4c9099e3402b19c2252c655cfe2f386a8ae7b16742c48d52ae77039ca7557318f8a1eec3e187b32e615ce633a8474ae6f1f143e19735816602c410d5733801e004407d5731a69609e20d9c181036600aaa4bc203292d5cbe1068364ae5b103c20485328987277c4e684c313a15cae010816cae530ddcb8b572786fa59bab79c2052de55c961be9634ae474944aaf56878b1e5a1aadfc1c504011db62d8876d2b7d5c86077809d025131862648c60ae3f133c52b571d91c6225ab8dc71302ee3a167428742ae33162468357178f96087c0ab96fb8de65beab8ac5b72ac95c4e10282030f761efc3739711866a0532b87c34b16215c362c9928690df21bcb3a54a786ee529ab85d6890e2649326decdbd08915c261cd8814ae0f027cb785705873220520d9c15f03655c0e12482aeae030e1cb5756ff845e132c2e556fd85263d6ab6bc223079e254c56e96d6ac6b055c11483cf0b36254c4498897104e20d4b1a56fb82ea1c54b4556f9840a153aa45c32329155bde1b28363031a09d2b7ac21302515bce1098126a94f08acb4493690faa529a276c4ed0a9d5a6e2cd969aade30e74b6256ef8e26559249cc9390e795bb6219854a9c7b08ac71e56eb82ae5a2a437c22b0b621c540ba83db0fa616549c588f511e2209c43a9565120a0674ae88cfb0ec60544018831900a601ec3ff886eadd30c6c1e156e7849209341b156e5a6d21d02b1ad635033923761dd851b11ae2372b71d5650ed20f34b70c9430f215b7e3198660adbb166cb6dd229079a070ca7155b38d4656cab6cc32307855b5e3e586f30e7d5b562c781570b8a4e1c0cd56d38f8a1f0c93d816cada340fc35b903cad9f1adc8f556cd813a4c42b65d1a1230a127c7e956c9813e0e74af356c1870a098cb6056c7809205b2b62c16903715b0e428886d06315b0618f8362ad7f103c205854aad7b06441b492992d77093420786e50c055ae610293d6a98b0e2ca628263126d5ade32f875ca94f54fca9094a72bf95ad61cb83f8ad670e1ca0656b1863e0d92b57c31f28194e26115815727122baab56c7b30f7e1bfc1c48758ac33092c12495f6a1eb586414a90f4ad230c3437350f584fa43d23a2d69124651d063a2879b0e815aae3898742ad5313b42a555dbabb60a747bb56a7873a0adab52c6f30f215a8e1128a2cacd31544b34854aad4343b41709102ad3f15d41068552ad3b08ac0ba9686ad371e44b4cd3fb03c90ed63b483b4ad2f18843aa5499a932557a7afc29504fa3d7ab4ac739242d5a4e14990b2ad230a5485b505385420a1c1499052ad1f055c0d1568d870a5a123f7c7ef01a15a2e742873ead131f542e55687a7121712b42c31b25595a0e0c88368a00b0a4c8024e65a9323992b40c17f0a8559fe0ba8827126a068415095fcacfb50b4a90536da6da1722b3dc263056159e61158227149559de4948e64aceb05d43e995212a4a1aec415893b2bf959ce3e7858d271559c61018570a54b4a940d0566f8b2a0f3c924566d899208acb27566b86e257f2afdc7d32bf559a60c58500accf098c1c282b0accb07d49434f8fa12e0a4c7c753c782ea57423f5c7e90fd5226e3ee93c71135598e3ea953eacc31884b01565f925224caa9fc22b2a7d59763ec85caacb71f642e145e38bc61be2b2cc875069d595e0a7830d067959561cb938eaca70ef410d56518e2a0ddc3a1564f8fb257d42e54627883a1c24313564d9f461adc7d247f180661fc2b25c4330d5159262649520ac8f1dec482564583a207242805643806637b402a87f4ac831f54945c1a12516))) (q (ReplayFast.packedGroup 6 0x47de3e592ec94570e14bce82272e8648fc34983090fa60c04bc897ad18a628ac73c859b02ae5412515d743247e1f4c11383852f3a0c241808c530d2628ac8fb950583860f34b6d81e5061a20bc95696ef268928ae1c2979d18a65d0c921825d029e5a2444291f7106a070c1e68a2aa3ef167462f4a2baab6317a171d74308ae21bcb3e9743070a5e743b697c3247e1f4cafd950523ee0df452a82e310fe250c515955f0d1a3a4aa82d7b1145947deba183852f3a57ec3b697c3247e1f4c12e87bf038647dc52a950505c6221441a8a2b03c90b8e0e1876907b21a4c3df9229287a0c3417192ad06ca4d140b785b50e264d22a82c7bf2e86097491f83852f3a47dc3e997c30eda57ec921814f02ae29dcb44887f1286541416b86811456557aa82d7430eda48fc3e982b92a095a263df83852dce48a4a1e830d05720d8c19d82d704d61c24380866d0c0547deafd87690eda5f0c3e9895323ee224c44788910572209c43f892905ae48a4340830d0f1e0d94374816f067657f60a7819cabf7491c536476d8eda28b41e68a6caa7f1a34aaf55059d261a348fb8a2d14da28aca16d723287947de17f8953248e5414514486f90de09748fb85d71c96175c18497ad0602317c0658feaa3ef0974169824b05ba5d0c43785d7247e50b435d84572f861f4c43b817506ee490c8fb95fd2b9624ec498882b10e606749e3814f061a0cf438097172ed1378638a83771e06191c6f0542dae8621bc2eb923f04ba0b7434088770e2a115c1bb86932bf6191cbcb8e932e7e188c8ed84491fd6121c25891fc9bc305d41bb942c90df1eccb5a886f2f7e0dacba1923f2f26115cbad88770faa54fc35d91f690df5d0c13d87b30d26191cb5a923f2f26115cbad87d510ee0ddc0ba95fd127623e441596892a4a043c4374877af463782432c86510ed5a8602180d6ac175c646864a2b94e61674516476d87960f3c515425d8eda5d0c3d9825d28325844bc9425d8f665ad412e4e4b86120c042698c5e84bb5d0c3d997b51c960974bd351f782ea47dcafe82591276582c1594e4bae8659f422b87b32f6a392c12e80c52d42568c3dd97530086035c05a80b307895a86be187d32f521ae474982ff248e55245144e4b84ba5a84ba187b32832490c3b69793046e1efc1ce96a71c965efc02181852e6e5d62a16d563285a5092be1c229043e28b2b50c7b32e865ed412e96a10f665ad4bd3c457044e1eccb5a80c50f76568cba9804301ae02d405983c52f4d5a86b5087b32d695e7ebcf8a76ad431eccba1825d2f6a59f422b87d3018a5a84bdf979d2f520df48ca57c1a32a5a56b4a921aaf3f0bfc52d571785fe5c5ab50c3852b465cc4ba9804301ae02d48dd96a12f3e2952bdbc57d17295e6e19b83390e0205b2b8fc2310b951db63b6825d2f7159f6bcd8a808edb1eccb5a97b704ba5d0cb8f876d1c96115c11592430b821f143e187bf056e0ac4bdf806d00865d6405980b109aa08fcb44821b11ea05bc1ad88270336053c19b476dae3e5d0c22b97b70b82097411f87bf2f7e572472592430faa1eec349979d2ea609540368043005602dc059973702de06449a287132cfa28b452a979914da0f74a37876d09b215d453d567d86fa59f4a8a57bf856e0ac402e9730af7b1e84bddc9290f195c7e1c2971f2e860974bdb84572f461354a9f57a386125e8ab8fc3852e860974bdb836b08ae3784ad1975300da59d2b3ec2ff2e3d54fe3ea967d2a7d5ee604f96a6af6f5d0c3d997b5ad6a48fabd9c6b927f95c2e3ea970aaf630bfc51457518866535a368c14b0a0109763d996b50da2097404f82af04925d0c921865d0c661efcbd896af2ea15ec6ad18278af5f5e3416a5795829e0cea12ec6d1018a5d0c32e923f08ae0974bcb979d2f2a089cbd3c3092f221f2cbd397ad86022d7abd3c3012f4e317caa48c52af5751f4bbd5795af3a115c91f80c50fa65e5454097a9945a29cc53697a5843e5d3abcec7bb0f7e5cbe18d972f07855e5622b979b247e0df417f8a570d1a468212ed74308ae48fc12e83092f3a191c1809794af230c04636425daf52115c323827b2f4a5e4412e8a54af235e4422b57a98cba5e5abc8c6472f4a0bfcbc8560b9056582abd3c3012ecd5d4630195cb2ea15e761bb97a29bc35e745334a6b94d63784bd2c37d06ee299a535ca7f14460dbc53557a38602311abd0c7cf29d55c5e5338a8114ee5c5c516579f94520f3c532486f88ae5da417f8a2d14ce21bc540579d85fe2942bcdc2ff14c9248617089208da30e5c368861b2f2f19b434846d18da25d0c1b58647073a0e1422b83012e8648fcbcac2270d260c243e98c470e2a05d4afe893b1056068408795fb2ecf317c3468c6c8da35d0cbcb9743247e191c1b5827b070a5e4412ec3dd0d260bfc3e98a2d14ce087c38a81752bfa47dc49d893104ba20ac439819d03424f1c0a7815502a25d9c3fd87e90256210c5398a810da2093c3468e5312095e460c9976994aa28a45288a652ed21c541e78f02a68b5e449a28a5caf275e54bc9579186025e42bccc4cf14e55e561849794af230c24632534585fe29e291fd791247e4d12bcbc39d08af115c50a82ff141d5e561808c68af27298417f8a7caf2348fc53f578fa3b6486424291fcaf1b02d406b578b828214ca011c0150046035abaacf992eaa4652ae3cf312b8d) (q (ReplayFast.packedGroup 6 0x5022860d12121824172c27c7af0f721d52a2bc23128ad613611b984b8fbe4a12c24c6190a1e04d494958478c3617bc337930f0cc16116120828100a6569ead3824eb08751e42628a453066309ac20d8410fb60c245278a3f0eda557ac20cc112f462fdc3e6955e9d8f1f641128ec68abb115434c87cd0d1a16143b386bd12462234462855d307f07dc256583d968a0bfc5a5583baf460f2c5a44fe988163fa2c1cc0c128ba33440154af586f20db457a57f1971e33541e68d18af472d2c60883cd17ed336ebd18cda98c30bec63057efafe25fbac1bc5190fd960d65f082ff181d219e01b8866a9ff0c04a7f535185924d4231ec6770c7918463408610af87089cbe144ed8e4a13b2b58c7272d615b0639396c0a78f0ddc9e3548b8eee522ab54c7252d51507e34e941eb0671f7c9dc57018e4e5c02b1fc72d2c7d3d463218f509597091c565547789a651da3f9c1750fe56056c0a98353066342ac1ac36d06f632dac19c3751941432e865827f20d9430614190c0b0630de41bd8b2eb0070c1417f8bd69fd318ec3014fdd9fba3f6e7f48491093211fc7ed5053b00660c48298d0ab0630dec1bf8b04a40b11fc8c04ff1a3ce3fc42439204a0a70de458f4557a0a6155ac17c48f08fa44d28ebcb4d17f20f246014fe99fd2120424991d69fd33f8c23d8fe8b03f46a4c0f982d80f2421ac15cfeb23fa121c8ed58298c661aa2c13d0670fda44dac12c30528f1608e2869156b0430b14169581fa392435c1419086a2b741a48ad8283218d5b4e02296d2b03b01747c558138f761efc2a990cf841a15c2806c5870b2636027dec4cf219d3eee7de847b1f751bee30a803f0a32403437d5467959e519c6035479b026133ca3c501db03a40742899014b03b145c28a9140b0370dec59f565b86e22fb295bc2232779433e3ec92b72cb50a268cf8289219d5f26be497d6b03332ac1b98b0eafeb435c7bf8281210d5fc618297f0af8f1f64be34fa9a1623ea414d922a9e833d04bfa57efafde3032af8cacf05fe2b225f3cbe705fe2f429ded3bd2fad50663ec94188c7b18f4af8581795a2300c1b78be8b02b3074601837117d15a1e11281572d0d4b7e87892df1f39604e60d84c91825604624c847f1fcd603e2628d76b01b4f4c9ded3bd2fa1602e30b87fc9f533d747a782831f51414e3e287c3028a4cfa7afcd45099234d27a0d0531ebe3d02c04cbdb05fe301ac03d00b216d43ae87583aab00b0a4c3fa580395a230741be8c02b003256488e4859826a143c42c5429857a50a4af157ff867e5f2c19c485b922e216a8b4c33f21d70d4419e4f9f8c2e45a27c9c47b21d53e2e31e82749e7f42ac242909e9e73010431782831c013cde7c58f371e72143479f4f8b9f1614642878f9e9f173e4c2888f8aaffb44e48af851920315fee02485232ef13dae7b582991e855fe636586f8afef3d9c863828120d157ee32795faafeb3d9c8ad828f218d5fce17d8adeafe30bec63457ef85fe2f7abf6c14b06795fae23d9064afd349eca0a57e79ece41a414d915aa1df3dcc83c8281219d43367cc90a5050243b27acd0cd21de3d647a550ef85160a5c82650cda19a41dc1408f70a1531a7c967976c9f3742a47cd4f5984fe3d62854d0a9051e0a6c82650a9a1520a048774aef86e22bbabf2d003032e41e2971c4b125c540ae815819723091b4637286d0ab07029cac157e3807a3cda308c61121315f868ae915b0d6a453aa6acf672286457c834911d20320154a6a57df88fe124489a5749815e3752561cac32e913a963ed8ea527a95f760f2947d27a55f6e2bf8d42ae7f0ddc6514e9782ae3a5a55acab52e7d5f662678b16aeb708a41be97d6ae935d6cba455fb8fae57ec1f94f2d8c261ff255ac37d15692f3e7968bcf06fa2bd2bebc7db07e55f567e29139228e41a424380798c3201e2be9c37106fa2bb2be8c7db0d85155e8ac9139228e155c8ab57cfacb64ebe9d786c0a8af515c95c57cda23a456c39c915eaf9704fc0b657c9912a247cbdf54318fb250c2be3d2b70b89520e10f9482af8b08c43ee85cb25864f2abdfc7db0d7d5ed63ed86bf277a4f4a767c3852dce3b3abd4d1cd0e7247222a0c7130a812dee5bd9393178546e68dc848f08fa46928dcd1b908f646aabd3c40b0812112a561d75b0452088c56157a3af460f2c1e78b88af4733f41e48bccaf230cb41979769829614e2bb2c76903865a62ba9c0c505a55d0e3b381c50b12156ab4cd6990f255cfe5bd836f15895cde114822315895cc616182d4ad5f098c1c29689813a0abaafac2ed055d5066afa85c8910f5134443943c99ff53bc2d44ccd83920f125e7cf2d199928ae0e5976485c70b8c1e583cf17150b8e5e783c919fd0976ba187b305c65064b44825d0f7e0e44b7392432d5e572cbdc425d94560972b25c63b2c950976171825d073a027c157973100325d5c1694a2b85c628ac1c8979c94575d0c3d982e32832490cb44825d0f760e74b9b8a2b2b96027c1918fef07855cde1ce97beae4716442e457198eda2a026cbc7c50f8619dc1678d970172086ab8bc3092f214efe11793beaddf0894a1e95418b2a1f3caa054cb8de61634a65568984ba0b729dfc0cb0b264efaafdcadd0e81541606593fca7b73f440848f709457092c169486f8bd25e5a171c7b32d6a5d0c22b82e3145621ba976c59b27b5) (ReplayFast.packedGroup 6 0x16d42d8976d1e432a94780c4d31a993bae2888e129dc712e425d87bb296d3b7e2b6856f0f76531a76dc1d128393a2e2d885b7176214145938df702ae3ae4709848102da01246f84e859dda11ec7644e8189a62a72737cd4f1aa21bcc6a04db58b6e16cc6da4e1988fe3b326fbc48f0a1a124c23d85191dd637dc70c97fb1dc5394eb4f84b89c8f1dbc3b986029c871a347934e3f8c2e14243c497f89c7716d42d88e3b1a4a390c1bf8c35311238fa721c5b50b62379c03693f91c7f134c5524e3b8f5207cc3cf85b50b620df43a18de7127a01b444c83f3021e4fe45524ca7881a16cc2da8e0d06d60dfc1bb837d13ae348c6538c0908d25ac4767872b0c0538be1be8e0c9c4b146428b8ec49c1b1ea40f981fd0f3e3a12469c0ef097d138e02a84e311a610b26ffcaa90de62a9a6f3c7a903e607f43cf928c9bbb1efc2588552804f0054013816c9baf0044b954dcd8c6a1c943014dc99a7e1bcc69e4db59ae61bcc6ba4db1892a1264210804b1bfd10ae025842a9b5703dc01549478b6e16d42d88d6d219635aa476c66f0ce215b2468c1572d31232e28b8e1e919319c430148b38b6e16cc21984eb1a71228e323844e838f00ec0e388b3082d11862db85b3015e19ac23343138b6e16cc2da85b11b0a10cc6b8403f807e118418948a18fbe61c22cfc6bb1d15135e24c8dfa88c3188c35d86b51d150c4e01f861f1e2100fe760803f04a71aec74041c78b6e16ccc49403f9e3a17a401f8f110c36118444e88a7062649ac42581c71bba36d424898950082251c6e48dcd0abe094c7138db0838f227c465889d24d6179c30285b70b6200d446481c70922625426b810b0b3e379c721959b1c7d167e453884b057911863028461006a2514464931711a111866ee8db500824c5a189c8a311da0c4c6ee8dd70922144c23043138626144c7854313914623b4302831309221184450810f1d0d0c4e30280351192071e0e388d1311a043c745403f807e3c72129c52326ad00fe01f849104a62274af18e4684a7233c129850d09c5094e01f849124d662542f4860504a60c4c209859f11450c4e28285131e163bec1898ee68b3f23b42308f0b1df63b9c291831284a700fc12986b91c5d11862d985b10b3d094e01f84910d72578c453884b1c4e383201fc03f0c0a071c02088c911a2578c44e88a724d6212c9348f110c363c146d582531c4e38a2129cdad0bda17ac2db85b30b5e01140a0802b0146118477880b7017e030405d8e051cde4a84129827b014136ae2db85b5009e017c2168ede91a3123c71248c98a1a394a0e3cdab1c9d00fe2db85b501fa00fc027805f038e123c2488e250a1a138c46888ab085a3b6c30d8ede838f16dc2da85b1311a135c4649269085a38ea01fc0fd1e02144c286803f09226234723403f81fa18142db85b1007e38940e384169c4b124c23d8e249e0303f430288a10926123c248847b007e3894729c4192746138a712c5e71c4a186c7018f211dda566c7804e259e4e3814778959b1e09138e2d985b50d96138a01fc041007e36ae30d8e52914316dc2d884d71142104a01fc03f007617b42f585af1b56380c712811f023a5fa2c4ec0b70055251e2d985b50a1a1b2cc4e89468b3f1e142cf589da746138ac4dc4911e2d626605880b724dd625e2db85b5182610cc60b58958b6e16cc332845eb12702a42305891828200aac47c721265562362db85b12bc6071e45084d6815b215c05682c1038e1f9a99cc3af05c24ce2c45c50710f552263328464a81f5974a448544862b16541e7940e800709fc1a1824f000621042f08314913708c444d588984725c82c43c3e30e461f1a8b2c22700ee459270ac0c11c29490611b85d0a2b7490413c50f5a1ea456ac42c7290aa153060e1943d2982556aabac6172ae9538e0e194e32879620e07a8276b10362042ce8585177d62066a58d510b122e82c3fc6e10dba1f1ac34c7250f8e1b842a953a99c5649fc07892729d4718e413b4e9f843e088450b48cd8ed250f49288790914323344504e078dae1b543e34833a59e1dd433e83c48d9f36341e58cf481cf039c9d446af9d463a7c10d45598fba08c41f98893126a1c4c3a1889711f2172cc34817710660df438987dd046216c41eb84c90d761abc9a383f31126223c41388df120a5704aa183bb0d9e156409a80551c0d20ce1be87dd04625454a9286bb29291e6e0ba81e5106620c44138875112206641f783eb050e1e6c1a7587d8e3e1c74301587b88465432c3cc65f073e0ada361c699099a1b0a95ac22d25690e560c282370e464bec1ca81b7066650fac3bc72d28d63d441c3963eb0eb08ec3f183feb0e70e549f958718e421d52c37c433263a61b610984bea56b4ad408c586b86125f5ac34c1770e261f5c1f98893104e237c49a95c10776144439f53b5a76a5f5ac33c30517f161863ec9860b0cb10cca8658638fa61354c3088f511ee24d448f873b0f4e1b12c30c22f09aa172abcfc37d257102060168e4505063c3a03fc7210aa10006040800100fd432e3ef85ce9cf339e4bcf50c1a182432c14c828d208d617ec2f830905fe28eac2fcbd506022902c2ec7df0ba9616e371802b26ea017417a5859981e0c2452650d184fa0a448685857845a6032c2ac22d07e1614e95a8116a03b407489d91630a32406ac28c33f066e1b6c1965409899a))))) (q (q (q (ReplayFast.packedGroup 6 0x4e3476f44618a0a108402688cb1e16157c22fce1f0a223bea216c31304a600fc2db85b50b6235ac4fd89fd1c4a3734b4c8eeb085a48f4aa8442d9b9a3bac22085b70b6200fc12983130b6a35ac4fd89fd1c4a3a142d98e472d3e13d430186631dae37447738055085a22b445b845f08c211fc73586731e2d5aa60268420ad3f15d410695b90a993a166e685b70b6227f44fd85b51ad60c4c129803f1d0a358cb4cc41f1d4e56e62208f10a98f072c0154e8584a63c4401f8dcd0a0a4ddc71285b70b6227f44fd85b51ad60c4c78e94c72aa256e474255518b6a16c42db8d6b21e64dcc32b8121164e309454b80771ba1531e01f8dcd088214149bb8e250b6e16c42da8d6b0a9a048454b8dd1021637ea742c4f709ea157c301846f005601344658f0a9b9b38942da85b10b6e35ac189803f1e3a11442258637087637346b18e85296f3b0428685131df6157c7854e8b874206e2742ce8b0b6e16c401f83131c4a114422586370b6a35ac21d8dcd1ac63a142a484f7298e34ec0da82332aa13a2e2db85b113fa389422584510c6e27ec01f85b51ad60c4c742854909ee3c7421d8dcd1c8e3a2c00881cf0ae652dc6bc55afab5e0e7433055af8b6e16c448a955189a62a5aa5bc577029e16dc2d88d630b6a35ac0fc81f30de635dc32f8c2502da0e845d8891525e22a5c68a8307079e5f72a1bc3052f913a2e2db85b113fa389422584510c6e27ec01f85b51ad60c4c74284f71e3a10ec6e68d63005605947454ebd984a197c6bb4e858b6e16c478e803f06263894228844b0c6e16d46b5843b1b9a358c4fd89fd1c8e386c2ba81cf039600ac0b294c69b9b16c42db89fb13fa391c2da8d6b09d614cc29c8dcd0aea28ac0e7816b005537362db85b11af215dc6e6816b0b6e16c44fe89fb2a3537362d885b713f627f472385b51ad62ec40a784eb03e611bc3018dcd0dce0c3419196db19d938962db85b113fa27ec2da8d6b0626094c01f94371c4a13ac29c80451a763a9c2228ec91d0a12442498f291c2e380a712cf1d007e094c18994370b6e16c44fe89fb0b6a35ac2d78d631e22111475e8e250a9a152c70d820d040a08540c58dcd0aea11bc02c4e258b6a16c42db8d6b062613dc6b18f1d007e50dc7128097008a232caa88f0a9c4b3c7401f83130b6e16c46b18253286e112475e85b51ad6535c65f84f513fa27eca5b820d030e063c59395af1c4a15cc23786030ca631fc6bb4ebd8b6e16c44fe89fb1c8e35e43298ebcab5f16d42d885b71ad6358ca5b8187007e0c4ca1b84f72aa3157ca63cf1d0b6e16c4745ce8b1a7552de2da85b10b6e35ac03f85b70b623c746bb86f31af150de2db85b113fa27ec2da8d6b0886011c75384209d7b1bcc6bb4ea789d65aa4a8f854d0f721ca4106818f0c0611bc2ba4e87ab6612e425f8469042662143014e2f841a084cad785749b6b55442a74c33b1363b023c2c20f096615d2189c5b70b6616d42d88785186636146b883131a9715342a582130f7e12fa63fc3771c1930ce63f8aa38b6a16cc6c488b30bae348c6a584d3154608ecc408c330ba132f6c2587212df131fe2eb87850f4a16dc2d981f30f3e31fc2a7932b040a1744c258577197a344c5d78b251ae635d469c837d079e1a346b0d43707dd32f663f87852dd931fe3c287b1250a08142a682370b9e15dc9dc87210bae10cc2db85b303f207cc3cf8d13175e2a5469c8b251ae635d41be83cf2ab61e6ea3e83ee8f0b16cc2da879b1b123af42eb85b50b661e6c69182531e3a1eac0f98bbf079e31fc2bb87850ba25ed411d8309154531fe2da879b0b663af445985d71a4630cc2e8823b15460c247434c338b6a16cc5df83cf0b6e35a43d281f30b9a352c269868d154650ec1829721186522ce2eb85b50b66348c2e793b90aee2a8c5df83cf116620c44488c2386125142459c5b30b6a07e4aad8d4a8f3700fc75e8ea70bae094c78e85b70b6607e40f98e2f0866151c68988b31ac236d46ba87df309a50fc3aa85cf164a0dac32f8baf0aee055c6118389079e1e6c65e48b38b6e3c7401f82531d7a3a9c71784330b6634e42db8f1d007e094c75e8ea71c5e10cc2d988b30476134c54a48b38b6e10cc2d98baf0bae344c3d281f30ba215dc6ba88b30d1a398c1e7943b152a0bfc1828c7f2d9a308a717c5d70b6e16cc71794b70ba2612c942851f0f621ecc224844b0aa21984109809d097e344c5d78a951aea398c69c54b78bae16dc2d981f903e60814103823b046e154403f87b10f7e173c25f85771aea34e46898d73164a2ebc54a83cf06fa5eacaad4e2f8bae16dc2d994b7040a081c11b855100fe1efc25f8d611a2635cc5928baf02ae38baa5bd84b250a1ec43d9855130da36d2753c5f1296e4a143d88ea709f610e4b344ea7a96e4a143d9984b0ba217bc2eb85b70b66147c34894c721e610e49b982130322112425f8cbd0cae34e46898d75164a0dbc1d5868d1d4d531e2f885ef0b6e16cc2da8d690a0610d40108477097152de2db85b30b6a081410390f31ad2507621a86a3097d3bae1298f109b6b16dc2d98db51ac13af62d885b30b6e35c4189950d192216d46c294d71996354c2698aab01de12fc3df90a90aa20484bb0809d1876096c72e4e1b9dd63af428c8e1a9dd7143477553a3897212ec3df93578426154a98bc4b909761eec1078574a51b) (q (ReplayFast.packedGroup 6 0x18844644023804613fe21984be88bf103436c855f0c06173c4f94023807e008c312861d08be12c4224405989221ad47644023807e016436c87bf2d7e1a7c35180230c05117e01f86250c3a094c22f8ec109fe625435a8eec89ff49ac44e86b52bc6393a22fc03f0c3a1884189c59f1e51094e01f86210c4a07fe55481239de211ec76640598f7e352c2a784b11c5d008e34f86a30f7e141400a82492d7a0164210812327724a1401182052f2e15442588fdc8247092435386a30f7e00fc2d889bd1382134c21994bb089225c42258983013a4b744d2837304b6395a02cc5b100b2081494289f280b31efc98e403f9e3a00fc1898059024607fc942820704a6117c36793dc88bf094c02c81ff250a082410382050626173c2d093b9024600fc2d784ff09a627b44f5845e89ff25bc4b6845f885a117c3df95b309ea153a22fce470f8e49bc39284690c05094e02c831303fe173c2d093b90b6e1eac02c81ff250a08dc10482050626173c9dc81230bae00fc78e85b70b5e117c390807f0eaa50fc1b58cbd0ac21f1cbcb844104a616dc58a8d3f1a0258d45ce42539e3a00fc189805903fe173c1299285046e27ba22fca9309a63722129c55f296e4e3422f41ff8246016418982531e3a16dc3d887af09fe1bd40ff85d10406081411d85730aa21eacadc94b68f572a442698d3483ff0c4c02c81230f621bd427f87df0bae094c3d585b703e607fc6878d671aca2eac69a868d1992134c1e78c2115225ed4b6682ff18f907fe18980590aee13fc3ef87af0bae3c743d585b703f207f40ff879f1b922a6434684990d7234646bd8bb51b4a0f2467781d107860c6c72d95cf061a330c15c8c8506e2574443282e6953316dc78e80590fbe13fc6e484d31526175c1298a991a3235ec6648c29013a2a6a664c7ab03e60deca1b4a998b6e3c7402c87df09fe37242698a930bae094c3d581f30de62a6468b8bb32d9a0f3cc2183052f692a6e27f80590fbe048c2eb82531e3a1eac2db81f309a62a4cb668a991a3235ec6428a9b05fe5f22554c47f09223ae254dc36b06fa579c5954a998f5616dc0f986f30d1a345c6418bb305fe0f3cbda4a9395361bcc54c46f58b4253bc10285d089ff048c230c7b30f6261ba216c5f10bea10f4743412380b200fc2db85b5024611843d987df1ada363c6a784d30d1a10b4553446180b216dc2da93b909fe016418985cf0b424ee42da8461153a134c6a0446180b24a1411b820706264ee42eb8253007e3c742da86f508c252dc93b926f0d3e1a449a288cb13df37dc70c8eb8919707e40f985b51a0a2e8458c83cf28a251f4976446188c23c4422084ba8deb01649dc84e38b6a071e55484d31aa1048e78e84e30de6071c02c8313007e16dc2da8d6f1aa2048c25e86cf88c252da271c059062616dc2da84e31abe16842e8823b09ff2a4c2698d3689c7071c02c8313007e16d427185a12e5a173c2e894c90406081c11d84692b124b3425f84ff13de4fc227fc4d30b6a2aa4519868d0b3a3c9a271c059038e00fc2da8d411afe134c3468a9d085b12f4ac48f16838f1cc402c83131e3a16d43d985cf277216847378e8102471cc42698dfe80b30c4c129803f1e3a16d42d8842d09c6016478894b70246103c46584331406071c93795b309fe362c3798d8c89ff10cc3d987bf296e49dc3ac865f1ea216d42d88c8f0cbe30d4b56839b19923494a45825b0d9e39620e3cdab085a03cc2da85b1119610cc5018123081e10dc0a0802b096e16bc10b80590a0a00fc18984351c8e13fc1298f1102ca2cd40e395bb261e0ce20e3cdab085a03cc2da85b1119610cc5018123081e10dc0a0802b0092081c78e831309c60164a5b82530dea3b047738dfb1c76071a6d5c03f062610b4091840f01de373402c88cb04a6138c78884451ba2043cbfe48cb885a3c7418984e300b252dc25c84bb0f7e084c98e928c82473c7418984e300b252dc21693171e3a0c4c2718059296e10b470d82531e2200fc2da85b1081610cc21b8435088a280c7238575039e072c015804902463c8202cc4e3085a0c4c01f85b50b620164465840b086610dc21a8a031afa391c29985390f0a15dc0a78d8d178236ac235816b2a3536ae2da85b1140607cc76d926f19ea1efcad996912db5232e02c842d062616d42d88d4b1afa232c23595d491970c4c01f842d09c6112422585b10b6a352c5028a030a72232c3b78bc11a9a3634022950d191e36ac25f87bf0dce134c09f94a3154936ae2da85b101de53fc55248cb808a56cc25c84bf08d211ac07780f70c0653c432b80a080b3138c2168313007e16bc2da85b1081e232c2258e25140635f427984f12b6612e425f846b0ad6157c103821700b214f2465c40f085a0c4c01f85b50b6210cc21a8a031afa13c4ad9860308d249dc9378c8f01de37346c68d4d29fe2f02271c42d062600fc2da85b10812232c2718dab086610dc5018d7d09e613c420f802b2b6611ac079926e9b5710242da85b11c4a280c6be84f309e2107c28f95b31dc612fc2358daa9c4b13d42758a011d0d138e46582531e3a16dc2da8e251e2211046e88efb09c63b5a712c4471e21232e4658f1d007e0c4c21684610812094c788844109725db425d87bf1b9a084c98e85b50b623c026e6c5b50b6225c4552843309ea3a1a465cf1d007e0c4c216846108be) (ReplayFast.packedGroup 6 0xfc36c80230f661ebc21681c708d627b427f80230f5e00fc36c81c70ae208343d885b50b62153c6a644ff80461ebc01f86d9038e12d62b884b384061742235c701007d071e01f8701038e16b221ed43507e110b625c878524dd071e1fd80230aee17a42fb87b30b6a1f8c348842d2a1a12fc0779345038e00fc37487a503e61e7c2da8a99174234141e783f1286a4cb2216c5f70bd2008c01f86910b9a1f8c1fd86d90bfe17f42f887b70f661ebc2d7878524de159c235821b085a06040b2809703720e7496e84511e2e1ad4adc442d8bee17a4348842d1e2e16d435a86b92b723b0424888cb1aa110b62da8d7f1a3635045db868d079e3aca1fdc023007e1b643d987b1024710cc9ab84be804700fc09180230db20fec21993a28047048c01f80230c4a1874a4243fb896610f41fd81228047048c25984b50d92008c2d785b1085a2804274c4eb0e4912d6207840d0816394a216d5b3085a3a1c723860308d249bc10b89bd0f8d12ce21e81230d92008c01f85b30b6213a46c0443d824610cc091803f087a1b646a5443d8b661b242d8843d1412281c09180231b0212d4ad984bf042612cc01f8d4b310a14942cf87ab1aa512d654d803e89671b242d885b3087a281c5048123007e12d425993a309721b64ad944b58b6616c41298d52896710cc091443d824610f42198ee2887b048c3648023007e16bc2d8843d041e085c25a84b31c0e154c3dc87290ae213ac50089ef1a8910f6091843d0f7613fa21ec123087a10343648023007e16bc2d888c9086612fcc0984eb0ad628046a2897110e1232636c8571041a08446ee8e0682471b242da85b11b1a1b242d885b502462f02438ce470c0611a42b94123807e048c36485b10b6a16cc6c288710b6a16c4758859d1a9921c61e783cd1a4a33d40e8877707860cc41fc41238d9216d42d880231afa16cc6c28bc11a9a363401f852b0aee280c50286e90f4a1e7c34684d30f1a2a944a4894d01de24d441a812308d221c461a89c12b761bf4381987d2b66562446449c18f521e7c2da85b10c9e1cf4664836b271e3492438c1f903e616d42d89889013a34941e792c68d93173c36488710b422a8a438c6c9004616d46a084d327722a72364d285040a081c9ec44e98a421c921fdc55f0e490c4e2d985b51a460df4599423d82ae2702011c5b5047a008c5558bc507f600fc37487a903e607f43cf96111672055cb45836b06fa2054694423d9556008c2da823d1582134c9dc8a32847b00fc28283fb0e6208f438586d50db21b5c36495ab0b6616bc2da83130f8e369c6ce813909d223544388319079a3682189caab062600fc28283fb0e6208f438586d90dae008c2da92850bae4ee41018205046e15d459a84b11552191c4eb8157194d275e2698a1c916712642498ecc86272aac01188b2847b00fc310861d004616d411e8bc515821a34189423d95565844555823d166e00fc310861d0c4a0fec01185b513ae3544585c0591e2d275e01f86210c4a1ba43d281f903e61e7c2da85d7166a094c2af85670aca275cb92815710ca27041e68333078633624ebc7a503f207cc3cf85b516160f3c34689d72d3508f61fd8aab004616cc2da8d89047a4a1259dc383102908f62d985b5047a08dc691972516652cde01f86210c4a2aac1fd80230b6a175490687ab046e2b0459acd051aa25c9458c4ac18b6a2e82555c3fb0e62008c01f85b50b622aac5e085b50b623634282859b0b6a16c46c68d4d1bea390a555c5050b592a663468f16938300fc71484990922378cac78e1289c707443bb83c287f7138c2da80230b622f044e08b352b760e846c68a99079e0fec6924a998046138c2d885b5178236342cd85050b5a3ac24ebcf050a1e3b324e0c02309c656ec01f85b50b622f042da85b1140628142d98d850dd21e940fc81f30f3e1c1437f8d8d2b6621941e68cf51532396a271c023007e1ba43d285b303f207cc3cf85b52c22175c2e793b91382138c4598d8889c715dcb088023007e1ba43d281f90f3e16d427189d716322b045858a1d079e52fcaad49d7804600fc3d281f903e61e7c2da89d71742134c51949d78dd221941e783cd13b2275c66c87050dfe396cad98a99859661f495949c1966e349c5e18d8f08bf0f3c43240238046081c109845f13824a142d985b11b221c8498e49c18b6216cc01f802308be270421980f9192203bc5558217040e083c2d78a9926e6352ca6b915b199655b472e954d04b6027c61d4aa9889255c42274a998a0a00fc37487a90b6607cc0fe879f0b622cec54c8ccb06ee5a2c0ab8bc695331ba46ec86d1255a0dac1c2928b00ee30ea4e0d4750045260e2498e0488bf008c4c18553138226f425c855f08d21ca401f85b11532117c54dc6250c3a112254cc50513d92a4e1f989f395ba1cf24f7c40d007e25c474349ed807e3c2c24784971d8237ec31293769383260c01185531a9626f63dc85470f09154e10b82130b5e1f1c21985530ad212e24c1c02304261efc25b855092e3167c31287aa92db17b42ff870a8f571eac4b6496f89a6292a464c5af0f5623243e3856512db3b142488f269193368c2488dac824749bc55482532f2e048a432c59b297e4bb23d5c48f092a3b32367c61d0e1510f6351843d097d008e01f802309fe1b3c36c87258866352a367c7bf0a0a10ccb34459f881a))) (q (ReplayFast.packedGroup 6 0x27f44fd8e470b6a35ac3d281f30f3e073c59387010479073e27589fd13f61ba40c3932b0e4235dc0e785710aee14bc0da81b91af208d41b585671a29073e0e794f1265108f62d885b713f627f430185b51ad616cc6b884eb253232fc3238e470dd21e943cf88b3047a35dca978931126621cc49493c7061a0f1c0e884ed19da05ac6bc8535079a15dc3c843c793fa27ec72385750ae24d742bb83c71af233b41e68790847b13ac2d787210ea253bc6cf820d252219d42ba4059807e01643838059007e1bfc2db85b10046358c2da8d6b0e4a10e45d8855313fa27ec2d98d71007e1ba43d281f903e61e7c301823d164e0fee6bc8865079a33b41658e5a847b16dc2d880231ac616d46b580590e42154c2d98d7113fa27ec39284391c8e10ec5d8803f0dd21e940fc81f30f3e08f40a7846f08a2013427683a1066635e497883fa88df053c6b18bb113fa27ec3748045035e13b43ae83330fc20fec6bc423d8b6a16c42db80231ad616cc6b880590e424cac27b89fb0e4a10e42a989fd0c06391c21d8bb1007e1ba43d2879f047a3a2c04b809b013e00ac54b8c2508de15cc2bb83a11af21d743f083071a2a51441e78e9a847b13b404b932880b31c942da85b10b6e008c6b5843b176227f44fd85b31ae200fc02c823d040613b40fe8b27012e0594aa641fd8b6e16c46b18d770b6a35ac37487a903e607f43cf81572dd60dac4598e1f197e0ccc956423d8aa6008c2db85b30b6235c44fe89fb0b6a35ac39284391c8e25c42ba823d002234ec7158983138125c611e85b70b62008c02c8d630aa616cc6b889fd13f616d46b5872508722ec401f86d912e215ac69d85990f5636c47934971807e016436c85b10b6e008c2d98d710abe376c69d89711307012c26b497188a2010c7ed423d8b6e16c401180591ac6154c2d98d7113fa27ec2da8d6b0e4a10e4723843b176200fc21089830db213dc301802b08a234ec23789710ae62c9c0b68ddb0479260e01185b70b6616c46b885b51ad627ec4fe85530e4a10e472380590b5a15c22fec5fd13063b324e0c5b70b62008c5858d3a92e3008c2db85b1138101662a980230b6e16cc2d88d7113fa27ec2da8d6b0e4a10e4723843b007e13ac4b8845100b22c9c4e0c09b137b2a5c2698d3a92e314ac20f857109db073ca6340598b6a16c42db80231ad616cc6b884eb0e4a10ec5d889fd13f607cc3cf845100b2073c0e881cb19da00ac0228093008614d454b85771a7635e42fe950480b316d42d885b7004635ac2d98d711aee26f427684eb0aa627f44fd87250872391c5d8803f0aea167c9ae8d3b1af2396c02c897119d926f62d885b7004616d46b585b31ae213ac94c8cbf0aa627f44fd87250872391c21d8bb1007e1ba43d2879f041a062c2b885750aee14ac2288d3b24fe35e446585fd0f1a252443a93c7061a0f1c3808ced0b3e25c61e68eb29197010cc4e47258b62008c2db85b51ad600fc39286d90daa152a392c5b1004616dc2a989fd13f616d46b585b31ae200fc39289711196061c03f870a919716dc2d885b31ae216d46b589fb13fa25c46b194d7197e2ec437487a903e607f43cf8b27119622ccb758d7692e3107c75348cb8b6216dc2da8d6b29ae32fc59388b3176216cc6b8872100fe547c0c58d6302ae232c70787511551232e026816c91670dac1bb836f116635dc68a88c98e421f843ae47258b62008c2db8bb10aa616d46b5844908961c944648187013e01fc33048c98aa6008c2db85b30b6235c44fe89fb176211243928e47089601b42da8d6b29ae32fc323803f164e22cc46487211bce35da464c5b70b622c9c3238bb10b6a35ac2d98d710b5e1544a8f8205042608546b181571c1a35dc3a892912da6383a459c37706e63af2392c5b70b6216d46b594d7197e191c2d98d710e524dcc329951f164e35dc6b1815718fd17f624c84911be1135e26b8f168ad7391c2cf85728aa7154c01f861d0c42179c01185b70b62494c2b58d3b007e188431288b28ad7381435a8e028aa7008c2db85b104a634ea091d4c30f21008e011846102450feeb4d83c319b5048e2b585b507f616c45018a050aa6048c01187b31a9a134c55280ef2a9d15ae1fd85b50b6200fc3108625186635321fdc55300461f8c3ef8123007e1ba43d281f30f3e16d41fd856b0bfa34146a887250aee16843858d411742189430e8b350f0b0f3c235844908a20dec04f98968e4b00fc37487a503e61e7c2da924116322e841be83cf0d9313fc777977a8bfb154c01187af007e17f42d094c90ba211a410197810ae214943d545fd80461f7c091803f0e16189401f8df5186515ae1fd855300461f7c091803f0b6a363c6a784d30d1a2a9c11d85d10b42376c78b4567879e11aa2a9c0230b6616d42d8855308c236122a9c3fb154513fe01f86e90f5207cc3cf86b50d722a4a1fdc46100450c4e11d85d0838f071c1be837115e5071e58683771951048e01181230fc61f7c0e3803f0db61ec437487a50b6607cc3cf85b507f636246918d87062649042bb84ff08d60dac1b8940d198d13fe2d985b509fd11ae3c894352ef50c4e2da85b31b0e348c6c4803f0dd21ea40f9879f062611ac323873d127a22644a984ff879e2efa235c03f0dd21ea40f9879f1e221cfc35d8d98824716c40e385b300461ec43d9803f0db216d40918d84838f) (q (ReplayFast.packedGroup 6 0x4dfa57fcb430b3a2b120e5c1cb09e615ba579c52b158318942104aab861a0cda553cb11018a2ad4552d4532aee2c040f8d5cf1679046e0229890822b04540f8811a95470f6c0ba883a953b133ca93494fb082253c44c977d182229045fb939d18192a6e0728b1d098a2c9a072c4c901c92a660168db3050e38b254ac209042a06d2378c6f10d121e32549c20d078528ce9c5851d11ae23ca518c7d1038a16246d24a0981c25022503c727063e0da21dcc3c927aa070c1dc4a058fc20e941fc4a018f420eda4bfc97f165e27ee3f0839b07f127e6145828f0e8525fe5988a01157e16544bf8ad513f2286c183864f13f627da501c7712db125fe1cb897e930313449df497f84f627e450d8abf102a2cb43ea8b310b2a135498d88f3125225fc57f83cd110e557c15c88ae92ff27e450d898112fe51cc1d68ae293f308e41fb839715aa0d2c57189ff165e193c17d89f91403175c59649f986962b8c34d8b3113f22afcbec8ec693ff08e483e49fd8f9a54fa4fdc68d162d27e655f859d162d27de26a93af263527be5e5834e93db4ba4a3149d78e461d724e7c3010d36201e3ec986109aa201a4e0d1411f92124c8aa49bd939a272401542a58c9e0a924cbc19f045252524c1c497092a3f8a4bec97d273e427a4bec481092642424b8c50d0fd9251e33884768cb7195432d8602922b1ee41e1490b92163f2c7e8847b1f9d242e962918309024602459d80318060bec62f4865892248ea404d6bf0a9e086c0a093ce8f57186c37a86908f3f182c30a92328f0b4bfc24c84911fbd1d7e3af981123fa12347f5475fa4323fd424092088e4b0eac19b46f58bde179c33046c9a436143490745fda36646ec25491b68bf317d42f686608b5f17ec2f686908acf17e42f586908aa74a6442744ff8e460d9226bc31d06c112d604f81b888df0c14afd446b805a0f841f18b4904b62dc222fc25b19410fee01b81d901a10d0e1e68cd2862f0e1c9f9428d973e35242ca8d4484c318bc1a1828d0ca2242c92f812b04c2002418b43c79012056a12bc6170ebe5fe2129c4cf0b8908f63e78e6483ff095c8d1919b0a1a14448c2938d204107f6311958883f3012c06b41c78c1a0a6c6f6945b1bc9048ec3092c330d5016610283fe807f1c0c37e86028047016401f81c70246008c0f9c6250ba2173c10187df03fa073e36c85250e15008e02c8123007e071c31285d700461e942db81f903e61e7c2da85a103fe34445d6845f08d608dc0e741ff807e071c3128059024616842108011004607fc94281cf0f621ebc2fb86d908ea36d20ffc1c7007e189402c81230b42108400a80112b1e10242eb80230dd21e942db85af03f207cc3cf8203040a082411b85cd21e607fc26b83c683ff391c71585750db2376c30187210cda1f1a091c1c7007e094c295879f03e607e42d985b70f4a008c02c8d392b1e175c68986e91aea048cc258df509ad071e02c85d7004600fc37487a50b6e16cc0fc81f30f3e16d411e8d691a26094c6ba8123250a612c3d88d73038e008c01f85b70b6634e46fa83fb03fd071e2bb85d71a261ba42909299175e4cac0e3856687f7008c23892fd0ce217f2091cbaf04762a542bb83cf0246032c69c42538b6e008c2d980590bae344c01f86e90f4a07cc3cf85d12482173c11d8b25175e1f7c54a8d731aea0c241be83cf08de0fca11ec0590bae008c01f86e90f4a16dc0fc81f30f3e08f431084b509fe080c11b825303fa1eac22f84eb07f5094e02c8023007e1ba43d285b703f207cc3cf85a104a60fea27fc4b5007e08f430e80590bae008c37487a50b6e07e40f9879f0ba2612c2bb85a104a6340469f8d3d0f0a0fea129c03f0c42179c011825324a617f225ac03f047a188401185b7176a2a645ce423d80b2008c01f85b70b6a08f42f881cf040a08dc25a90f3175912d6879845f80b2175c011803f0dd21e942db81f903e61e7c2da8d111ade2c8c1e7845f1abe16844a3837d0d9111be27f8eee847b01642eb8023007e1e942db81f903e61e7c2da823d0dae1b642378d11175a11ac2d084b488df00fc36a80590dea11ba235cd6f1abe1ba42cd845f079e2c8cc268d6d2e0211ac1b88cba88df00fc36a86d90dae17dc02c85d700461ba43d285b703f207cc3cf8cbd0a9e4cac106857524a637d42fe83c787f62e7211ec0590bae008c01f86e90f4a16dc0fc81f30f3e16d40e78237047a0f1c4fc89ff132e25f44e784eb08be27da1e3c5b50f3e07cc0fc85b70f4a00fc0118059047a103c0e782031c8e180c1e385a109d615ac3d58d36878f16d43cf81f303f216dc3d2803f0046016411e81cf046e08242eb86e90b5e1c2c3ef85cf0abe0f1c1fd81ff0cda1f1c3908d5f1a2235bc22f8b2287f7340469f8b1508be34d21e3c0590476008c2db8a3109a62e7211ec1cf046e080c2eb86e903fa16843858cbd1abe34446b78b2308be2eb20fec5710f5e173a0e7c5d13096168438540598b6a16c42db80231ad600fc2a98725087201642208bb1087611140e781fd164e061c11e95af1a7508f62da85b10b6e008c6b5803f0aa61c9421c805908822ec421d8445039e07f459381870ea224544de41fd8b6e16c46b18bb113fa27ec2d98d710dd21e940fc81f30f3e07f43a8823d0db20fec301423d8b6a16c42db8d6b253232fc4598ea0839f16dc2d985b11ae2) (ReplayFast.packedGroup 6 0x4ef209bc1c3079a079a095c58903d102ae112857f0b8a52042ad408186de51a2005c29b2c8500160028a4f06123042002c305060e2a02001c02d042a085c104821100063a54ac68ef9000a3c24757800b1c3a0cbc1998e450d5e3c6c13f8e3f0c2e3b74496400b9c8a000c74a958d1df20014784850b1d5e077409a802d042a085c1048211007a057440f8821108e24ac71f8f1b06621abc13f955c800b3abc0408f1b00063a54ac68ef902563afc0028f150f0e04dc70e8e450d96144400540058102077c0958ebf000a000c74a958d1df23c6c3658da907c20f541f283df1e4a528470e8505026a391419f8617007a002c47d836b0f061df44248847015655d44818821122e1ccc9e3815d1b8e21d41e7959918a5077e0408f1b00063a54ac68ef902563afc6fc81df1e2a3c9470e80371c6a207c42388fb1c89077e0408f1b00063a54ac68ef902563afc4338e1d026f3b442f4938c8103000c74a812b1d7e0f841f186db065a004c579400b8c2e00f437c9573255500160018e952b1a3be4203812b1d7e00b41218da9042a085c1048211000a002c3578331065e3c6c7228e1d0d961e1c30b803d1e2a4aac42080ab0c5e23fc3319774801700141f083e307be002c64c83cd16e5002e1f48e7e800b0f841f183df195e327c1e48b7c80073914757830d02563afc09b8e690006001470e833d007a563c6fc80a70016176c6ea40059d5e39a41d7812b1d7e00b41f08f250a5a3c5416d923d0c26199cac7861f1e363c3c04086cd0f0e18bc4e280048007000c78482090f6e175475781371cd20ebc186802d07c20f8c1f283df1c3a0cf419b81dd0dd20dac5bf8b7117122d74235834704621f74170839f07e6370c5c5400382563afc29880030066373c0a78f0904121edc2ea8eaf026e39a41d7830d005a0f841f283df1e360ce43c4836b035e317466f8cfd16060b843ee899680073c2410487b70baa3abc09b8e69075e00b410a83e1042e084400186af066a3c6c36688fb0c2e1e244238cfd122e222437c858f07a504de757812b1d7e00b41f083e528ba3b9409b803d007238746fc82d11b963c542f38e7f0c2609f4128884521f64e34784878b250104de1f283e128ba3b940ef8f150cca04da0efc3e507c251747728eaf061a04ac75f802d05a219cc6fc82cf1cfe004413e824f1092202c0ef8f091e4a2bcc19e41df8152077c24580d0826f1014757830d02563afc01682430c260ec49558f091092212c40581371e360cf4366883f0c5e567c78741378c2604ac75f958f1bf202a424683fb08ca3872095c41b1c8a04dc74a80410c320f841f28eaf0dee132c9558849114a002c734945d1dca121c20b400ba55621040958857014e0ebc160800b264e178477c8ee506321b64290855f025a140237bce45026e3a5475787171e2a106c0208411005a085410b8209042237e415d82d11cd20ebc00183350d5d132e7848e450836010430c87bd04221274955988b2bba212477c8e1d101655b4a158573296a39a220dce45026e3c6c4578eaf06720cf402088fb109222944208857026e3a5430c802d0996106c77294b50dee39a2265c04111f6212440587171e2a0f841f28505099639a4a2e8673059e3b940518e7f090e033c0848dd7035e373a265c5050c32010447d8849114a2614784884110ae04dc74a83af264e3b9426585aa930b144c77048af9c8a37e475787171e2a0b4473481371d2a1b34020861911f60ebc42088470016215c48b8ef9264e3b9433895a52b36132c7308f088def4ce473f4137ab1a3be409b89711e3504deac68ef9082204dc30c86e90666387437b850f1c623aba38bc717115d11960548665109a4f7c420884924d6202c23280d10aaa0f34ab6800b1df11c5e1f283e128ba3b94242802d1c8a39fc13e8078899714342898ef90abe3c220f8cb4303e22cfc4c28b111646288c5628595079e1c5c07c8b2909965134479883126c22a9238bc5950e2e49cca0082b91602530458f4b23958a2d0c4c28b11079e07c459f85950e2e03b493982b90f9e500c5938b01287a221443f88351286514caaf8499163d26164c2834b144526165a181f1167e1f3ca398b01130a23c4479887f106224a45628595079a070ca1e955f274e54a24c2c1f1167e2b145a18595263507c64c281f095ff1b7c19641f19646288c5a185d716221f441168b1f158a2bfc1e7936103d207c4a9d4b2396861c5c07692730572175c5889403163e2c041e58b43158a2bfca1e925113f92bde2f486908e2f1a9c594871716221f6c5a18ac52e6e0f3c4c28b1f0b3a4f8459e95cf160254ecaaf80c5128621fca3682d2954f0c24266980c930b2c8c5a147178e2e175c59f471796862c9438b86a7165213243ec8693130a5f1c2e4868111ee23f492c889915ee2a9c5884af796861c5ca288ac4954f2d0c38b86a7165213243d99319158a288c593934d1f5926161128ac48e33031416e471796861ecc38b8a2306120c1c58896b515b11c5e38b8ad9060a5c3a38bc6a7165213245628b272bee513447e889911e624a441888f10b2a08943ec85b70d260b7c4c2826315ee1804580947316220f3c4a98aa705a5180643f85950ed2070ca1e83cd2aca557c96086010e2e1c6442f4b2785720b0c4438b00964b164458f4b238d1a2c7a586c53d2bae14e2585c6cb026a)))) (q (q (ReplayFast.packedGroup 6 0x5784b79812701b208e41ef95c304565404211838317a22fd45f5869b09925e842ca8b4685c308e41ef811d01a616bc01581450706544c5f7429f85c200ec4bf8b01021a175c1ef829f07fa0fdc3da836b125a00ec4bf805f00da108c050801100860b4c33483f52cf2125c21997330a1615741e981912ca5142e1808bd917be1334ad694d92c2d0fd6564830114190a7e170803b12fe2c040868aa50886017c036821d046a028400880430a160fd414f450b8bae108c1fc836b092e10cca3c8e2b3056265a24bcb090a02142c1808ac885c3043401d805f092e0e0c170455d948a28f452596491419125e24b8439021a00ec552805f081651cc49680a1002a010c02282d30ce615742f0854f0f621efc43383fc8bc3562c19e86210dd9157610282132a6d125e01d94cf154a017c76a843e821b2a9401d855d12fe17844af810d092e0b441628443299e1d145b8880d3055125e02f94cf08160bbc17880f12ee62e2424b802a821b17842ae86f7075606bc04b803b12fe2a942218445021a582406b410d85a619cc16186912f0217a419e97912b16043459346f79686178601d855d299e2a9402f840b0136024cb0c95f701da0b1416882f500565bcc3df97730a9e2e240a0814b0e49157601d897f0886111402f806d0846102cc2f98350136024caf88a49053e0dac37b850116462e241e9824d06364f3ca0a89850bc20b4c2ae945d3055292601d897f30be026cc1a83ab053d257e4ce830912bd203626984c514891d165d58309148513e6a67805f0816024cb0c95f701da0b1417a802b0f7e13e4bb946f7843e60f22d3c40b0bea18fc1b397852845167e1b1836706525bca170d4cf2c7e5dcc21f82f50c7e52ba15fcb3d060e0c1450a410da472402c7fb921b0e8a043201dc2bf109e092402f840b0076025c1c382e106ba54e2285ca0d0a02292201dc03b26ca213c7a8864304922a94205850b05d645a431085530199142e01d805f0142125e02182d2882b0b0c16942e1909e00ec1c3850b25f62d0a15fc05f0c86213c7a8803b04922a94222840b002203c40509701070e033414f86210eb6142c59b41db860a29da066d3350c0619cc939403b80be09245528443088a102c07e809b012602747a880ed05c24c7caf096f3024e08ec2cf802b297a0b143df86a701864d6c37b816d07223d4416f85a70076033490a86bb22123fe415f91ee819b0e442d380a3019a1aec9b59315051a0c142628d0e819b3fac0ed8037019a203445391db0a2a127420a403b9786125c7d89029201e127401d44978d763ecc808902d092e00ea5e1d0370d76410a37bd4ef1ced167e04e8f5105c25bccaf082490c86213c55286f7072249dc5e1859f0e4e1b6cb88836497871bdc1708443088a2f0c2f0855d241e486c4b891da978717843a28295244625c48f446f7954a02747a88bc324ee017c01082490816046c32186f72fd92f0e0a5805f00420924205811b154a02747a8884f17824d6c39684f90c420cf2170c09d109e3d44124805f081650540c482e08b4f157c2d34bc18cda19cc9e64bbfa8ce2d2a170c05f0c864c4c01080ed013a0f9408f94cd028a0b845dbd27707212ec6248847f21212dc6a67973916e12eae539830718052e261e9814b25312dfe10387b324e52df6242918e96e349fc1784b43853e2cda59fc2c705a92cf65068309159d062e0c5841a88db03cc23649c5ad9e271259cc72328452cdec2c8307060a29fa59ac207036d2c9e5938a4696670bd493a87bf26565dca434c86924ed2cb61838b278612301a592c36b071260cc5f397ef02ea08ac38d930d03412c8e5ee82ff18112c265ee830114912c065f0830114992bde0c5854e958b40fc28c9234954b1114b0f4a2b8c7e1c8421f49c5a3be1ae48f9499797ae0c045214985813a049c11c88b292ff111487a492d873254d2495c40b05e24eac17783a30f7e5dcc27c937492270c1417d8c62915f1ec41b44889945616a21d1c5f70745219e10382f490af0c749564847ab560cda086c493021a290a422d1950922468240fc0ef01d211d227cc40b0872062c2a784f90c051ef6ae680d68f070c7c19b477d852a434238bc07920f11a1e2429218890f121c34346f78db2167a357c2dd016a0b52243c47b090e3faa343d1fd09263f9a2edc97f161111b6236926e882f186434342bf892600ee01d80a7019e200c4068857114e0afc2ed8416853f110c22286af2c3e178414f87170dee1aec8f480790c320104247847b249648ac90388490ce2566c452922308321434bc092328def1784b0f87310ded1c5e14f85e12c3e1cc42ae86f7a3b65a543f685051be91abe8ca86bb233d178685286bb2165157635d8ff323d2124c03c45538bee2bda14fc29f052242ca285c3832a6914060bb92a52a85132e3ef846b8e421d72232c0ed05e9106e390854e8157071405543fb844a15fc2e443e9898a15721eac4d329cd0f4e3969682876310cc46943a3858e4a221c8c55326b50b8623b82e11c450d1e33c856508ed0b8670a93ab08e50b6e13b92d100c249ca121c0e104460f5c2db986b1d6a225cadf82428223074c08842c1846e06141c89578849f1c8cc394243912a247c44b88c5102e0c243ed822d0d861a640708607095a045c33280c70d1e244ca444211874654d20f4c22101964cf20efc36f05fe) (q (ReplayFast.packedGroup 6 0x50fa205d5072451102630c963885fb1c8c1b142f982720ebc18c886b264d0af612086130cca55149554029890e60ac8ea84811fbd00967f8849d23aa122c7ef401f875a1354a234017803e0bf43f682bd0a0a212445295e305f2103424397a70052009400b80d7013605b217cc40f081211ec17c920e8813103420792030a1e40c217ec40b213a103485090a50952007c23d82fd12d227a217ec40b213a103485090a50952007c23d89e90816103417e84b909761ecc103906907fa490a17cc50f2069007e204913908124254bd3806d0ace0be41f3892d0bae007c9aa85f304725404871907d06d60e0c13e89af133625d4b3a89a685f3130c1828409081a475420591d105f20bf44d142f98986102420691d50816474417c89691347268c25491da8acf5e9c04e8566893b120c24e8fe694931f841fc49e786360d8c1b087b915252796b11827d2df9277e7c689db9f2e12147d249d18c2a1cda4e6d13900f241a24e1d30b00f926e63dc87af0eb1266680591ed2082143c912498f84c60aba0a4c149218125a6205840d2ed9130e26189e68bd708bc26a97c68987263c2f5896913be08943e789cd0b3a007c4dc840d081e274426185c911e223cc45f88311252518ca3089db1db6270c09b848d12c525a64e6801f1372102c20689688bd7273400f89b90816103420785eb079a270c76d899913a225a6a7f976d12d126664ed89cd0b3a007c4dc8455261223a446184c528c517ae4e6801f1372102c20694ff12d217acbb689d08bd7007c4dc94ff12d21a6c3e6859d081a103c2db93e113b63b6c4e189fd12862664ab2401f85fa159c1a589d1131e279c2db86990f9a17ac00f89c30ed227342ce868d13fa13144a182892aca277c4ccc9993066279200fc5eb0ace0d2c4f382fd13a2263c014801f004a005c206840f1db629244ed45eb8ace0d2c4f3898f0bd60f344e194032f2e5cc2524d3e113792916113807728fd26fe3e989be93b3496447b85c8937f03842668699060e193c9d242d9910e1a0447982b910620b64062813687ff080c1ff49ab890a47fa2b3c025002e035c2b3493f8fa6193c8b245678ace0b72084cffb1f5604248b148c1a7ce230449f49998816103c38a8713137e37644ec496586360ce24b1c3cd2abd0c0e065925c85fb1a9c205840d01f2130217cc2fd06060be44b242fd92c60bf44cc450da442479c286922e934b061c2a6499d81f249c24cbc31b09fd26163b393b30f961bcc47296e092ff133c34697c692e708ac8fb953d278d1c963928c1a92bf213ca67494f8b362e92495c3892d09219e1848c0c8f8733fc2d647b5879a50b23bec7050eb51c965a6966f183d1bb618d83688b4f0c6c334459f871a58fa2bdc1cd2efd15a68ed921b0a3240d22aec3cb2abd13e62bd85930b162ee2144c595044a4fb20f6c7df0eb905263be962d051104367a890f4807715a429d4015821a00ec376859f09f2001401d897f0dda04342cf84f912be2a94222805f002a2cf404b8149299e28ac17885a71255052601d810d12fe167c27c86ed002a2cf404b805f088a102c12582c5030200ac0a4815f03d905261f2805f16660bd40a487c32c3a06c410d41ed840e565200ac05f021a00ec2cf94cf14561bb427c897f154a110c222806d032602840098015008a1c9417882f52f86081cc2582c303261a040f687c90aba1d6c1b587b510ce0f3cc1d4867a93a0fbc448892930820c242bb853d148d1ed66068b4b2f4616544a7455d84260b0c33986210e9e15741b393070be20cb419b41ed8eaa1d74374836b0e0e07b460687d9177d07b61848a4b03da289a392c7bf0f6619b43aa86210dfe3fa227ccaa5088a03b45e082f52cc213e22d3c7b32d2d167e376810d007625fc552844500da108cc2f809b2be2167c336961d2c962c94591459f8dda043401d897f30be60ccbf786f70f9e026caf8822b01262a94340844500da108c205983d0b2a167c5ea869b0b4e2c946048433180a1324b9d45a7933a617cc1997ef307a1bdc2ca822b0eb64cbcace86e9180e055cb39823d11ea5e8c413935103362ce40ba8be68b3f00ec4bf985f013657c4049810d154a111402f840b0e4a0dac1b7875b17ce188439183672c7e169c2cf96e724ae11b421f4725b0be60ccb3797ee83db16540f683cf2cee224237bcbe305fe3042376c9fb02191786525830117bd157620584390dda106a24bc66d0cde1f1a170c5770ba10a7e0ba83772a49043601d8aa5021a0a7c17095f705a24c7a170c10d053e08e4049809b0bae0f9c01d897f00be01b4211840b2a020ff41b587b105c231046218ad7134a1574a0a80d31ca2087c24b8501031e30d22aec9a515ae31041b5806d0846102cb798127279e394424bc21f0a0230d42a78b8909de2fc4b948c2c85c3043414f823907fa1ebc3e4809b07be00ec4bf8aa500be108c20582e1188a2f8456c869b0456125caf096f3024e570c06c8c2709925e84285c59516ad125e11589ab018a0b44a0a8c1d16ae5d3c6668bfe85c3043414f823907fa1ebc3e4809b07be00ec4bf8aa500be102c170897315b6125c06282d1282a2b4455882252e9e333456644979592108caf096f32b862b4c264941f117e23c4a268ab085c3043414f823907fa1ed43d8950106d6024c01d897f154a017c0368423081608ac280967505c2) (ReplayFast.packedGroup 6 0xcc12084a11e1a4abc2d1958f1d6e16f4774852d1e3e3bf42028e210c2e1b2c09a84291e3211e447d8e5f1db20a04220924b1e264e5442048fb9d023b0c9578ee91c92374c77b87e70b7e12a4541810f1d0510a630b84050066090421447e7806609042508f0d1d6e4cec2de8f1f1dfa185c20386cb1cee37f495785a31dd214b423f8e211e3204d4214c2d11cda19ac05788fb1082348c47f87e70852397a73bc5bb0b7e12642408f191cee3ba2740cef71ba6392420886190896108c72f82810ffa01e40858dfd0b7616fc23d94ec9cff112c31b86609cdf17a43304e0180663802735d36706d122e624f80789047208c45c425780660a5c12b4e69850e583a732c637087d398601982569c830dec7204e5d8d763a0a028c0510fd5396647b92591c39395e2668d62961305dc58444a1894216e42dd8ba31ab6354c2c48ba49747394c5d4857d1745394e2bf85951aad393e727858f2fb5393e5d18579173d12862508e4f1dd139460368423089d128674784a09c9f11f477b44a18b7616fc97e84a09c8f053c29b44a19e3212846fe4e378e364e4c1ff85450da65b0c71b403b8aca00ea6f0c2291bc12bee3df87b30d461a7c71a8758956f2bec55b83cb1571390e6d48dd487ff1c6cb40405987060ffcb9783650f5e01623f0c7e100b213fa71fc043293538f60b48e8a9c77164444d4e358e0a1bfc3014e3181e603dc6d54e2f826a143c2724e298a4e4aea712ce5b0659388e34d897e87ab1f3434683d49007200cac04e1f8ece16241f64e1d845e045a70dc68d277937ee2c48dfa9c331f7caaa44c38b26130a033c4eb0a99018e03380629c27196432986029c1f032c96d4e0d83a21ddcb744e058b22094a701c0f7005537fe1c393c49bf707149d081eb11cd37e626a822f273137de266962886230c4421744e7826a139a4d7c5850d3226ba6f8c7cd0d1a53a26f6c7bf0f661d5a6f3c5232685379612095a69bc716842ea820529dd25fe2c8897e9bbb18e4124861d0e9a4a44703867b0c05235e3a0851b11ae24ca6ecc09f30f1005e00b9838819b005c0664dd5802e534a1d1c0170745046e00b811a8cb7005c32d403f802e00fa2b5c0170ad5232e00b88ca90e3005c4384dd1802e391a276c01709d9373e00b985a9b9b005cc3e4dc9802e508a6e3c0171d9d370e00b97588367005c0d94329802e0ca26ddc0172b6536de00b95ca9b6b005ca5e4db3802e4f3a6d8c0172ab136b600b95389b57005ca784da9802e4cd26d3c0172829022600b80889b4b005c9324da3802e4a226d0c01724ad060600b81809b3f005c92a418f802e063a042c017010900ae00b802a8c07005c3014d9d879e239ca1a87948f33224c447887510fe1e626c3c24d04920e2417e4acb82661b345654d81844a361a6b6c7cd1b0133363e88ccc99970f3c665449d8b0a12722aec7d10ab928c61e78a30824708c409145ff8bfe35b24cbc389132d1f763ee971e953336ec54c4d99845a61aa26bc18909ad11b634f846c8047008c77a4d91802e32fc9ba4d8f87b6586a6c6c3732cfd362e1e697649b1308949b64d878f9e52626c2c21f2da9360618094768fe7091c3f940398072560a6bfd0a911a52ad61f38ab49afb087c9764d798d3259b26bbc37d284935ce2c8939a9ae30f6ca7a4d6d8e4e4a6a6b5c599201935a610f91f69acb0dbcab14d5f8fae59aa6a7d3ab2c5d3536077926e9a970e7c19c4d37ac2e349e1bb873f11e90ba69e592f905d1348e01998449a23141420b4cff87e61cfc449428b8516413a67ec64f0d8933d60c3807e99db038495a4cdf8b2a4f2266cc37b0c9e2fba4bac22d12e933361e5985491831154460419f80ee067a665c589081d33262678cc78b264f225e5d3c7179648a265fc24b0b5e0b52500c22700ee06623ccca0106991e5e86e908f05023e1a047c7d72569020e00b82330f2e020c047941529191e5e00b8125270603aca0a47958f2e1e643ca4cbb843e550491443ff8f721ec41ff83c28e7f1c540ba882710ea24d40ce93c70e7e053caa34ca98d4e5ce2653d50f1ab1327e31c82ab269d2506b5589412a85326605b940a992314ac9bd4c7f8c32182c8364c3ba29a455480b890320cd191638f864487db1f4474d83ec986730ccc17914908f644ea619d14522a2120c89b4c21844a088c1108a7c92af255cc2f4bab802e084c07980f70376046c0db4b2d985a2d44603966f1861076e59681db148d1d165d583050e8930260cb8f6697df1f6c7564be789a6131450c4bdd8c361a425ecc65f073e2f1604e82b6978708a49da95c0977f185420c4b238fba515a4f6c71b164521f634d89ed2fa10e061c0887d10852ee63ef96b696870f5c0e28db6967b1c8c1b349c3806a270a59cc7650ec62402593c715164d2cce38a83710e7d11be1bd846e964f0ddc71e47eb8fd601f2592c37d045261aa591c4db2d01109621284e127012c2611596068b8f4e1c2e3430f8c120c3c4974aa782ee5702552c22f272d0ed615c830d07692a4e18d833693d30decb3749af918a22342628455307e4f8a073c25901cd269e1be88e693470f349b7499baf7623ca4bac699154d25a682e807922250be636982f890d70ea425a45f389921a64a0c41e989a607a22b3d5a130a9130e06594f8893b1154984448b844607140f2440f8ece1f443c8440d8e46))) (q (ReplayFast.packedGroup 6 0x2b6a872d7a3079e0f2460050e3b0762d6286ec5990b3a360a86ac1c91b4d434619083bea1931da46b050c19ab62e94b1a8d449ac31f446b050bf9bae19a2777d1b7239612148d449538fa23bbc4a9432b85960cac1e150b58bee19ec859cfd10b713f2e7e5945ca153063c2a74fdf8b1a3432119c22b1609020e119809b2dea32fc7ef8082a147334c5c683cd1a193d767ae8f6921920a04835509f879a314a5a9cb53079e30e284ec5c12a320a342c6858f17514246ac5833ca0fb16442c98b9aa0e3000c2df499b8f9e266c2e450578b22162c690505199ea061c22281baa09f0c3491447178e2e4612821c259005a0174a4b80649d7b0aa41538ebc9b030f346c0503f83ba4a5281bd0712146427c82b82f9210940c636c814c9c6739cc13e8e329f5b3ffc88e4f5d9f5a3d7413e8f4e93cb2794bfb502da10e21ec8d45011a26e419c619887a924344a487e91b521aa42148e089212045403615082951e99401e00a9006a0175ff4803d0690fda44e27ffcf73052641e27fdd42922253fe61e795f29fe7088c1f94ff1800616f27f4c21f282d0fc677783f09faf3d1ca148f7a9f0746fc7eb849f234d0a8e7f482a321160a5c7c142a385320a8c7a34fe9a2fa41d414d8f6e9e6b3cd480382811ffd3f560b2815f00553eee24884991fa93d6e14b827f1eb51e6e016879a857b101415e4fb98b223eea3a4c7491fd100ee01d95a49aef0f8c6d0802b0436051c1b44c91992211224bec97d1aee3ee2657cc1106e632ba7f4c4971c693f9e56b8c0d06de2fc25f6cc0706de2fb27bbcd032f8a3512727c31b2d65354e27c8d531a8a160c5d244f989f2393a2d1c5a31eed3eee2ce8b549bfb37f4c4286029aef25f47dd4b9f82ee35da596cfe7229d1c963928c0293d335245968d03173e351c4f48d449fcf451c23e91589fcb412c7b14fe39b4206041d54f93813625627c8cf9321c9276e4ed8f909fbf057c0da469d887600aa335d0df090a43a2174c69d05d1116633580af0952116402b4fa5b0362c3a005cfa5246242d400591fa9fb7164c90f4fd18c6a1cba7e7cab7158d3f2e501935c890f121c89c4f9f8c263e7a747d5b51cce5f4c5824e679d1e399a7e4c227146d3ece0ba959719f52cd61098b349f63084c94182f49f5f010c0dc4f299e520aba7d6c293050e41427d5c7750ee2384a3f3c7e725b93e5e04394069f0f2ff43b48c429edb000c2dc4f6b8fa61d0a308c6150c32184485f4f298c722f220d9c165036536fe6128dbf0a713c9e3ef93ba9e43065cc244f1f8f7e1ecc3ac4f1d8ee21dd432d4f1badea153a78cc163005519fe3dc867e9e2f1654bdb4f15828a140a33fc67f1df13c3e0018f0e9e2736fc99f4f1188f22dac63b859d19293b4615982b7070a3b42787cef90b711d5e1c48e350ead01861f282f124e6018477d4f0d80c209da785c0f51e1336ac0da4f05969a221c5fc4f0186de2fd277ec01508913bee3cd82769dcf19bc3b886029db73b6c6994a9f99563b9c6974a919522132454f4e8f9d1e0ddc6504ef98e561c9c3014ef79ba213b42b94ef5997e1a94350803f2c053bc633c85b89ddb1d243a785b89dd719cc3014ee9af0e598a773c377161d085e1048217025103ee05c80fa989f313c1b78ae69dcb000c10d4ee387ee0fe4770c20728b13b7ebd491789db33b648d04edd83ba2d7a76dccaf06ee2c4a76cc197207d3b5e8bc8ecd1efd1b7e12c802d0dbe0d7424b86029da356c42264ecf86fa5d02766c19720493b068dc8ec1234d3b263dc87af0ead3b1e15493669d8b309436f833c9d87186c3a993669d8346e4760432b8656180a760d1bd090646d275eceb9089d049e11c81269d730e14ad84eb7864200aa759c13f00550f861f083211ba600aa758c5250a993abe27685709d5b082410b81268adb37442b64cc19a2e0dbc6604ea78c2e57aa493c92709c93a8605f80bb109939b618282fb18d9382e9079171220646ec17c91fc878f37442b941cd806e0f1c70541ab839a072401541a5834a06ac7364e9b8c36562274ac5d10b9e0814aab4e8f86de0df465b4e879fca5f7c8a5847b227d06260c4814c9d0b585c961979e9d07396c3684e8182be05946c8405986360162166c2cd039a510a73bc623019938fe71f8293052a3eba736cdd3281515662cd855880cb0194030821a9cbf18549c24e5d817a086a724c39f0eb538fe837916705363db26e1c3851b8511ce23a84730cf215c2710c2ed2ead033ebf28f4c80c7033c0314e07819e38fa6eec0cf1bb9125e06784969013033c4044aff819e2bfa6fec0cf30d1374e06797349b7f033cc3f4c25819e381a5e4c0cf22b52e8e067984691f7033cc43484d819e4a823f3c0cf2ba51b7e06786de828b033c0a247c7819e517a3cdc0cf269516fe067930e8b7b033c94845bb819e49ea2dcc0cf0f8d086e067821a8b470daca7095db1ed515663e596a48943088c1e4879b26e111e65e48ba283a704c40e9815c88530df42ac40cf9c92033c2508f0d0b7216ec6df85a48483017415593ea819f3bdc76180cf088e39747894219aa22603a105c4d51849033e10c820b02523a047618ef71ba6392401985bb0b7e1f9c1208dfd021610a47748e8f08e63c6405180cf2afe2132214c10b0fce128478685bf26762a0c78f84a90c2e1ff472f42419d023b0c77b8dd31c92) (q (ReplayFast.packedGroup 6 0x127e3d58448824f27046f9849f090e19c4585881f024d2c2e4e085d71be6127c1c1919322660cc41978b0a93830b744e08015254a1122475c8eb0b7127066f9849f1382480c1978df3071244ce169848724fe030470a895f2265480e938900aa267138c334495f92be5432803d133060a60f2630d7ef18c251e24e0c9c1002a11243d582dc9f6b3d442244a078fda3ed42499066938337cc24f92030756281c169808725e20cd465f8df3090e11244e080c1023644e4c119006940f0b4c6f9937d0c3618e450380c1090d4bc66f985a785a6121c93f80c124e2169a901cdf3093e480c1d545a7a2d20cf4a6785a6a407464c6f984871c56251c706866924065432585d01b1616121a780cf01195d4a0e1de883d907a0cb292fc2c7250548963918daca1fb38d478f503da3d240f428c9232a17f0c1c85f49139226602269dca8b099a34ea737ce1509c651726f9cdf305b92fae2f88e6e8a0f141c9124ad395a62fac1b78c0497db2fb487e8ca506e6176a6f6cc31079e2d42305cded067e011496242618c161b4c1304e57a226404c287911a850b0a14c0b4df3a4be395c97a80151be6188c9784df3a4be4bd400a84490c36395c5248cbf0e8a37cc7098bc111654bd692f8e5716fa188c22192f1888e567455452ed9a8a13545424eada2be44e428991589caf49c472b925f1d5a0e6c4598047088e580c962862325214b168c9927b1b9e255a961c3051a1142fe1828a7c9d5b4b14961808724be0b4c3398cbf008a395c00a83891d5a57842248c9f1c26280c97690bf02da5de407684652e2616ea976c39b197e058c01582c511654b1e8d49429210d4b169618e57002a497c75684491746186c3a98cbf1c265e5c76252c39cae497c1cd8744a56b092c0a5958b059200aa72bce57254b0b4c3398bdc977b2e145de83cb1721395e1698e570ce65dd42244e5788862df23a7c4d51cad1d263a787489bef2d546fb8b56a163479ca1490b096034a9458052b3947a2f461808bd0a55f0bec1838a64a5532d5c6208c45110e2ffa952c2fb060e298a951d1db285242926fbcb4f168e5924558420bac5637dc10552a19b7612fa445cda905e90f4644583d0a537290c26a8c1aa52b2e742648ba4a5232f043485265a9e636d2899d83d05f62d7a862c64f174d281e65f95e12de6281c37686691b521192376c31b07861ee4376506da4ca41b2823d3ab1ea111668239429226644d4862913708b243da946cd470c9e3052836d13d285241b2944d56900ba559c07682f2a50709bc301525f8f56497a940cd5d1a160f3c5d3527b80264d4a93ac53d0a721684281527185a619ccbc05265a682193c8eb525f85a619cc34886231dfa0b4c5be86732ee949767a886431a9d016e9b2805aa4af14e419e814b1c4a140a91dc31b0781016e8c9804501423724197805a9cef32fc73b4e0185363802734c0531cd12eae1038baa90fb131443e45b3844616ca729c7cb2475033665f80cc83bf08a40ef4e338cde2f720e9c03703a537c62c98e529bab16146f84b338fae2cca371c6e31ba90e8e2f383a29b6332fc6d84da3997e368a13fc27f1c65495611292f49d870aa476142cd81e20b32575c7d515d51f861c787e0a4a30104a6e5243899a4f0a5a1c099011a32fc015479b84b21e6a2b3c2210acd090e266824290fb0bfc43e45b38b662d0a91dc3772df52c2e3388b0c848b144458541df8d36077a056c245015931861828c60a4731f4c9d8522f8612615a4c2c58313091bc63e986f0a4470f34a714ba38cda2e8a6d6d6e71b59488693b8f50a4134614954919088bf317c22f8c02a40f450c87c914f228e11648635203802a44e47e28493229d47de63d8b61079a315286ecd0b1a1a1bcc681501da1ba165c5e6501b8b5a406c80e91f3a13a43745dd51df8b5248527fdcffb20b947461bf8a7ea037270480d913b306e41aa8c9c011266d2df6834942922711e163c291eb1fea124c90c447b88f612445be447ba32611ec8cc51c1816a372c015832b83920caa831d58b05965aea823d06320ca411c833845920a946de06282bb2367374c06b517da11a1ae48424e419c8232941ba8d1e892b47ac8ed849523cd3a067408b34a2a7010c89fd5a3014140c616a82dd00865e32782cf0518353f1e36d90309f8719ac7434285a5460a127e0c38909fd3e966988d090b2e34727d1c2931f313e56686859517193e461b296e71b412ec67d2917c93b75a4c7d1466b8cd62ec47c8828713b519ae7ca92df050e19aa24fc49f1f8e3f047e1449fa27e44dc24f9152a27f1264249913ea3470a447b3518f9ee20a4c83b4f578a6e10825d8cbb108fe0a4c13e8f56a303414c3924c2f985e301c1be8ad49f4b3e941bc837f1a5d45f66068c4106fa2b5a8b8d077082e460a8b3d195233e458e35d911c9f433e848ac82a12455456e2ba8de7078d3726b738dc8979f15d428f83c6953f2f3c54f514ba0f21fb48c25149a1ba2f342cb8bbaa28b30bcb2d8c06a21341d488882931edd0cae65f832b0789440e0a3821aa1e319ac87850e9a1d2336a782cf05183d38b658e8afd1642221c55d4bed97da2b52142cb0506da2bb213fc02d04fe0a1471650fd86f20db457850fb983657cc6014e339c6600b2879c0871b4d43a6baf90a2a1cb446488984931f7d438e87290e2995f32bc5894f019e02) (ReplayFast.packedGroup 6 0x2e6208fc6a72ee5021e3f2849680b7000c65f805b010e44dc08f811d0b7643ca043c05b0086049c22283e5226e047c08e90f3028a021c130861d088e145439586530e9a1d443a389fb1c6a1c1c37f9833244a3bc42d692a1193e15b41d18c612e891cae02d8043024e11141f290f3023a047c043861d088e1bd45f5866126ce4a8431a8d77111611d439585d726321b3c3d788890a691cae7c983ab241222ca28ac05b024e44dc08f811d21e6098422385150ea2480a28ac05b023a049c30e83e5088a111c37a8beb254211d43489102857b133c66d426180b6010c15e805b07ca010c13085150b7643ccad1802a8a2b016c130913720da43ca1f2c0d323250af608f913e84c3083c08e8e06824f049c89b805b023a047c0438261002a32fc6d383e50eb655ac8368335197e55ac922426184c2110c093913730660af41f2960311a637f2130c05b226e047408f81270e62010c395959d04c244dc093872b2b3a60cc28a472ba26e016c069811d023e021c3958335197e369c08d85bb1cfa3afc74689711c891cae89b81273066021c02d811d023e1cac28ac5ad0a291cae3838aad0a720514978426182da5f2cbbc85bb1cfa00b475f8e891ce209847394459800616ea1f2c70507c90af602d804300ba028408f811d2ad209246d38e570b760cdc02d804300ba028408f811d2ad209246d38e570b76049c15e934f109e179419e83e58e0e2aa215ec389024d05265db8f50824f016c89b811f02920fdc15e84590292175c1ef805b226e047408f8087088601b41f281270f6632fc25f8da70b76395c19e90f52b1e51e490a90351bee46ea1f2c38302910af60a4805b226e047c1fb913702920e0c1a595668293016c89b811d023e021c22c84430086052465f82bd1b4e281c57c89590e560f943db87c51d3a4ee425f8c6095f30f8c72b94da940f32fc6d380d307563f8c1f18d77299a1ec43df8d7f27721194bf790071166164c63091de8e57395c2dd8336857b44dc0a4845915f2587a0a4c05b226e047422c84430086281c15e980101a637243d887bf277212fc0a48b0a857b281c8a9805b226e047408f80870492369c2dd81451cae1cac4ac956725124d3c809911b2216257c168927f0c521b4c82e9123222e00f415e472b80b644dc08f811d0492021c6d38e5701a6116402185ff1f221cac9f78e772fc1281e02d9137023a047c04384590886010c77e97e101a60eac1688cbf140e35dc0158e170f624ee48998b2d240d3bf622c91372fc22be63118af90d2119fe3df867e88b344dc0438459258a49eca8089591dfa016c08e811f1ce616ec978ccbf1b4d4b1622c805b226e047408f8087197e49ec1d583df248949ee22c8cbf00b644dc08e811f010e0f8c922c5bb1b4d116677e8458a407031415d8e57066d3c1e17d8b6099233c1caf84459a26e3244a80913719220d2c1ef805b023a047c04380430706559c06985d7024e32fc3d887af0f66369c0a28e572152116416a89c122073a1c5be506d9cae0cf222cccbf1b4e0b4476a833d0c4256246a68889087e30cc22c4fb5a2ba44e4248914e9caf050c88145498a921122648c05b226e047408f80871922454c65f8da7028a3ed44ac91131cae1fb482e4fb5997e369c18e8336992344dc02d80d3023a047c043804307560f8c65f8fe31b4e086ca6681c919220b5470a8e8720da480a648c3ab07c6016c89b811f023a021c65f8da7028a4a6418e804301a63f8ca6682d12b4a0cf43109797252235347da91cf087e11646488c32a40749148944df783ba37da8a9c3e312b239ca6b6c22d1ad944de8a9805a8a2b406489c915920d214543f649d78fbe275a783c3052fe50ef633483bd05a5127e6188b5117f6127c60a44719de211c2586c5390a7a2c342af8f06a2670f8c6d094cd0b51439682f8417224919e633a86790b7e1bd2737ce6f21493bc633a8ef09a77438469d48ebae7223aa579c04715e525be267896ea037304c2668a42a02f44dc8339155306e405a77dc36b0eb53b2647d8efa9cdf01e48ed4e2b827e5da26fed14f21ea51e26cbc4bb0972543410382131b2d37ce50b84d51639373e9eb8dfc9783453c8ae84991f89016e02d82dc961751e48a74af98bde2f049f74a0783fa12ea02dc05b12fb188c485c2d30c1719cc34845a797ee0bfc5e9449f8f9a1a343da43ad8f4650ea093d3190755016e16e83ad00b6049c524849e875b016c093950107f21ecc52487ab102a0eb2049c37906da2be202dc2dd00b6169c65f8015010e024caf0860b05a6005e93f88d32a1a1eec00b460b80b6169c00a81271be625f4bb6890b0522182cc1994793055182e2d3849f802a127a2d3cdf300b6049c2438671103e024caf095a90b4e2f74ace86712f0216b480d8ec91bae5de42b889468b4f016c6f98127090e19c440f95a921ca5bcc0498f9317625ac42679137140e14146ed97fe875b49ec8c98df324e20cfcbe6804526ca373c0a48669135a26a45f08c45149a2b6462083ad044e381202dd193024e37cc2d3801512ae5434715890b05a619cc02d927117ba182a02dc95900b649c419f405b808a016c3df92c48b4f464c0938df3090e43944a385a70cd238344ac9193128e522c65f86711c261df4ac445a79be6464c2438e2b16e2257c9b285a693832dc4737412785ba049c00a89c10736)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154c2d685a90a0a13ac71281449a23031475f82bb1c8a3444b634d939ab6161c6c952d3a58a10cc54b4f4b872e3a0a143c28704fa3d2a6cbd45d1b2d4b162a98fd115594a9e228918380063a0a87bd2a508a11aa625886a8a17b5e2c29e5047af2648fc22b88771ea71f4c8c1406b80d600aa4e8d805212627448564e3f9cf2402a708ce3f217a38447a94bc997920aca819c96f152e411c7a0502f80ee26fa77fc5b71dfd408e3d197c6a03f3644177500fa046403c80f902f05f240ca285cc450a1631027a7c2a1052a3d3a848c30713ed396684885388b8739642e15055a1ee105c82a4d3796022f441fa96791a6e178251eca4d0faa283469b8a3ca5371ec49954f09846e3c228d3c957234e1a6c5eb528985420a547a4527b98de25d462f49538452254c3b49246a48b5c5c547523b8612340a13aced504e948ce843922b8fda46a2910d6b92509484612a832ca40b48141694145a0b2105c0a291a8a0b341648435207976e4392902c2552d8d480eb8c876d1472128453851ffa4fe4b82874c2d102493d8e830913d05363d8a7a3ced50e9237d235dc6bb1aa53ae615e90e892e344e420b90688e6f3ae47a845818e6e3d1a27cc4f90b0225c27cad07d1f2947d617f8c76a277105c89d50e1897612e407b8f8a9a77438c00283070ed92a5e69d90e1152d45862ee8e6a948f30c46168a47180e0c545a84f699b2249ca785d06b22c20a6c7b440f185de081c10980f11e1511de72d85dd08ed47ceafc8f6aa35b1a6434d97f107ca0f3c642508b884656b26a9d08b0fda46b23cbc7971aa53e267a587ed1f1140a6814841720012a5e26984c5152d47c634d8908955f134c5574e0381e6380a8f7c41723b547a68ee8417214d0a0684990df05023e2287fcd63206e105c87f51e59daa56248d151a7a036469a8ecd7c91615474619e85a51331469e5a692b71805423e8d38417210939ae6d083689b9f1e7c30b860d23e9358e84287ed234d354e84780792361338669c84cd15111b46b8e95428b33422420b91aa8a1b14342cd8599183d14365ac85971699141e283850c8a2733843688d630a2533868e38d632455144e919851323d1142677c8e6a8a0f141c28985088a0f141c8f6497189f225c46a946e19a92340c1e58ce08da3473428991a88aa334745dd83cf1b0500b612c884f005a15443d88dce8783396c36883c1077e1b84b2250af8c9e1b027efc64f25a516066a985810b322f1a2c5c58b1fbd0a368f9828ca14322ec25250738196045282cd0af20b2428417c9072a2d7396c2d550ffa1fe45ac8e982f923b146fe1d0805a9d072e8c5ee4947870e016a284c50923c91696741958a804b251c2d28024a36b0c6c72787b9078146963ba923aa34737442ba5145892211fc8d24e419c8245128c9ca810b2a28b24a7d09d129e356a7dfc4691df135c63ea873a8f8f1f1c6b890129173448c889905d11723efa836c6af281501ae0c0806a9cbb438c8de40b981723972809c7c720253c4e0098f129f9f3f3c8364cc5998a0dbc68f4e0186ee0df465246298c523802187c6cb061d0fc63e883f0a30f293c52083cb147d3e9e8d391b5090a46fa79dcf3b0a323e9a8c1c22b1a6d27065258a27149e360451f40c1818227028bac715254d2dce5208a27079e293a55acab516e62ae41bb8b98892b12542479173892248b28b6c2211441454e1178225141544fe8c1807920ed3ade9a88eb7078144de9a883c106420f14015820d041e01aa13ad5a304e944ce02482dc95ef0cb4ac58af6a23708fc8d94c2f985e60c42ed837f1a3d11eeb6592fd08f53f3e7e7837923a13f3e50a837b14453c063b68a8e9d97043cc024d718596180a14ec3391d960cfa148c291053a3d2a581c0490f792ade06f8d7088f711ec8c3920523050b8e55b8fcf16260f24581412785c6049a657c5311811024e65780931e01445e50b84cd1629442e30f8420a20b105c8ba4277830e535cc4282769f5b092c7c98e34842b082410a81ba92df25bc94d4ea39d460a2a7a1c7232e5d39de7a187ed1ec5302688e8c09203137f67d68dfd1f5a0a7473b51039f32429490c8f2d21d944068338f65052e4462879d33127b64462877c68d0be50a2e14590eea183187c9b350b98d4e03e417b506d941a29341be8a40a027515430142db8c720b6a7f6d6f725a13f8e30e86609fc3384c7c9c6770cf616f2738d4d71ce13d6e0a4844e9e9b083c17b4f199ea2112a78ac077044e26fa77ed22126b53a7636192e92b593a3611497d69d1305ac78c4e7dab5a03849d64e779ece0a5c834428b9eb60a2a739cdbb1a99019603293ea9ce3213cb12807e9caf1e8c6b04641a532213c2a5854d0c8258926fed1a31e9937de34d943085170a2c7a64d779b7612e2437caff10de0cb26b5c5a91e2a14ea6b1d0e31ac6193c0934493892646ba093c12719ba0f346994ce98d1a258a43dd1ef10f642e25decce91a1a0f245d44bb7976e2ef469083cd19ad358e871864f05c5327e8e58c9f2391336e87191ba993f1ad48dd4983a1822c72432cfed10ca260a5dbcbbd079e0f246794983930647c424c8fe085070a0c1284b0b94e613346804aad892e2f72503d1dd2852429a4b8cd6b17751cae2628d628a2b0f3ca6f43e58d361a645b14261a42244148ff82f922e505168b691e523aa0be4880412785c6) (q (ReplayFast.packedGroup 6 0x38a44be82d108560a0e87c912b228e443c17c9156848f173c77085d0815f17740468025088601b4197839d070a0e7c792814f0c460dac714841308ae21dc91f97c302ea0664412887311b64f1c67d81fd0d22198c33980af1d2a085c82340af848e48fc22b9345015e0eec20186310da62024722860911fe416442082828bbb0e741c2839f029e0dac15982590bba099420945dd88ae21dc91f97c31f65104e012804d197e188c21084132f2e2c0a10bccbf0aa656246bb8a96804b085c01282ad096e1eaa2bdcdcf0f3e426c30490968aaf60b48d443afa99e0eba2a4cd47162e340c6f08cb0896f0e7c8df411f899e2aba08dce03097d00960128448815f4d1491f80af08ad009610b809b042e00943d9811b035e584404f8015023e10cc3369781152e405a08fc2170236027c00a8097004a1eccb0881b1035206bc65f863b0cda1f1402f811f2ee61aa425b821b09da19b43e285532f0216a46b5855683bf13b48d1411b842e016c04c82a7197e009433687bf00be5e040ef964b0a460084854814b02360cf2291c09916861406162901e8827608474443afa3fe32a20efc0250cda5e04b018553042e016c04c827b0c761eec02f811f04ba1aa4bea82d103be141413d912b197e0dac1c283971d6e609c92b814f024e1f4c29189cc83bf009410b805b04f619b4bc0960300be047c12e863b0d525f5410b805b0af600a66eb8028804b085c04d802482f7375cbbc90a8804b085c0bd8025012e06c40d481af2f0219cc8db82d282f7009410b809f002a06bc8054025842e016c1cf8024828b47bc85240afaf861402012c21700b60e5c1c282a704f601b41b58099004a0cc419a92711bea141416882f10c425e04ac48663028a4154c1390e503be31fc3f68f470826419482d889d015e0ebc0bd41dfa0c244d480a974922190516bc0927d0c42562428280c50dd21a0422b923f10ee1cdc0ba87150f965904bc980d7313215242ee8145140e077c6b181dd20511776be187370a0a1ba429085a121fe3384780812b12a62e322a4c7370a0a1524760876d1e020c2418090291dba47a22a4c5050a4243fc0a2cf010d75009610b805b054e009416882f1018a0e5c1c2806d06d6154c0a282bb067a0c342bd85391c56495c2a48b431ba608748058457247e21dca7293c68af7085c02d82d1072e0e148e88e3e828b016c15382f1072e09ec1b5814f065e00a405b98991bae177428281452256609c09387d316fa148ec1784d3240505167378505028a48cc2918f01242a476c24191fc8053026406b40258052085c02d8385054e154c04c805f05a60cf495a8539004a03ec430866881f70b241908b42804b0b4ca6782f50dc60b141078207004900a610b805b054e026473482d3065e017c03680c100520b4c19780c104f65f540a78397070a09ec65f842306d6115c91f8877248a5f0c2808e53268a39e42198e8901f615ec737ce6f1e02607a734c2d3299e0bd437182c5041e081c0b18141004b32fc02f8ed5275210fc85487b10f724a142ba8a97111213e40128a069c8b115c91f88772f861c540ba87d32515232e70188cb0975027665f82551195026e04e809b00b538968fa8d0883bf2dd45c68abb03be2d8269bd40305865102688c00315592e262db952a95334abc5f18301149d28f629990bd0a05202691f845710ee1c54be181751ed624ec498882b10e60674b2b93c68e6f5c5cb3e44b38e6e0acc4ab8b010bc224b41c187d507ea34dcb3c8a3c842f12cc10b8cbf0476114430d93b930662f7476a85532b125e5c3d887b71d861eac04894972dea0c4c6a681291f2e112c33994551b6610fc4048b8915ee153c19e89398a425642259cd11042e175c22884b30ea21eac13d83310dd2191c340836b17ba37d4339927d0a0a5bc41c2844b12e248fc43b8715246648fc21187d3153210cc78087d3235a24e2688c45109661d443d582a9197e0e8c5ee44b388a212cc32f92a68967085c87b85d705a211443d582a904f632fc30d868117ba562433783a31c8a344429e8e251cf2481c25983c49c4b0e148e84d1184aa175c323836b28163444059850528aa3894895839d05c65f0c808846d186646b48ec4e25a81602cca2a82551a221414154827b0c8e0dac91f846d070a21dc38a8ebf1e02389476084170f2e3f5c82486151cd13c067258f01098a296275fd08f23d246b43e986bd123a24d439e87892e2e29c451c83c91501391622882170f5643dc1688bdd0c3656241548cbf074639142eb864706d60e741c2833d061a3afc8054f47882e5faa75fd23f08ae21dc9e387151d7d296652c82ff14e93afe43989311ed5391612a8d110a46141413d832f0289389684091b11ef6434c30b810f0ff93446024839d02d92a6622b923f12824d122dfc2070ba9085e2288a9908a2460c228865f0fca186c87b85bf2b122f7433782d1070a525c10b83c5092e4b14a0985a9197e112c21d85471b4e34440b185349a2316a46fa84f90a0e2edc8e345bf8b7e11441ce83a10f5516fe22885bf15330f7c7a545bfa1ee114430d8bdd2f2e09543378e250b7e2a646884e25a1ee095422887ab04f634445ee8cbf05520e8c1c287e505a23894722850508964b4c82398269c8b09546888cbf2d8e3d1c8e88e79051a44ec8354e258f560e143f2825504f63444962861b2b12) (ReplayFast.packedGroup 6 0x3bda05cc0390aa6377c19f8339027e32fc35e823f0b7e05ac059835f2236030c16980b916850d7e1af835b155a0ac2059c553027e0cb405980c301f60b4a059c553027e0cb476a95a328160b4405983bd28aa2f7415846bd8aa63b5404f96a70d7a0abc32e8db70dbe21ba35ec09f2d4e3fbc32e8db70f8d1aa677c8dc68177175c05d45bf867e5ffc02480450185049e0c1812681874a9415b40bb817600e419f40bb818602ec02d80c301761eac01c8553090f0ce42d183170636438c76f8b3722550c5e09f8959065a44744ab82cd0586502c16940c3807202ec2a98ed5197e030c04c808d062e0ce4bff85bf197e3a2401c8339027e0ac41de967b0636121c76f923f225516fe04680991daa197422384452b123bdc2998e951d210c5e79280c3011a026401c80bb0aa63b5465f83392ffe04fc7448317013200e4bff85050672023415883bd2cf60c6c91984878f8a049cbe6830906021cdc84f81a8877b0cb41668278862f02ec04c80392ffe141413d8bdd0cde4d448a592330f8a049c0c184d30289030e01c80c3056d06ce53580cb1569030e1de81b30f661ebc3d887c900720ce405d85531daa1a0465f86470cba2f74ac48673062e0c6cae4848708224aec02684410ba216fc7448ef7043a080c103924f018603142e980af225645e48e38457247e0df437240af965a1cdc057859d238d174e3e2812705c646b42e9818323ee0c048ec933c8ba7134c3318923124a22f444c84a5164a182a243c3390636197409f827b0ba2080c10385731b6249bc16996c70a0a10b489591c71ac646e437286a905fe49ea216c7c5024e10b40c191f706023fea216cc3309a65c5c0d4859d23d10ef60d987b30f5e1ec401c80bb0aa63b5465f8f2508a2112c5ee8e9b0ce60c5cae483bd1bce10fc236842d1d1216aa1ded2992ff60b4a18bc339053a40eca25945528160ef20d9c039056e00e419c813f0aa6377c76a8cbf0cba36dc94282030f8e21bc36f82ae83070b8c1be90a28177175c01c833f197e3b540c187ab007258443db85d3012e022c3d88237034a05a40af92bb005640ec35e84ed109a02ec6d28d91062e255cbe68487024e06ca35ec5ab0ba1174e0dc84512d8a4aea0d9d8152221060e11b88a90aa632fc01c8237013e06ec0c181b905825c1c14e81b320760b248b585d28cc71f4c35e454ba966098c16282af06ce02646d04413ae7a364a179c4390a9502c6012862300723c949068e29009a0f7c33182d12b46035c21580b1072e0e641c1832f0826016c17986910f5611b47a0844f152e12cc14147c5ae321db453883c9147116fe25c84bb0f6616fa3cfc4d30f3d0bde983935b05ed1e7e2668d3e8f1332845c68d0d1796334a372d60b17191aee69f8b9d0b1234e2354ca8f145e1624544460b91b61f145cd451797ce445a23ed21b237648543c4847c892f409c8e290891f02436420381351a45120621a86a3097111f6852921b1f32398490743e38dca052c0434209951e0c2468641b1997e568c0ef85a8815f02bc0d4c3092f5902be52c8a35145a21f45144039804a00e41cf81a9015e188c74182090882612c10b8e7a815f32fc01c8ed5004a188c1cf838901e25714348867303fa613c0d484b7015e0b4ca50804b067a06c429b958b2b463ada0d8d6030a3e113c4308cbd3096081cad1957c835300943118039197e0e7c1c4895701e31a4476a85530746620c0664063a032457c28b9158807300943118063008e00e40d881a901e2584434887b70ce646cc16940f1815e0cf401c8387004a188c0318047011606c40d48443032632fc078860b05a60f84ac58c3b152e095446540f1804a188c1f1847d197e1e7c4ab406387c61eac354803908fa0f8c0578cbf004a188c54a93f52652113c48582d101e2255c430823703fa5e5c76a954d00c655f223ec039070e00941f190c108fa3b54a1c447d870e523a1f1c39d00710d4e93b8f5121c1021e7018dbb24dd015e8aa878922a100e604387ab010e0aa413d8025015e11040fe8039229e40648a190c720d2451caae88b100ad00e604382a9197e00943118691074619cc337855303fa110413d8447015e1cdc91f8039083e198c12a8385067a44dc1964039a94239e43799107241642dcae3921b1fee120401c42f1a39a435cc058f7e810f1aa401280af0d760eac043895700b6113c7a882f1083e009431186910ce646944ab81fd07c602bc340836b067a0b4c7a0835306aa46cc06b90e3092e17342368921224e44b423e91a685e3016c4304087883e188c34886731daa5e5c1f182f124e60d441ac8357041e081c6d28087029a147c2e848db8b0e167469648619e8225bc8a746bb870a1aea420d03b00551aee35d80af197e009431182b3008e023434885530cde19cc331833d1d6e4842404c54d0a3e3a522a6c54b0a9a1ec4b1b47c58b0a2e5235dc3850d75021e04386908d770a9c35d95b1089d1e7e1d186908d770094311866300965e5c3de41b5846e06d2354c0250c465284485466d86122e32334ca97242918c6718926e815f02bc01286310a4e0cbc33182d10856568c20989570505198e4be80248c634aec01245dd8b1a28ca17cc2651b6902be012832f015e177471481fd05f22f722eec0af05520e741c2839f06d6191c65f8bdd0746202217cc673050502be057832f004a))) (q (ReplayFast.packedGroup 6 0xcdc02f8707197e148405d87e505a600e431095892f2e3b540518cbf04aa568c0d8828301320aba02fc0390e0e1eac02f853102d202ca02fc0390e0e1eac31087011daa21f416986910cde5624bcb80a3197e017c292852b083e125c92085d10b9e016c12a95a3040a1ec42a78840892f00e431087011daa21f405187072f2e5624348866f0f56017c20f852b0a4a23b476a887d05a60cd6ac48cbf04aa0a84043866880bf0cdc1698cbf0532112402d804300be3adc12a8087065a3da4c3b8dbc83bb077487242838dbe2bfc437944904f1077660482e281770fdc2d4820323c9028e01280390146528493840a380720cc419a802503fa0dac31086e90d0232fc28285250a56107c38387011daa5e5c34888ed10fa49f416980c50f7a077413d8385073a0e5c75e950b1aee02ec2e885cf01ae08743e480a3092e01b47228282892f104422786470ba602bc24b82178bfa1aea05dc69111da085c05d9047082645420eec025083e00e419a86210e023b5443e852b2f2e0b4c3de87070a4a0cc40fe87ab03ba016c2219241042e382a0eec5051eb6113c7a081dd0bae49042e885cf0756081445741dda06612cc80781dd017500a604f80288c1b1f2c3c64585a0f245e48cd9021233e46743068135207d143e81a814523b6143c90740579f72015c5ac435b9d3256448d142a1882611e45d28bcd0b0a2f1a0d6c35b2235069e0d68049034e46ca12bcf7f23920a84895413f976e1662058c28d213a3e9480e898280af164c621403981621d3c329865f0c36154c5ee887d04ae00e402b943f30961c8c10194550539015e3a7865f04ae186c329855310fa5624bcb813f140e111c220821700ad095e1ef8e831491015e09f841f0cbe00e419f85050a4e14b402b895702c63da202bd119225245547b29067229a015c12b4a0785a60094524833f0a0a012412a8cbf1ed2021c4ab8a97304d1d3e3a7875a92fb0a541508f32827f04fc3a7c9fb007104fe19f897d21963c7c65f88db14920ce409f8a07009252841688f6912ae3ab4c13874f0b7e62644544a07a54a1d6a4e0c7232dee3e440108f6892fb292465f85531daa16b4a1f88db0eb63c7c391861b1d363864078887d12ae25f4c26805b0b56302472d82e30a2e44a24bec5ad11b61d6ca1f8e9b1e3e386439092bb309a3b4c02d89539cca112a4a3c957229d248617180770f89240e8e691c3210e240c8124847908e0cfa488c7b11ea20d9a437d797202621ba485caf5303110d621a92a09083113c043843e8fff14ac6ed40098ffe002403e4327864e2102328c60d1222194246dc65f0eb51d5e6c387568ce719cc660409dab460272209cdf1082502f605e928291170e249124729997e222a07bc0f729250bce39482f2874732fc1d148b1870a251a454c24d1d6521f61258eea884b05fc71b4407880e1092300c7cf0c01007e3ec801e90d3092c8e0473f86ee1cfa201cdd122b50c46201831090c337445e746778cee42d23abc7230ead0f8612683e08dbf093436f456b8c4215aa130c26123791f0e34a869711fd1d3e3a78a908e4f195c301467386fa5cfa2e5cc4f18d516fe21b811a8af70fe45bf83f68a270fe41fb87b32aa513e61c085ca833f0dfc0cf41dda2a2077489442a785520a9c228449f90d242e223ec4d52f310e0611591528557098cb1f42758be21c9cb7b40fb81f60ada084d4f304da1efc6e440bba06e403c01e955d109220840ae8135026645ba05cc30114d902ce224845100be4d62058c553017232fc059802501620e0c311833d0d2219bc33982d304aa568c0258eb7065902ce05d80b3017224b43d583f707f208143d887af02120b4c33986910c46016c2284109867e154c65f95a305a209d40248eb706ce0a7205dc0b3017224b402d80bb197e0424012838309f10426a39868107ee0fe419f8339040e1f243d985530f56053c09f9273053a168c15c82d124ca25bc954816b13820424128c50d051904262d68f050212127c3798c0116b2310c0659604816702e41cb80b28187609c8f484791e22104c1808a36816702e41fc87b1197e0cfc10885bf02d60ce40598dc307ee08141b3854b0a0a0c6c76a87b30f5e081c101827b07ce02ec12880c305a60aac339945d0d22188c937838084a3141476a827b04a219743119899070336f454b94ef0f865f046ca91e884a33b543488c990682141413d847d08da2a5cbe0851322e20e041284513997e4e345e78d95242909462bd8dbd04a253bc3e18d95214d11f61b3824108da2a5c2898505271a149c23e4513952e14140a240b9807202e419f43038b260c0a243c6f3166d0c5e2d1936705150a6673f8450817302ec05c83170532144c01c84870671144e01c8339063605a495d87ab0b5a144c1468bb722f50a6605c829900720ce418b8487863e1eac02d8486853302ec01c8339062e0c6c05c816925761eac2d68513148e0a345db90890532354a27cc62301e10c5e27c8039067202e42a9831689f3218405c803909f2255c88e44f982d2218405d80390aa616b414e95cf09f24672430c0bb017225640b492bb1c8221844ab85ad1d59218605c895902d2390495d80bb0072154c2d6829d0a0e0b0c1e0484da20a41d23dbc22f2d451af677383c48a97152ca59967b29621ee43df86730cba3c3a05cc0bb0fca02e21afced52b12) (q (ReplayFast.packedGroup 6 0x48520a5ca471b96138c2d5413f8a96105c2c04063aee2342a029d14f1f122744029904d082e437a00bc39f024a018c154865d0296005c65f80d5004a1104b7a97631b4e2f74ac4866f11125fb47ab4017802e018c15480fd0cf5005e031814b05520e141cb82d50cae197419e9063197e09ec07e87e5002e17f4313949705e209747e58a330f8e468c29d82a1027d0bc613d973108ca0ebc3dd8575054216a42cc853b176d005e06a844108423d5ca4b96f52ec616a400b88608297018c65f823b1f2e369cb668a070bae195c32e80c50552191c1b580fd070a0cf4190830d064a052c301831305e20094ac482d10882528440493b90f92145433dd15f20d23d9cc0590c68a2b020cbc48789098a1fd428a82e31205145628a96ab126224f443988992726330c65188e716ed0bc6a4b827b01fa0b5433e867b0aea16ac1788539088228e2178d6cd140e175c1788a708feb131464182ff1a2d14565d68ceb2f4a35ba178c0fd0f120bc426297f10a2a0bfc5b142f185e21fd23c4c083138a342c3c48b04938b271417f91f6938b020c4e24a7181fa440a52cc4e30b5114d63328534946716b43f28a32948f525c06a8cbf04764c449dd81291b961ebc6688db2947b1ff48044a39a28641a47b380551f3e1fe251ac4f70b5528ce29e85391b7e16a42b084eb2165281e11d93f8938b0bfc4e249db9a060bfc63849c598f231246f08ae0909b213484049c1a1da42943fe8f988c4f402479b80530c4d063e21d818e909b434c3fe8f7a8c4f601c3fc8f3680c70cf41c282b3109a3af41598125049a0e5c07682651b4e0c841928db11306189c2d6961f00c60a345db912c909b08ec988884d13823b5416a49c1adea04941598091109a410c1f085ef1b95260e31180248c7718ec9714971a4925d02457c7af277121f628f842090df0bfc63d472f8e2a47ca36ed03d138a1adc562418f831e5d8a33fcfbf0cfd18fe2a3863f0dba1cba426d497179121067b39069218e3cb48ae481d8b5649023fad08308fe42323dec30517191e6e01282dc8e9f3cfc84946bd8fb2310235dd1d728f243ea10ac2151ec51a3e9b48f6a8cd30bfc5b0463d9e520ada2c5c58b1a3918466588d4706e2340a2fec6112131174e12480690055169665f86bc8b17132468745858c7a16e22a5cf7b224a601484045358c1e1a3c95e929e8a5316a451e4513933a385485c44efafce40344ed44b3a00e22cc2c997ee892f369c0904493a14223ca216c6ab2c8d0f8eb06841713890d7e60d868d18850cd6521868d149d0cae10f916c85a72f4c1808a3e85770b2c16a424184823c62140d2df09360a02148cf172e950a0e1c0928e842f3eec10b427f854216a47ae427d9fca412c7a4827d1ea9093e455881c842f124c7ec4215a5123e3a0eec02109de42a20d8d141082e41ba0d7c263299d06b6bfe8970834b3e9482b8d030b163e920c5c4730add060e0d7805a828b003c00d85be824f56f455c411395de2c1a078c0550fe903362239754818739e439b86f3247d02ee0018c2481474404148918e811b16746c54087856e0ac4046879b04f1017e010832b059d00e637f8e128053017c01c86210aa63b546fa887d0132021c16980a3005261e2051c05f007218842a98ed510fa026404382d300921a44199927d1bea27ec3379797014632fc4e080f112ae09cc05d80c3034a09fc8718e7481871cc4145821521c616f4892912f20be3ce486140bb8072017c31085531daa21f404c9205010d0266a5082d2810f017c01c8df513f61884348866f0aa63b5443e9797014632fc1698337018a0aec2de808730f221ac158808d01323adc22480bb0b4a0cb4ad8818b1a9d02ee4eb81ac81672c141848a16815f089c089408780721884bcb86910cde017c6fa85531daa21f416980c5057616f40518087019a083c1038e811c0e1142043c2d3018a0cdc4fd8cbf010e3a2c045809727de095475b824f0659021e02d85a300b6255c6048ad115b62b245678d6d1419017e01c87010e0e14140518621197e3b54bcb95890d2221f402f827b2e0e02bc29485310a5e0ccc0b5816321fe49f47b48087152e175c2e885cf085a08143d88ec1109a0d9474740af80be5c1c13d80390c421c0476a887d05a60314348866f2b125e5c383850501461a0465f80b308221494295841f11da1ef405d85d70ba2173c12a95a3043a08143e487b1010e3adc2a7843f0186111c0a280af0b0a2cb4093912a815f3c040578217238d05168a78457247e16148dd921506fa182c0c140c3856e191c2e9912b22f23dfc7668456817700e431087011daa21f416980b30a56107c348852511da0cd2059c0390c421c0476a887d05a602ccad182550bae017c13d86910cde5e5c2828cbf018602647b48eb7028a02ec4b840c3807218843808ed510fa0b4c05995a304aa175c06282bb01460cdc02f970704f61a44bcb8cbf08960abc14187b10186152ca258af71a9d030e2828279234a05140ee80bb8e6e48cc725876c8167028c19b80b30a6a052c01c86210e023b5443e82d3018a0aec02f827b2b125e5c2828cbf2b4602ec04c87bd07c60d7c54b80c2817700e431087011daa21f416995a300be09ecac497970e0e14140518cbf08960abc14187e50a2615ec54b935b04f252b406140b3807218843808ed510fa0b4c06282bb0146) (ReplayFast.packedGroup 6 0x3e5c4de89c9292e5bd4b9093b906261ec409586772b1e005c6d6863c8257077451a854e807704ac5e585af18fe1a046b580631166362c7128bcb010604ac58288b3171a087c2d78ed50aa631fc3408d6b00c61f2c1ef80c501aa363c00d81c919a60d0c46893fd13b615dc0a5816309e613b40e58eaf0ad607f401d4d8f81a6035411d8db3010a04a26c5c083160a2e3410f87cb24aa360447a8cd307be072439f8da7194209a41c289e682572f2c0418d6b00c604ac71282ff15c25c9c5b0412b8cd22f2c11d85af18fe1a046b580631166026c0488129024a36cc06281c905fe088c3e583cf0256020c5708c7518aa5c949fe8c710aee367a6bbca932f063f526b5cd6b116535b6ac2943c882b0e7c20a4d6b97b22f2a3b8c39f099516f68028f3c8b031f1426983428ab71874290852b1d3616bc2a98483004a00a4739809b04e20abc2258493ab624a649ad448380061874249432b86564804241921c80bf32fc30182cf0ee2017a249d7810f565e5c2de4415997e1c8c13542ef858649cc17782650f76105486a83c4839b032c2c984930b8904d62c48767038a088c44b8891106a2234494848b03ce4f8c2ad8581026a07326b1cd030d1a3482460c587118133161ee91f099070b0c1df820f12b52cbe16182cb30511cae3958f5e95e32cbc7008af106e2176a597ccc5165d2ca656084508ce70e0c1cc8be91ea62b42089c67302262ca2093cc832f86049a6a9c525029934b631c8fec9a471f6c7f944bb9c0612ea4f7c9ef287933f68f5878723d933ae11188b48143026c0504b3d85f60c141838c7b1a1a0d2c54744c98992585a431d65910c527e6b0b88f5126a1f54b31871513f254824a9c2b91cb5222648c87b7a5ee21ccaf246018fa633f2243c389167910c67b09113222a4484aef80550c5a10c201ec1db090e0012004c03d1d4e4a4c00488488b7f1ebc4448db28a9708a44a9432b8922152a0eec01303b9007600e85be839307248684147844a0caa05ec1470179109e11885c11586020c3db4425884a333a203c427080d0ef62d88600803f08bc00f431780320ef20bdc27b062d009e013817a9197010c465402d849200b2668ccbf22c11f1e65f87c68b7f003c2df4477a4fa11da661c24b24bd330638f875c930307dc4c04ca78b2a0b66a2682d905112a4e1c28a9299470f6c3e587150f591cae267872a9933133cbb547278cba1c9a641c21f0442088c50a4c7f813643a2627c9830d211ca607687288f833b3c653427181da36c20e9c08304e104c609887c103a530ee3ed87cd1a1930961cb82b490e34b344384be784260d947864bcf831a0d825e6c1a914592f2eadb8e9297930ab402d41219cd60da406a8120978f03b40c14bbda0a62b262678bb09383429456489c0975b026c5bfc003002d2df62a7843e91a31da410f81c30b3623425bbc59713f90c7e2ce89fc84eb0c7c13a45e78bce51e210bc2171f052d0e974923892b751c44ad4b2da0da0b72581c60b17392bd63ed83d706e21c54ab08d9887cb58fcba88b6104b20f944ae434386862ef2577c02905ba1abca0581b886870d0cbbb8b8c86870f3c1a14acf8542477a28fc87d0a3e3c4a564c61724352b1628c8e5e955f0a4c3fc4297852e3c82027c0fd1b4e013c3fc4a95a34616a22dec66f0b792a4608787f89017202c94b4a719d020bd2144c769079a0a22523c6af168528e6b7296168d3b54cc0ee869c946700ac134832c863b0c741d547c3858e0182273c7d70e79077e2db869903bd0ac6158805a895b09ec02d85a281c704d4018862d24d2233c3e188ff1c12139c22d80e309591e260fb810303cd182e305878893a307b43be8dcc938b1a348ae4775869e1d5e12c94ce812b02546c8426b93ce5cbc3ba826b0f5e3c743ab49ab83f6509a4a9c30506f20fca481c2290e260df46cd484180b63d9a3fac72317711ee63e6868d0d851e26219846128ea12fa372c699098a386a35ed3bd112e205c4629613022d189e3ec84c9276e48e2305c4330b771ecc91043df81065084138c05b0249060e041818282db020c3058cbf02da058c6d982390307016c094416d8c16020cbbc816d027609c42a7818284e31ec498c41838706020c0c1823907be182c0b685bb1da6189c077834b04e2483407e811d0cee5284128884122061ae491641838bae060c2d6860b197e058c6d992be8b8f08ac2e3819c8cf71f4c35e467792a61142313c08300b64b5a305d133009a00922f3c08315360de4ba0440b88165142119c2331a1208a458e4233846208ca2ccc36f189116160018f928b031f443c94489a3c2474c24491dc8a97126c4d5453b84720ebe04d93f886b34c0c90c42f1ac9a3d9a168c5a109d6378c2ea87b92ce1078e5348a171bc22a320efc0e11b1d052e30586e4827f088406581e280a70d642c24017873e049400b83af0552014c16896f5197e034c012809908825d8c7444053875e0aa41cb8017070a012413d836b0106034c16a814b0cba195c029842105e1014eb7a9497197e03f42828e89009e063cbb1844100a617f409f8cbf0fca19dc3018a031d71052e19782d50182034c65f8049047604a40758db31d1205040a585ef0bce077c2d5831282974c440a543af802e145402480d3004a0acc1d792ba8a2b587cbf043af82c6174c22742f1816216b48f390b122e6)))) (q (q (ReplayFast.packedGroup 6 0x406113882b0402066406d80dd02aa05446f240af812a02cc0ba83db139609bc113805304f6005c16b8199029e05540a882cd0686334c0e180af05720b14b5081010652220c442887505f20802194c1c315560eca080c10101b603746f28fb685f3005c2db87a90eea3402057c1c3044e005c9d58b0b1a0216dc07087f7101e5d4c05742d7812a02cc0ba83db04de089c00b8825104e21cc43f82f906520b3616182cd05ad0ca60ba83db002e0d0c66981c300c620e406c86c705ea1e84a0d4063802e16dc3d280631a010be63dd86a71a0216dc0708839037e070ca7b8cd285af5a8401482d6850f014c00b817502ee29a41558a8684df19b4517423399ca2e94a1e8d5a83930084280415fa4762a1204ac01700a6020c4968233012a07245398a6f14d21f6c137814f02be05940b481cb145e2a1434986a7150616dc547822307ae1da4b6e859b09424dc41a293c084df12d40294233810607760149730839324b418481c91a16376402941cb85f21b8a04ace3904c61efc15782f509ae02520e4c92d0612334c68687690fa61cc40298343171a08840e18d0d2e0e12d468190dd029e5a6a031d2cb2755014e0298083125a1d12029c053002e018c2bd805b002e018c973805328e6072415c8dfd12de3c12031c1dd00a6018c398874520a6072c8bb823318fe1ae48bf423380c61cc482981dd00b6072402980172756442482986ba8397016c00b80630e62414c0e4836503ba014c16193ab039646044b880a283bb016c029801704661d140ee94971a6d08ce0e4805300c6005ca809473046625bc54b85b10ad661941e68ba1145e24fc55d4233802e014c2bd82b928e6016c0e480a31e090776a8083428393014c40a8745002e048611d8bc680a7005c14387450106016c9888287002e1d14076808300b6018c39883ab02420d444ad83430392014c0ee93aa80a7005c0318731050e1d1404183ab024203b41a8895b00a5077663f8f850d723df4149908480a70a1c3a2801701da014c93982d513065e5a029c003050e005c3a2808300b60d0c03187310fca072c0ee83ab024209b465f81d31b4e034c062949704660d9427981c91c42014c3b094cb04de053c0b18f5f2c6509be00182c704de0d441ab8ec5029a45a466187790ac24b743128f4f10f5048600180630e620a1c3a28083002e016c1d580fd039232fc23295f7299e43d43f287bf0f7631fc59782c50fce5b7c1a181210c0a187c197884d0f2e3cd4b18917c850f072400b834b07060e64194805b0bae171c12c94cf152e0a1a2e3c063060e193c50b95e9151516c61838a6e8ad70c1c5474329860e29a20e4c329010607243a2432986d6072439281c900b6005c98887448393018c00b834b0bae25bc3398c1a82533ffc38b406380c61d144fd812880c7005c1a58129306607242bb83df018a0774031801701da13cc0418129197e08cc2d885a90b5a0ca431793cd28020ae467b98668653026ca4b80d3197e17c42fb85e90e3a1dbc27886fd23461b9c9298ca912be051419441c987be034c06a81dd002e13cc61d81290b8e17241b281cb0ad6072435398248393026c2e481cb09e607742e383cf039242241498f808c5f1a84709456b84460f3c0418cbf289a226c47888fd050a21fc44c8da10ad5172679381288b8f04a479385b180c6005c2798083160a087c1ef80c503ba30ec16f83650396171c66997b30b61171e001801728061efc3d98aad2e6116c62e488f3125220c4478887f0686334c3b481c30512221c914813725824cb46be95d910b655ba2b5c083079e0fbc1b5828509fe265c186922930cd07760ee8d0c83970d9427981cb0b2a0772279c7bd16990d969618c1a83bb0c1460f41cb9f2a3422094cc1d002e04a40ee406380c630740e581dd860e2a320e5c063183a005c094c3050696342a031c12900c6020c02d84ee8253018cc19806301062b4400b8b4d043e307c60d859503921a9c0949479182a51340ab88f31062268c5fc94730e4a0dacbce82848393307c00b80ed169a306c2ca87cd279a500415c8bf91e0a1ae43da41299dea005a031c9fb0e8900ee6938d68802f018c63d80630076295c1838bd7002e27ecb5a892d0bae0e5c63c87b115c231dc1fb8b611ad2135410288f11ea621fc624805906ca413c62a406380760c0417d8a43145e25ac00b85d7042228145458a17151a5ad41cb87b1151e0fdc0748d69040a29a4478836500b221fc186922914dd00ee00b953100c6072400b8129010600ec0e589fb2a020dac1c18b3d05f631dc63c8c490b2a193c8ba41cb8392005c094808300762f5c60f89a1183627eca808c1d070603a45f441c98bae005a094d531002d03a692a88f5126a1a6c47c88f10b2a16c43e9837712e61c540ba8ee92ca255949308cc50b8e18bc32587651595018e7838b4c80772b8417d8ad0802f00ec00b886e8077343400bcbcb010635ac03188b30f9600ec00b8e25046603a45828b8d1f2a495447a88f310620b74062813719a61cfc65083850252259430e8bc48253272406280d501a604dc6d08cd305761aa2074c0171c4a35ac03180e906fa59bc3344017979635ac031809b024a031400b80e9045219a44d383cf2e4a225c4ed8835062615dc2d081e7038a0bfc63a40e99796020cba6401780062f2c04d81251166024411d812901d2) (q (ReplayFast.packedGroup 6 0x1c3c38880170d1a1a142f142ab8106619468786990bb60aac603864f0a02162c68e822b1ac6593a280c09b26210aaec3280830bb65b34155858b1a3a529c65244f386d630bc1558af08943347c1a58c8a88e31f5c4f98cea88cb28bc1e9c4cd1739000e0018ea0877b000c28f41a78006069a1dac0030c79019600180648767000c33c4365800623aa1abc0031de10d3e00184708693000c764434580061d221a0c0031dd90ca60018afe85af000c5d1424b8006499a10dc30909aa5f1209ed4ef09d6433a05ac0b5056d04ee90a922d0d72456205ac00305ae092c05a8f930caa38d205ac0030d9e1b5436b861d2b56206c74c82d7041202d4157884700925e6c09d813d00be57d417585b90436502c17cc23b04721f9216bc00305ae09ba177c00305af194c7d642cd80060bb46ee426f8c3a3a643304209816a020ca0582088467000c1258fe084133ebc041978c83e31ccc4cd41df8b2a0894a2692f3026d0206114808083ab08b4184869901c21af46cc41cba9fe398c5ea41c99b524f320ccce6d0ded057e5828077180502cea48908d082e46ba042c0110042072a031c0110391014e9e395471665005e10481990166077c0af8c3b002e07540f883d90466087c0e18053194232e465b951719661da44d385b50e26225c44782012aca21fca6840538332057c03181df016607540f88233043e30ec0298017035e098c232869304de21fc440888f059a342c1f7836b126e0212166c3d9050e34346808d050ed216dc3898950850f0df4bbd426f80c6005c029826308ca1efcafb82b903e2057c0ef80b30332075411981c307660c341c28362846730ec0298017171a2ea45ba8ba7174208a40d7837d2ef616d43898b9d2a56223a0f8c1d50332077c031815f00a6005c0f882632bee11941618cd319ce338c5cf806d070a57d20f8c0b300c6014c00b810119350756059806300a6005c0ea810100a6005c1438c9a83ab09bc0af819903aa02cc0ef80631876014c00b81f1171a08a41f78b75111e098c1e9887f076a57da0f8c26f02be06640ea80b300c607c4119426f8166014c00b8287197108ce059815f00a6005c1438ca083e3014c00b88e7112e223c47c887f287a0ae4afb8263196e35a4b668cb483ab014c00b836b0556399a0ccc0b300c6057c61d808300a6005c55d8b0515da2c841eb81af04c6075458a95f703e216dc34c82b905862bf43b4943d10fe2204447895111ce1c4c1b582ab163102ce0af8063010602cc55d81dd16422c140ef8c3b00a6005c0808afd03322f640f8419981060d0438a97d30332223cbbe419990fe020c00b943d05724eac9e68b150d265c52059c3db00c6057c61d801703322e3468682090166342c12c8715299e57dc2328d0105720b0c34985b72176334a104c06317b2014a0ccc01704120b1c029806306de057c61d822903be0fbc4498875104e06640ba8cbf073e08cc232825904ce0d2471a830d0676053cae04233813657d2104c36f00c6057c61d822903be0fbc4498875002e57dc12c8349061a014c9e686a10d4a066465f8e351a95077e031815f00a6005c080834283330dbc114806302be30ec00b83ef112e223c47c887f0332533cafb846505720b0c34981df0e2a08241198b812e2a2e72119c053002e35a4a1e96cd19c9082602980171a7e1324b66823283bf2e9c6ae943d19cd06661b7806302ea057c61d822907de224c43a88911252225c41a888f04b235941a4834f174e357418687a713ea005c076805305be256c67383bd2d9a3562059c053002e342c77496cd1a11018e0ef82d702be30ec104826f00c6014c00b839d073e02cc0cc8a69151a29cc4d383cf1aca223c12c94cf05660b34177419982be014c031839d024e0b5c137819902be014c031839d016605d41ed839f187608241b580170612342c38a80292e62334c0e187691dfe34049d594cf057209644f741df85ae057c61d820904de018c02980170552533c1d18bdd073a0e7cb98812701660be46698d0b14e6340465081c30ed2077a17cc06306d6239c447830905df29a45378a8d15061c545c442d780c60e140294287870a0aaa0f1c8f3106223c443f8d6d026d07761108223160a020c53941d580a6005c1c98263126e0214031415f802e0d2c00b8053012b0e5c04a410181da32fc177408581da32fca59826315f20b1423280852be902be3838f1e80c7018c0298017012b5314b5a9473249e15ec1638095056e2f7416e940b04aa614204ad6a100520b72031c01703ba02540598053002e32fc1a1806314e602bcb33826305565b0415783a3150e01b432d8b9f151902be137806314de070c53987db012a02cc1438343024e29a41b783ef11261e64413830d015e067404a80b3029e055c19d870702bd02be5398053012a078a031c053002e018c13184d70a460aba031c26f0612334c0e1809501660d0c0cc80af00c6399c41a810083330c24650406384de070c1ec809501660d0c44280af002e0dbc0318c3b04121da4a1e922905720d149d589090d323402080c0950166014c32f959d041235f40af40af812a02cc0298309194202bc03682af056e096432398792c76342a057c095016605d41ed8309139609bc113805304f602bc7a28dc105ae21e44158101033207547b742d780a60abc12c809501660c2467d98791a15) (ReplayFast.packedGroup 6 0x2e743058ba509aa005c59146a1802e2e9c3eb8083145e08b41f9889711f21a4c5d284332dfe2e72349c6932bce1a841bd809f16991a8634995e700da020c517808f16051a4e3058083145e0dac6cc8895123e005c5ce846524720e745a64685b09a0f4e1d08ba50d0a23f444c8083145e33d421183d3173a264cc478bab07ce1f6c00b98550686264c4c8899515f6007ca008b608d0b020c5178ba509aa1f721e9c4d5045a1f6c00b80e10d3256b474e94eb118e2264c2a878b1751023e116801701c20f4c6769301011e1e744078ba7117e519467a43d3894e0f4a33cc5530ffd19ce63f93cc853708d40c294868013182414d80088cdb340478a8b048cd3032c55c465b845a371231ec26d111518be00b89cc8c2b400c28c90b68c1f4a6457b460589361244853448980665f8a195c32b091117ce0d497b08bd30c1c26a87d500ee0dfc4d595148bc75cc44ab4327849a1abc16a80d5064e0b3a1aecc9925290d561aa835d055d0a5e90990ab233240e48f082971f390ca600d83288bbf496cc3045db997e36a2011c023198917260118ca28b8f008c57a442d804610b22dcc023269116de0118aa28b6b008cb7145b1804655922c5c023120d15ee01188388403008c100456b80461fda2b1c0231075154601187ac8a93008c4aa452380462412280c8a91f2113f626a90ae823b047415944fb8fb25994b4340bb8c3a02ec30142d185a21ec43d7813c89e70f7c014446f8c2a2efc999889f0bbe2432205c29324950fae0ab819a86e7218c4ae412984f6020c02d836b014503c687980f122463d8482e88b90c2611043fc8055222903c60948441002e0dcc0788f791ee212647974373a0ee3edc24c907e81e30dcc078918c86e700cc3098aaf2496001c02a88492312202c7e64129ad9604a2155c0551521078e27e84fa8167451405941db8f760d1c9374121845a614a080c91303b60b7c09040ed81da00c473c89fb020103b664683eb0c8e00c452d837318c6102c57181e306f22f6c080836f18960aac20a8c57199a225448f80ed0d810fae080840b15c6078c1b98c6306de312c64687db06f22f6c0188a5b082a315c1e58ccd0ed2224449483eb0dd203b43c743eb82023bec0f1437383c632341b5840b15c604045b283eb17b60dcc625805918ae20546448cbb061a1f821f5ca0502010aae1b5840b15c604040188a5b07d6318c1b7837918962f6c3918bb905550fae0188a5b0bae0aaa0f1cc7116ca0fac64481e318c604042c9839b0b5a447a1f5c1e318c65c2408041e38202078c0188a5b08162b8c113846f07d6225c27985010a3f15dc865450196ca00c452d8e0f18e113ce0188a5b09a631c20f1c40b15c600c452d8c89044e11bc1f5889711f2078c3ee446f96ca0f3c646440b82020e84080840b1bb22f6a205c1011c9a318c0188e79223a04041b68c4b0e464bec727830d16ca315c2058c8c821b043422741e38062078c52d42ab9912078e2688c7082030404631803114b62d946468e6318e10406645803114b624b457182270bae3224c30802903c60ddc08041e38bae32240188a5b30c223dc48f88f5126a13540f18c8b05562f6c327860107df1e9c7b542ab872e44720f1c1e3125a2b8a0f1c0310052296c1838bdb1916089c2eb8c8909aa61841cb94a7020332345b28c4b0b2a01640f18c56806300c41f381010242244c155808315c60de47468895123e224c49a87db04520fbc645864f08de5aac3a18d5f190e1e9c62586bf0136535c7a88c8d0f0e5fd21f7c12107de60cc64443ef80620f9c080812112260aac0418ae306f23a3444b88f9045232347028c70824300c4155810102420fbc14682ab0062020c18284f316622c5c55f83cf199113ce155803106f23caa1f7c3e70aa20c142d6828d22590aae080803117b60aac0908c2c855730540418ded16a22b5411487db07ce133c2c985c511e623f4494889907de2fb4618868d1baa0a246158e0d17f50406155803107ce13cc0808bb689e700c415596cd17b2020c08096af07ce2bc4561828d0a921f6cbbe8897112223e449482531776360c6748cf085570aac04d82b7013612860488b2916fd0aae2508c890062020c5718c8d0556026c5038c7d0d32191c01887db18e22d94262868d1d52239a250c031191a1284b378b64894300c40418ae305570df432f8c8a834b1a040f140e38f9a5522018c031094260cc01884a113fe34746318b9101c61a9c9d594030572335cb778d2081c700c425089ff1a1e1a64690809b0106176c68e822b1a0606946b1897f0be62f6460385ad1e9d00c604185db00620d2ca9882390556038c2eb8c8885570d2c64680ed8d1a31c2071cbdb0c9e35e463e80ef030500c663187310106026c0768d1b006230bc60380e326223472071c0830bb61f4c327894108461704a8685008063026c4ea89d30e62020c2ed80fd04f65b3468e80e30062133c6814031845605dc38987d32cba503ca1788f511e2015449a88bf0061038e1b5898f15e100c60bb87130456503ca3787d32a465c2c584942f0d96192c01880e32c4103b607687310106176cc3284f30556147cb6683850b1634747a98ca48a3f1cc40418c0707560644280823b0ba23b9494c85630b5514063278d0f0d321f4c4ea89d30106176c2c58d1d0456593cb2e8a390c4e183c47a89350e86))) (q (ReplayFast.packedGroup 6 0x3f9a088c269179d02c62e588e12b25025603b821f1126225c413881704020444500408f81621cc41358b4d218a02540478ba10e263dac49e8899027a2e3413b8a2f127e05a213bc0950162023c5d087130e6209ac5a690c51ed624f444c813d171a24ec47c80831576026c9588ba52c2e0d7407792be827b025400b8d991d1a04f2135c095011e2e84058801704d62e3413b8ba5024610a409ec13d145d09de1358b8d051e2aec160809f16ea023c5d08017012a02c43eb828f1576020c517822d07e6224c49a88df0e261d0c13b9410851f02c43eb8095011e2e84389801704520fcc449882711be24d49f495430e8601b413bc423114509ae1cb8095012f005c88e4095816209ac55d837f169a025c5c6836b2a6200a404a426b812e11e20b4c92d157503460b4829a812f0dac058837106fa0dec5ba8abb169a025c2228ba4812f020c51783e7043661841a188f113ce46d497b826305724c8c5b0408f81620344517826b174a025c5c6808f15760df4091409784ee2aec04b823507324bba13bc26b174a034451780b104ee17a45a64277816209ac5d280d1145e1354b0b88f125ee23d449a88270faa09dc5ba9663053e594412c806d0c8e309213bc017071653141f2426b84d609dc55d8187012e0e649bc427784d6034451782a5016109ae00b8b8d01a2023cade80b10fae2aec1be83f3112a247c44b88c5145e182c5ce80e10a7e26444ca846509921a6436193e71d6a56b409086650c92192c211957b0152535c45688ab16ea22dc480876b0b8d0346058873101062aec13582770f660ec4068835c84ef09ac9dc835d0162020c55d87d30a760fbc5c6426b8162020c55d8731002e09ac13b8ba52c2e23d449a828f05d22d341c7860085d3020c55d80b1002e3a14b2a8b8c851f020c55d80b1002e09dc5d28e85171a09ac3d983b1173a48e4a988b4c84ef020c55d80b10e6203469dc87e3175203445c6426b81062aec05880171246249447c88992c2e2e949dc87e32eb62e32058c2e9145e02c409ec083157502c61748a2f04d60dac23585c1174e005c1478b8d1d1a2c8c449835d11be026c0588b4d0726197c5ba844f084610cc13b40b185d228bc135809b174e02c43a884ee816311ac2e0801704d60dac1478b8d16460d749a38ba7132602c45d0872108c21d5432c813d213902c6235801704d60dac1478b8d1d1a224c46f8827268e15dc5d38aa7029e02c429b84d907fe0e245ba40b188d60a3c5c6819301610ba6135836b08d61f645d384d502460ba45c6413d8aee0a8409e84eb05e6374213bd411174109ae1478b8d002e09dc55d826b16ea0dbc88e426b84d60a3e4fd8ba6816317041bc80b11e5509ae5c68ba704ee2aec235801704d61354517828f169a0de488e428f8136197c46d8caf08a109ae5c68ba70e4609dc55d846b1326005c59197c506f20d0c1358b4c84ef2e9c13b8e4d171909de5d3846b07ce0a3c0418a2f09aa005c435809f0cbe236c7f7932f06660f0c13b428f88d617045d38017169a13b45c683d317420a3c2898b750e360db44778893111e21d497b8ccf24da13a2289cba708d613b45c68083145e135400b8185132e09da147cba708d617042768b8d07a62e845a68083051e144c5ba428f973a1a642358a2f09aa08bc00b817f0e360db44778bef0992224c14796588a2706145d3846b171a020c51789970686086a276ce4d174d13a63ab8b6088d72e9c5d2984d1576175c5c687db045211ac1bc854b1126209cc198a2f00ee132430593e91741132651787db002e2e742328cec88d72e9c5d29833174e2e94235839f169911ae5d38b4d0cbe613455d85d7171a1f7c4c88995002e11ac4eb8ba116ea0dbc746889311be21d49c98ba90052467c1ff9411234218b436986890d063bca23cc92d171911161bd8371169a0b045ba43ef8452005c1be97d7112e23e45d284c9271611e42148b9d213a13a45d040d18452005c5d3837d2fae224c46f88270f9a0fbc32380d117424fa4728954281a308a400b97d7112e231440b89930a7e182c5ce83a7145e1194ad680e12486045c67680a900e655ec40280d087df08a400b837d2fae224c49a87cd13265aac5d0860b173a3ad451783a781364ee411d83131f2e0494b7a87b1074b04ac6d3438f974e0dfc86283ee854b1f8c40a96b5054a2d3449f8ba0871b005c8ae42e986d60e9c1c783a515762dd45a680772c2902565178095102a40c45b08ba5056e191c4e742a58fc60e5c5a693b90c1628bc78a8b9c84ef0d0cbe2408f971a023c5c68685171a020c5178017030e1a4c5d2827706d60dec1b88b4d16ea58fc39695ff2ea2393c12c8b61173a0d0c06f82e884ef1cc4350946b0e1a005c0418a2f045a1f5c1f98893126a1cc43a186470d42113a04bc4ed174e022c04f8083030e025c873827705360e34ba88445255a119419997c0812f13b45d3809f169a005c036859f16ea025c1ba8b610f6e096c42a82a4812f08d404b84ed010628bc00b806d0bae1a946fc8ba489db08d41d390511191025e0418a2f0116025c65f80d901c2092c5ce84ed0866144a352cba7046a027c5a68083145e022c04b806d197e15dc9068ba5045e43144df8b9d08665d4413b8b7523c62d8407c899d2172092c2768e14811f027c5a6808f06f61a163428ba6811f020c517806d011e) (q (ReplayFast.packedGroup 6 0x13cc16e43ef9d46576a1b6ccbf097500ae701802b06da49ba0a2ccbf028a0284001863087cb580c34f86a3007d0d6624a8358876308b418483b086db02fc772431da9ee0b0c7a6414d8e463722095c6fd1b763fc208ec12501aa525cb7a83c727720c4c11d87b11dca3e5c08e85e50bda10fc0958db2823b0494b7a949704763b9408e8f9708a20c4c9dc87b10bae60cc041938d10fa153c21f85f51b66053418e96f501060d9c1b643c7a1ea0acca3c43b18fa210f4207436d92b2043a046c7cd0d1a02321aec7a70cc506960d2925485af005c8a742abac3a1912152c7bf0c7e1302121c08301365fec0924003800636aa0b6c02918fe026c2a98ed50b5e0094298862303fa38a46278b7f1ce615b40e483130cde0b5ca4b82a1078a113c193816d21c651e48de41ff8d82206483941b3803e6182087c10f1ee6026c04bc097021e3dcc0d99185088e459a0d9c1b3005246820d9c411021e3dcc34096cb090a02748c8410f836601b46fe82a5232a06cc8c2907900da37f42048849114a18640878945082e123c904919d0ce25e04acd81fe83674474121919f00da11040d942a5a30a211438b410f89e60a9203dd1951ee611048c5805520f200cc88e8dfd021e0aac03d85d90c261fec8d09269085e129c25491910052385c0924243a2c6465210bc487031a135c24b42138db2100429085030c0619d41e341b39ee641e48c5919500aa3b2a078c27b005203c2089c5db24e502c638380b081672c1450b8a09162902c61f28cbf03660ec421c85d7250a17443d887af0a4214bc2a792992656083405880b302260f0c36d8709293e180a089c7010c1e0cda059c33107560f0c13d85810a1d02c694287b10ba2148499592990bae0f941d882d10c160be428280b107560a9c13d8557042e4bf47d39031016502c62e88521250a1ec42a7821302de4cac94c87c90bae0f941d886e905a2182c17c853f0a0a02c400b808f1d1e0e9c1ae811314e62c2c336913e8227005c1b68d3f04862a3a058c47b02261c2438080b087cb4ee404d85d10f62148478d43d3a24e44942429130876314ac2e841b387621532058ca6b12b22ad40d98a091db636c4a7f80b0876314842e843a7802e2c145908e1f16350e3e5828b211bf62c6a1b6c37d19d622444948731079e0e3c2c4836d19950e3e168860b1a720df46758897118a205c10f838f1512338498095ad1d6a01b42118647101211321c7c2d113e20e9a1c5c09b08a10db6282853f0bae30ec168835d0dd60df46758897111a20d4ba1848b02a2139446a884b1c4e41a21aecd0b1aba4a04a288897112220d444689291aaa1624245974319961d9c0a886cb2582249a168c5a105a10d562b8856f0f7602dc469847283130d440c4433b89aa356a193c27b1ea23ea217cc02905f2026c9dc823b0f621ecc22784510626188c0fe97751a9a17bc2fd809b024a3e5c02580d3087e21f48544325813e3fba17cc3250f621f7c01482f90b5e1eac193809b140e0494b7a8f971b4e04ac33b959f0cf22dfc19f4327862600a2192d3b90051062e9ad8547092504a61ef805f8c3e48f465f80f7088e04a45bf818b00bd09fe00b83432259062e22396f50106187c2eb9833277208ec98883ab0f561bd433093671f2e0c9c8e7405f81ee111c0948b7f01a6525c02f861f031651e4192827f26ce279213fc4470c3e194c3a587532b8a0d94430827e864b017c07b844702522dfc06994970c3e4a4419286530e961d4c1b288610b5204ea0c5c0f7088e04a45bf80d3292e017c30f818b064a194c3a5875306ca2184567432597d64d9c394418b81ee111c0948b7f01fa187c0c593671381062e07b844702522dfc069949700be187c32989fb0e961d4c1b2914f10c212cc8ef412981ee034c22396f5292e020c02f804b0c3e5404192865f30660d544cb888b021204a40c5919515363184604418ba71a149c0c5833a8253540406994970bce04a4871835d2eaa4e34293818b054246f21aec08315b62ac46488ad125aa2b5a1aac0f70106540419298331372197c223949700be187c32383550bce04a4569833f3066020c09e828515864e342938571054243bc0494355864a26e407b98330cbe111ca4b805f0c3e0cfc9c685270ae20cee150919720f6447c7ba829328f10c9607b80d3088e5bd4220861f064a4d9cbb18e89067d0c9607b80d3088e012c157835d064a370c13483551d120cea1aec4470cae03dc02f861f0e4e154c19f949724a621849c6831302750c96a4b85f7293e0a7209dc2a102750c8e15e83428597005c0478b0b19c228c43cf8a8e81ef012c01497ae80bf0c8c30f84410052017c16a8325059603dc21584810cc103de2208325197e5434025861f1f56194c434842b01ed017e32b8cbf08825434025861f00521abc16a83250576017c21584ba864b54346cb43238882234c319861f088e5434bb68d7f06461984469950d04ba2dfcbb693771afe525cb818871271a5352191c7b30f7e1d641c48cbf26ee5e5c3dd87bf016e36ec27886e7064a0c8c41e82d4854b3f4c8d0911d054a4652179d23715b50ba61e78cde854b126400b40bb9fc61d3405d406380c62dc214dc1570b1e13ea147cfa3214902ee3a38357017509de4be85bc84d727fc01440078216184caf687f91092001c40541698c72186c36f413d9216) (ReplayFast.packedGroup 6 0x23f44bf836b15b21f3c02c8bf307be05d42db80c5271206fc25283c5082231fc1f141f382de07cc526950101cd07ce5f084c316ad077e5f08b57010606be2618a4c82df51cc073415b983a04d62c8976e8257133c60e411b8f9e5c8a073cc4516ae04d408d8c0f0136039c17f931117c1039e08d8c45181e2d5c1e78223025630742ce868d01cd04d609a8c0e8257303c0958135949a398c60e412b84760b846078c1d0476514444a891f112224a444988df079e088c4d689a90d1a37544fe84c528761e5461e8bff184e1e843d187650ec6074430580ef2f7e3b9461b860902de15143168ef282372d5c6078c451882142c1e7935f16ae303c6228c41062a2934041811b0d721a348298ff882372d5c6078c4518820c545268083079e088c8c084cf153a38ec1448c3d12b238345ff40e7875a4ffa072c33f081e5ffa059d451079e51f46be409d81662c7400b951d013a2c14590808f079e4d7a066d58f0e0604ac228409d81662c7459087cd013a08e404780cd289a23dc48f834b2a6227ec5708ad11fbe2c7a066c0b3163a0ebc072409d81662c744bb897b142e0334a39809c819b02cc6f98b1d16422bf40478e2d05124e9c0ef40b382360dac40a80171642023c5829451112224a444792f7079e039c50b813502360dac3e680b3081a1ba41d8879116361da406640b3802e2c840478b0528a222444948897118a205c1e780e71d3e285c09a811b0f9a25dc4bd827b02b62c5428b80b30d3225d498095ad1d4a03243448daf0c5a243c3f4873916721e420adc08f16422c141e780e7142e04d408d836b12f2056c32f88db17725874374871f1c320ec471a84691635056e3058b19002e2c840478b0528a2223c97b80e7142e046c1b587cd163e3a3c38981af15c21a6c4ae85b104b2279c57e40e78136039c5038b1481cf046c1b59875011e60cc04d811b06d62c8400b8b0520a65144b66888f15c20abc97b80e6826b147c00b8b21011e15dc2cd8b17241a2c14a28888f0b122c6c1688b1902361f3458f90531d1e1c4c7068afd0b621a6434d8b15035e2b8208dc08f1642046c3989833142e04d40ad8b1b0b1207ca0adc11b02b62c5c109c5a1219507ce00b8b21160a51444488929112e20d41e787cd16360e3c1d387671462122c96080c90489056e00b8b21011e04d45829451112e20d41e7859b02b62c6c1c783a70a22122a0adcb21011e166c00b8135160a514444792f7112e20d408d98331d3e285c0ad8137019b033457e415b9642023c00b8135160a514444792f7023660cc50b82f9018a033457e876927ee0ee2081c6e90f9a040a066ce5b2b9e033209ad7090237175c047811b16422c7c379859b002e2c141e783ed0f425b5a08dcb1f011e2c8400b85d7160a5144449889711be223409a811b162a182c58c815b0b9e17443d787b30406081c93784bf08a6108c9f28b1b0ae213642a0415b811e2c5c2eb813502362c543058b19142e005c5908b0528a2225c4468835079e07742bb85a116360e3c51881c527c6395424584e10192118c411815a826b023c5908b170bae2c141e7801728a203f418981350b422c6a08dc4a703ba2c14590897712f6005c50b8517023506ce26f84068237038434c87cd07ae51446768eb5256e33640908897111e192c3248683019223142578daf0ff61fa447f8b390e1e148a081c647085a1c343aa40cd85724c8c570409d83662b8203dc4330825004e0098017229e02bc04e807b152e540cbe68531166a06e425a844312de543425f981d21e901ee04e80af002e453c0099241019a01ec0238af308425f34221809f0bca2a3460e84cd21ea34f4a8693ee819b0274920808f102a02bc00b914f002614b429585a126c65f346aa816f151a342c6ae85b3020628c204ec0af00f6110c65f8017229e004c158805d019a084c04e97cd151a133408d8d3c813b175c062958f0b9e07cc04e87b309720b2a109c05d197e453c54b811b84aa232a066c26b05b902be04d807b8026005c03d85312f9a0adc2d18c1c80f706e400b82b70b4609fa009c3bd0c3e111c220865f002602bc88596a9247a003c0dc811b019a2c745908b1715a216347ac93eb2592543403d9214823706e400b83df181237ca057c013077a1104223826b002e107c3838e3d015e017cba383df229e37cc54b8c0902c6046a03dd59f0aee191c00b8a97019a2c7458a8eab142d004e1de865f0ca6110422390cb0fbe61342eb984b197e080c102807f002614ac206807a8027567c30f910b0b56004c6e8846b0f7e3c7c109835721f911ae7f8833e877b567423590cb03da1f7c265984b0eb64cbcb0e877d155216ac65f8dcd077a080c5608575001e11a4515446b85ae56743be8aa9247a110c23581250b4625ba235d59d0efa2aa422182b688cb176c7c544139b76234a1abc5ef06ae468a146c94f051909fe6048ad084d7188c00b914f082600a40e98c7f013648f4a4b8cbf05f25e5c76a81fd1a9a169443094790b520a847ae827f1e1609ac99244138c4600a40488c7f01361084a4b82f90b5e3b5434881fd011e515443084130b5254c413f40e38d1a038a04ec09b01391186014903082db3c940b64445946e0f545b5443d86864b1a206d053081a0a1221cc12702020014214843916960c2451344398b36488a214ca3f06122fda207c0490803))))) (q (q (q (ReplayFast.packedGroup 6 0x61341608d47011e32c46a48715054611c217cc017012e02740418a8501020a1c34d8d03045a5f5c44792f712ba096404f94a4850f025c04e81b79a0606dc143889711f20be46a2808330c22a1217cc081058208dcc258610850f020c542822d002e4f4a0dbcd03011e0f3c6a44097821e340c04b808106fa0dbc6a38cb1082a2f6437092ed0695025e0db80810cbe60cc4eb809706de32c20dbc1b71a8d060e3748e48812b1334980408183060a1c17c8183182a005c02d809d1b720204b8498331a062a141bc8f6105ae023c1c48cb102ea04c426680951a6a037c4af80ec8103027402d82f9030630541938d0306f2005c6a292b91126209c7b0809d071202046584327830627fc187d2ed05ad0be60c18c1505f2027403b8a85061e27fc681430f982a0be404e8077150a0de40c198331a8a023cb378d4885f3060c143d84d030639346818d451a92020c5428243862a023a0e9c0171081060e6a38c1505ae074c976872b010603bc04e818306fe08e44f441d383a6584494681d3182a175c6a3809d06fe1f4c00b8d03050e224c49a96ab1a82090c3058d3484873c549dc8a8483a70b5c94687b30f621f246a38c15002e0be43f18d03048630bc143805b013a224c49a96ab1a8230544f5860b1a6a3c54542831303a608ecb7a8f9707490be6976872b0106234c04e842308660dfc4a08d4084873524681824301062a149468eb51a6a1ec46a387d7002e08b41f98895123e224c49a889907ae1f9404783cf229e49042bb94bb1a821c4c39e82a31cae1afa151c6ad0ef61522146c09b08c10a1e691808e84d71cc40a6403b8f96087c01d426184521b4445a41eb83d65142121cc1506f6351a0fec71d0dcd073e007801904da37220c7c5f31799062e8a7832b002d05b628297790a0d00a60128028823b070c3b485b8815f1d6c0734099810613145834025823a09ac0c78621004a062c04d8c7f010632fca808099292e113c2958313015e0adc2568ed50aa6213c07285a502da0f1c72e418f8136525c012809b023a54040c582b70c463b5463f80830b4a12b4871875b05463b7c073416d8c4607f4739411d83160e2a012c09b0316113c012816d0136063c5bf89832f2e19cc7a8802503fa35340c5811d031e026c19e8b7f13065e5c3398f510aa63b54348818b23763e6ca4b949f21c64c6496c83830f622bda0c7c6210316026c0c782b325223af20c7c025031e19e431081cf03fa0cc465f86210316026c63f82f9089e37d438086912f2e39cc476867305420c9ca3c8260831f32fc76a83448317062c012812903161d443d5818b0ea2026c63f8385072e063c22082f901325bd43f285531a223ac47e8418f804a062e30d84f32f2e56246a6809b0486525c348866f0ae6154c94896f501a6035465f950101060be40c5833f06720e3c02f97ff115214a4034818e83170be430d86910cde154cbcb8ed51fe24df438587e5055e34440c5844b0a623ac419b81691fa1090e17c828709060be465f861b2b12026c19f8f25089618dc04d949704862a52143ccbf0c36562404d8657292e154c2d485ad1c66504c2ad8403067d07862ce8e0e83af276483941bb86de043a09cd39307fe04e42124145a14e1fb48ee4107a13a452414641058442032c07140e58aee015c1898057020a041c2ce858701ca30fa083c50d16a2167461840e580ae0394082cb59144e1a3426982f92431039602b85d70b3a293c06580570aee49046088a4f044215540a2850d0aee2b6c0dd810503ae070c6008e0d01c9041656d8c11149e039408281ef01cd041606e80e106fa0a1c3898b9f1126225c32d8f03020a041c46f81ab061e550a072c093219603920ebc17707ae0884100856b0af6225c41788df050e0784073814f0e0e07bc29b8bf509b20ffa0ddc22121c6075cae784e31c1a2f8c1868bf501262ada0dbc37d021d022e1be81d4800706ec0db808b00050ef61688c16828b30fc1688c38808b01140a243b9984607ae0f593e4875f2574a5482e6875b1f3c4c094fa83e713546c281fb1bf107be3918707071250fa0d5c8e3102e150c0fd81ef022d044618d8a932f06044402481ab122a36b20a6c95901cb0eac08740af81360adc228844f01060494b7a80af0b460eb402580d301ca05346e487b12772043c0f98ac919b5039603486430ba6039442b843e875b5bd49c792e712210396124809b010603bc13f844f08a201a402583ad24ee4eac05b867d2a12213c2ff86030c4a107407243ad8136113c5e28f50874f1bd4284438f8896017c2274231846208bc53f43618752236a084c00f02110d6e1cb833e83ab13140ea43578fa63f7a0e4ccbf039109fe2f2827e806700cc2054041808212220eec21f03b90a1e114828682631f6c2a5401d80360072052c0a502610d2e00b8f76849b0934519418f801e063a18bc6b308590b864b6835a8597008418b42b184421e2213fc5f10869091665f8e42834f020c0d341f392b20c6c1b041df89b2391a0d7c08316fe0eaa095d50d109e127a073c12b1882175c073416f875a60320adc09b140d04ae0958b57188a05bc5ff8769079a08940ad416f983a077c60e816f17c206bc5ab41df82de077c073805b03e6036495f41f381ce08e41fe87af188a2d5c1128e0511e622ec0b78be10d36170428584cf0d1a506432381f303be) (q (ReplayFast.packedGroup 6 0x1a5c42f40bb93ce09a465f8d76809b0e84023c04d0372011c223875b2b3a2b02026c04d061e111c71e910a81470e8405184472b3e06e2051c75b0a561894b54875b15e606e2006c17102e60032046c385021d013e0e18200806b0a34019803505265ff201acf3b1f1900ce30a90948003026c7cc82f5229e005c02780010066476c04d802501fa112c01a874f029218643fe90f0806b062404d82f5089618dc027800107be453c00b8033006a476c0698347027602ec04685f90dea207c23a92bf086e3a243648100811b0624027809b05ea112c31b800107be453c00b8033006a034c1a3813b029e525cb7a80d5010660cc20d907125b2028c56180eb08ea49fc17b949f011903aec1980830c6e026cb7a841b25b22b0c09d90710cb202ec0a79497086e22a427f81fd12be4d741e2808c81773fc47f140358136525c8a783df01a60354012818b08e603bc95f8cbf04fe06dc09d80bb010605b4299810080670f7c06980d501360094041977902825fec282844b0ba60512000c04f03120f7c8a7801705ea476c01a80d3004a03ac0008007037a15a420c88a7109600cc855874f0c0a0eccaeb400181d6013c0c482f523b6026c01280a3027206f40004139a29e026c041861d0db25d5414c95010466072464840eb809e026c17a8025010603ac05182972eaa0bca000d755000103ae075804f0312453c17a800713320e9a075c04f0312453c00b809b292e5bd417a91db004a03f497392bf0472019407580ef219a540400381bd02721bd440f874f147a105a09cc41b0ced013e123809b0312197432b865f04f6453c00b82f523b600940278139214a105c28292190b5a4c0a027d0a5004a0bd40de809b03120e94b81827b23b60f7c20b804f02821b22000c0fd00021fc44009001215a229c56242478312026c1d2827b05ea476c07e975500021fa442184092149062617a838a80bb026ca4b96f501a603541d2844f0566174c02e86431f8e062412342f5a29e4294012921908220a3c07e86130d6e1fe402a82f5242d0f1e811899a874f14e408043a5800e2dfa1acc09d02ae023a1aac0292e610d46bae8d3286971a3404e43458d1a023a195c39f2b390ca61b78c5080d31a340b7405d80ba01a42274327856e039a187c5310eb50bd622091f882271d1c37f82cd17ce044a14ac351065237ba147d14f051e476c852914f088e0a5490b42e1863606ba167c0a710ba576215ec40f11510ad60148a46855b525c97283b484e3001c228425d898e51ea029c22902ea57f4029424784e209e20a3c225028d02e692380b918a5010602092aa843303dc16e420b81062bba0fad15d2272456424d89cc827732a431d40f58d1a16444fb40d78f823b3c10c40c18d3e49ba003c4010c3a1d440038083073a03dc14682988163139c56e88b4800f18743a880070162198431b830e8163001c058802904f6035a003c0b10052111c060827b22ba41a47b3914f000e082c7e240c18182175c65f87510c3a2fac1d58331074e081415a85d0816303043a8861d1792100410580b10272195c14c40b1979200a416a84010416112c31b80c5197e1d4430e8ec7048e02c4a678b3f24fe180c38080f504060b842d540f5979203043a8861d250a1ecc17a8fb101ea04ea058c75101822f2422582470aee108c2eb836b0dd2191c0c7923f08ae1d0449d883511c620acaa1934504ba02c473c948303ea3fa212ec0c10c3a1d445e4844b0c6e091c2eb8457084648fc374864706d61d0449d88e32a864d14305927f0532097401482030b9a1f1c00b978f0b023bba123c02906b2005a105c0c12b1e0c4c07b413ba99e4a1412386770f6224e42a74139940e4ee4189823b08965bd43d889391f2e2df206bcfb51399030665f802908021abc09c82ad05520304025853101ae0cc422096f5292e5d8cac38d531b4d030609c82a900520b5419880c104f600a41cb862f05f25e3c7778a59057904e602d80290d5e100465f875106d6187437486471d8e198437a89e50c6a18dc0738741127624c447c88e325ee21cc43f8327009654cc09c83311cd504e602d89e50cf600a416a82b906d60eac198813b25ce533c105813882771004ac786af05aa0b3c271813a827313e45258b55186a2fc49918139287a310a193c05b0ea2187414c430f9792112a0dbc355036d0be61ac862e856b14ac38542878d324bac9f342818b2216742224145828a0a0407241b79afe4bf20d2c72325a1066638a83772a95051e0d28d80811b005c80385a7011a0662078ca27149616545274097828e0e047e4408181e2340c0db822d012e0dac0408017073a0e7c1c2809d1a8e32c43eb8cfe836f2a1400b80f11a06025c1b58083013a3a3444889290102026c5bf86e900620b7c0148d49011e332c6a181b710360f7c16a833109c6372a0dbc081073e025a078c081072e025e0408097102a54c41874097812e02740db8081050e03b404b809d01062a1404f8d0304f6005c15a8eb5224234d435380f924de25a421580f0856b005c6818097013a020c542822d010200a4beb8897118a224c43a828701da448c04f8f6104f6191c30382b50026096413191131962270c66780551a8210c4ad684331a690a1e0148017050e448c00b8d03050e025c04e8083150a08b404097d7112a247c44c869b0fb60f5c17c86c525da) (ReplayFast.packedGroup 6 0xafa002c001000900fe65f803e85ef32fc6e842f5997e3732170c00112ad0ab60008876854300043b64297800239e2149c0012b4509fe000845684eb0004bc9426d997e54ca12eccbf1b85095e000923e84ab0004b3c424980020952044ccbf0111060665f8180847f000411f42478002286a120c00114a508ee0008966847300044b04233800228ea111c0011485087e0008a26842f0004520420f800229b2100c001147d07f60008a1283eb32fc30141eb8002297a0f3c001145107260008a50837b000453241b78002295a0d7c00114a906960008a608347000450c418d800229d20b9c001144905c60008aa082b7000453b41438002292a0a0c001141904a60008a5c824b0004507410d8002298a083c001144103f60008a1c81df000450840e38002288a06bc001149d03560008a6681a70004516409b8002282a048c0011429020e0008a7880f7000453e4065800229fa031c00114e501760008a8080af000454740318002287a012ca7b000300c404d802500020e941ef8b7f08a21894298852500b900c6012809b00020e94250400180ae026c27780010136525cb7a8083004a019403d83ab07be00a4003805f0dea0b546e582410dd900060149731004a020c032807b0756018c1368cbf00ae0f7c6d380d50122001c02f80250052020c032807b0136015c06a8f850062000400390eb02c610f406b85ad092246aa031c09b292e5bd4012808300ca01ec1d5805707be00a487a86ed000e017c031843d01aa3bba03dc05707be009404d838900f6001c02f80d3109e279206ac03106460002069c09b089501ee0128057071243d4427814080cb026c11c93f900f6015c069809b25ce08e495f820f1f4201947ae40d387be034c4fd86f524a632fc1ef80310136035495f85bf2631034e04d92e7021a015a03dc0d300f6035e018810681a700c4150407b8aee32fc1ef809b01aa367c95f405780ae01ec04cc0e5183d01ee000803128f203bc012836b01364afc03d84cf002e4d1c601407b8062310c02bc07b0062034c02b809881a7034c03dc0310002026c03d40d380620094014836b0002026c0418ac30132525c267868d181a2d541e78d6122621d847c394f72fdd01ee03d92be813300c4012836b0e4900c62eb80310625024604d8256806302642bb802500520dac04d808301fa60cc018809111ce0f3c09288971efe031441a81a3029e034c3468d9d211a1ba430b87fd175a43ac86d40d3804a026c09280c50052020c04e968f193e001c02f902c8133026c09280d5013200a40698343087a327cac78128813300c400084c50122026c09280c501aa056c04c821f01c63354069c09b024a08ecb7a94971f2e0f8445783c281230244000809b140e2e3c262808e8123020c048809d0106024404d8001098a281c55e409180621f340129833013604942bb836b000208a404784c50d1a050cbeb88911252157406b85a102e2034c5c1860b1afe02445c340d3a7721ec4012809b024a60cc65f815b175e1d9c3c680d501a61ba434e81af071e0c6c9ad8cd082e360cc0ad8bb281af023c346857704525f5c44889290aba224c43a85ab01ae2ecc5c5860b09c60c3418d8b7a81af08a4beb88911252157444987cd01ae1cfc3798b791c1a2e120a1c09b05fe281c9888b6281af1f34beb8d9b2f7a2242018c0310002026c04784c5140e2ed2018c03102e2056c68c40318062020c04d8001013a13145038b2a806360cc012809b00620f2406b85ab0286138c19882e08287000404d817281af026c0928031079200049dc85a10f66035c0a18173868613145038cee82874ee43d987b1004a026c0928223306632fc1b5800102b6050c26280171a46500c06a80d3112e31ec34e8de902ee35420a1c02506d6026c6bd940301aa034c642869d05fe35bc48182610dd2108c1c740d7800206fc0e28d5719f2131441984bd1ae900c6012809b024a0314111857700520dac000977d112e223c41a92f728a65a3c0f381f7037e071401885a12396327c6ab8cf908fe1244003805f10664752018c5ab006233cc17f869b12a60b9a048c42304c101ee0779478804b5404087809b004a2f6403d81730122361c06b8217031a0d4c2588f512592573406a863c81232f640a1808301210636209962711a505ce5ec81430bce000203dcbd90286000404185e700f60246048828480f7361c5ec80d70cb2194c04d821706a64d7403d925d0825035e13a96b1040a2f1a048c0010106133c09e40258286026c06b8173178a0244b81865d024a034c0c68025247a017ca8487010825009604d96f5028605cc32b865d2e0609ec06b80250002020c2678a9f2d62370c739935d0cfe16a417c418d8136050c0b9812501a65bd45e286570cba5c0c048827b01ae009404180171d1e5ac46e18e7326ba104c33f84410b5207d20b9c00101062ef20a1c3df02e6050c124823b01364ee43d8809101a6370c156418986b202020b9c1430476026ca4b8bc71ea201940a04143821e5a24c199875010625649dc87b12dce026c1b18367031a050c24b417180021314686404f87b2013a0b6c3410ac216aa089c16d0c72044a0b6c1a51a59036606c81fb061505261118a3103d60f3c2468e54828b166cb4741418136113a06bc0010106035c54d40af9dbe02ba09dc0cb04b904e63b4855881d7))) (q (ReplayFast.packedGroup 6 0x5d0c47488c32b59021601780a7010a07bc0404085805e029c1ca809d011e07740c8815712563f04669830d2dba3432017c0a7005e182c204402f811e02b405381a11a1a02b465080a71a1600bc68382d101120202017cca10e2a30ec686808518be1a6c056827b07b6029c3b385c90a92496401781c081135ca40af402f80c603841ed89c71396005c0ee81c5012a045c2b185b7005e031c0be8178810b02242048017011e018c04281dd1a02038408b821980521c620d0c65f0ee1022630580a6810b02b405380851a0e02240afd6c90139022604781dd101e4bdc65083db014e018c0ba860b1a0203842b581c305a5021604781dd010a02044088831101e32841ed80630b060714044809d02ea055c2b581e501c20d0ca558d008113021440788e5014e08dc2aa808f1a1a16acba185d509b24a6a042c80f11ca02b405382d11a0e023c0af809d046e3434ba184d926561efc042839d0111057e05382d11a0e07140ee880f19420f6c03181750ad603840e040ad9942029c0318017015a02740af8285044e05d40d0882924b202540e0c60b1a0102b665080a7015a613468540ad980602b4053808f03ba018c30589bf1a0102b6053801700da579c1b583a10c16342c68084092472193c39740a79a12102c16b400d8d36037c1ee822f2cba08646fb89cf047223c447e806f00e64bdc991895d0cce029c00680ad0382200a006c5b70ad637ac00688528383037c0e0403782ae065401b856a8383070c0e083ae82f305e43f542d399a61ddc167c1d100c6573c1e2944518bd0af6282881c8557201cb2e87a70d1d094607082508507165498d88f3125220c4478887f11fa13543e783d912c648a40e181370ed2221c06387910d9a1fcc21b856b01ba0b3a119c2330049029626880a482c70d8c0b141498b0e052209dc221027504e61e6813884c30df4130411f87261fd2088c3850221015e08f80568213006408441cd80420bfa04bc193012d029611081cc806f00dc0524135899e04d202bc33b00ad09b618384fc82bf057c0314251898a230201ec021007908e626a85df1c3908ce26d8082843313545529860839f4a1c0fb85c2838f1abc15e41478e4209b2074ca03293e07d2023c04705f603a4170802107fe24b41c185d70682011c1fe83f508360c0401d821e822745a496840f180520862074c0470602011c010811301ce08e417085d707f254d406b83fd01e21ec43d7821f07ea03a420d972f028e0b4a0cbc7690aa1044e17d804680c30a4c16e4047808e0b842eb8061060e0692030c047060e011c1ac81e700c2049411580210682011c1bf864f0faa0b846b4859511ea23c41418d8d10fe1e8438981c902520e0c02c92ad04820c340e183cd076d018649682e0808f011c5ef82330042039c17084d5125a0fd4b0b88f110fe3d4c5e8838300b20fe41fb83ff05a61ec45a282050ed2070c1e694b9076d011e2eb82e0804300844fd82e08043018408989fb004200a4b9884b70712011c39882d51efe065c16380070646421c31491c8832f0cf4a4e813dab160e9a089c0292e6227ec1f14061808e0084014840f085a1e6a02fc4c50319011e0238021000e00a402f82dc808f00841d089fb008e0014398805b00525934b0680170d1a47ec0e39230808f1104014961e8043008439182ef0dfe1c142ed81cf086a0bf447d89fb008e0afc02d944b07c63b5a010c2fd05de1bfc38285db0e0e27ec08980210dd2213c03090f51b460c743e487df05720942010c2ab008e016c089844d08220082030d61d0eba018416382f4804300a4089961d05fa00843ef89d70f861062010c04713f62b0c17787070202044c00282bf2c3a016c374810f0f9a0bc40cb96d10bba103c010813c85570bbc08983a305560c8a17ec113265d09461f18005085209444668438809b013422640478226011c00a804d08a1011e089804708910bbe089875a804318f4010926485b70ce415e833e8227044c122c40f02d300a421684008227044c177833e8227044c19f861d0e9a1bfc2ed8da305aa05a416d416390ce050a089c33713f6103c19c861d0dfe044c2ed82451b46320c17e8a710572016c0a7801b02c60fbc212443f860e0c140414439843e0c245a5443787ba037c2b1404380860282015c459005510d62078db500421402175c2eb1b6110c6bfe84172271000600089468433000410c442d80025eba05cc001017107e600081f88503000414040978002025a078c00101e108c600082308857000459640c38002030a001ccbf000500e665f803880d732fc0354111997e0442066ccbf019910a60008428884b000421c402b997e00aa1f2ccbf07c903de00080f6884300042f1441f8002145a093c001024d107665f8726807b000401e441b80024aca0c7c001031d106665f89d08507000414142d380020b4a209c00112410cd60008334881b000427c440b800211f2204c0011615101e000873688070004b5043f580020fd21ffc00115310ff600085e0823f000408f43ed997e3c221f1c0011a750e06000838087c300048c943df80022dca1d9c001230d0e960008fce871f000480d438b80021f121b3c001152d0d8e00090be86b300049574347800225ba1a0c00116010c8e65f8e34862732fc718430f8002502a185c00118410bfe0008b3685f3000440642bf8002) (q (ReplayFast.packedGroup 6 0xaa04dc2f9071d02460f08923129a4f42018c9af1245008e0b9809d03ba041c267809b005200c4011868d03ae16a41448f2303fa51cc0f780908063008c018809b0b1205ca048c02300621d9c3ec809b07f602ac47884d90a4602444fd80e281231c5438980ef253203f2011c0910bae008c0e98106812305cc04d80f904fe0244a2888911252223c97b8897106a224c43a83cf024e1f34092869b01f607f472d8e0d09c60ae4077830d05ce07dc0fd809d0d1a16743ca81e50f261ba40a787a1067e0dac1a640fb82e6026c07c827f012251444488929079e0c7c04e402382e603e4092809b0046041c0a08091079e03ea0a0d7092c7a038c59d814106ae222407740fb86965012011c0f902e6064404d8381194e07f43bb81d1078a0ae41e1944d11e24bdc47c85950f9a049434d8e0d01de065c502839701c61c5401181a30f02506432380fa834703e40b981910136513447892f70702329c0fe877703a20f1415c8e0d01de065c20080c5072e068c19f814f2c65068e04d86e91ae602720cbc1250d360504023825b05c9064604d809104fe0ba207cc173013a1a3407c8227020e1f3404d8029032e0b44305824703461a64ae781fd079a2ddc12789431296038c43f85b1123e1c5433192290e1a03bc327830d03220da41318140832f02741138107032e168412c95cf03f9096612380fd0052026c34687cd079a2ddc4a48943126a093c07187130de616c439d86b122b9093e04d83cd048e2ddc4a688350f9a1a342ce87b505725c24048934d28a5065e04e868d013616740cb80f98136027420f868d0b3a1a9c07c87cd01364eaca0082b90f6a07f2113c1d30702026cae78ca703f907be34d812483bb05cc2eb81d7813a1a340eb80292395075e0148091079607f404e89c506aa09fa0e9c4cf013907065e994ff17f10666a3989c517f104ee09d881924710576399852282a7398c04e4151845a0fcc449893511be209c0bb93e92d56240c13083bb178601540398649085e093c94e413782a605446c440eb8ed203ac09b8963110e4b04388870f10bd05561a2915c826704ccb314153a63623cc418822f050605544d140eb90fe1f6409b87692452258c2d883cd110e1bc499686cd01d504ce38a83db263623cc49488f5126a21d441388f10fb20ddc9e3829f2d3a0664b2886cd026601cc325825f10a62144410891710da057437c8319062e258a038c1530fdd018e038806283671c541ba864f1ed506c621989a4834f281401041a1862215120cfcd0f099a056a0c0c18119ba01946858b99020a34ca0cbc029243906060e88777030253dc12b41819a66342c0e8877700ca573c635869b01be0f5448c92f705ce0ae41e2415f8d5e057cb5a417f9c2206c20bed22913460c34bca417182e2348475a8d6682f30df40bb890307763aec5e14165818e3a1a0afc7b104b904e65aa84d5043d047601081038052271207bc3d70f9a00849908223011e615491783b11d4a040c44740c7818e03ce014915c818f03dc7e28499229d02b68ae915f0f0e44aa053d7cd0b460c9a04fc68d1625022604e868d16810216183830501a501e6014804880eb164c0eb406381ba0462024c049085900be0d380290ebd00ae0538079013a0214685802f1a0a00ac04080131806193c15e8d0d011e1c4c86e8c3b0e7624cc494813919a61ddc49892f7059d00ae0538079013a00ac022c5a1248100ae0178d05010a342c389801300c6005c03a802b19426054095817f18be117c34d83728057029c03c809d00ea58443d98013046e061400e80451bfd0076b0887b3003a08dc1f681b5002203cc01540759a1a341c3b3814b0026300c0428d0b0c9e30ec04781dd005e34144e38063002e340420480e1137e1a64143860100ea116c22e89231236223446289292e8612bc37881b2810b01e404e984d014d01e60318013180601dc0c981d2809f07bc0954013811e34340098d0b005e3414053804f010243742cd8079058202740ab88dd09b6341c7068cd3015a4fec09c4079809e004c04090dd014e34340098d0b19425ca404e809f073a4de425a81650302053c03c83432076584203cc0131a1600bc682859b04f626148438d0700f2147446c8837015a0b2472d404f805234340098d0b002e5c1c04e838d009e317cb9883432255013e0178d0502ee07743e5871300c60f7406f869b023a334c02785b90b16071439f8d071c1a3282027c0a70ece1e043bf8d070b42471a009c0a70fbe004c1cf80848027029c0098c5f0d3600bc682811f19421c6c32f8d0d18763924053984b0406023c3ef85cf0aee1ba42da8cd3293e0c8a009c0a7005e341408f8ca10e3605fc1ed80630026108c6a79307058a0b1c1618cd3009e21e40448d010d3256b44618d0d1876065a044c0a7023e328432f87df005e34142e786a7299e076c12c8f6d199e0bd41b5877c809f334c05387df00c6005c41a85cf2c2215dc8a7808f024e0d0c158804e8027197c044839f0025022632f8448810b1954660402f805e029c03180170c16535c6808423010a342c044809d058210246018b432b5902b604781dd19a60d0c9b74089810a342c0448081011e055c017929909b207740318d0d21ba166c28d88d9106e20b44d1819f19a65a346014089805e029c94c84d929ae108c3058d01011e018c1688d071a1a) (ReplayFast.packedGroup 6 0x28c2284027807a03ec015802700ee19a201ec0050042007401884d530c223dc92c8219022900c6015802780ba047400240258f9a134c346859d01210076001801c8033134c00c4011938a00aa002c003002201ec0028221172d00160018011172e004400180fb1a5e001468e89dd00f60d8c01380251a4a1c4c01884a7007e180485786950d2e00f449d88e3102e018c015868b019606ac08b84dd03f6068201ec003002203ec69780051a3a009469287130fa6193c01e403f8e261f4c327891d126a00f639d86f31a6100c603d83631a2a04ec01540258022000c697807b01f6009448e8923126a23140d98cab2ea2535c8458d14804b00440018d2f01f60d8c01390af00561a346984011800a009c07d803f00220dfc2f4815b01a6086414d4011804e00fc11580050006597447b925911ea209c07d81cd030227844f180651a3e018c6958077148a15e4018811503f6036c0f9801103350056379868d06ba35c2002c00301f6001401e864f008a017c00a8023057e2c1c75580430055005607d8003000a00f4022805f0c9e2b0c013837f0bd2585c4fc970b031a23c406a80830d32189c45f94d7295a00542118025095613bc22a84412545017e03d8b0f1e2a3452022c03d000a000c07d804500f62ec4587893f021e3494ba883aa808b00f400180051586009c07d803f0c9e0dfc2f489f92e160354ba88082807f00ac01e80fb0c9e00140118043007e4242021c0050b262ae201fc005013e00aa01ec003000a03ec0e68065162201dc01580319a5e01941818b98800b009c00180fb03260014697818100ca08c46958d330afa41144798831117600ac1a890910c9a2e642be8767038a02ac065813f10b21292002c28d0006001400ecd3101c6000c07d836301e5001607d864f000a00ac0698b9b1f2a1a34848400580061f4c07d802706160074002802b00ba193c2c980cb039e053c0dc836b05550076001830b01f6009c014944d11e223cc47b88311252247c1ab802b0d1a09b48578421003900be1178074804f102c013402da49a2baa013c00300f6134c015401d841e034c3ec823b00ba0f841c580ea80331a340ff401182b201c2001c02b0022006407d814b0006007401780271a6634ac03280f91a2d009e02f864f024a1a348578923123620d440b888d117a24a401380cb027608840ff8117094a344c03b81f70ece5d0c09f86f110b1009e0c6849d0049007607d81cd000a0c1c327818d07d20092001c011003200a43058027005a00c400180471781000e11b812b24ee061400e88b1000500c60a580fb024e00c41d280d300ca017404187d3004a008c327868d2e361d9cb558ff503b2597c3c9403189a63fac0658b93173224fc55c402d804e182c00c814b005203ec2d588650822078c14784d3005a056a013c0190296004401480fb006207e420180270b5600f496786f51f4100f61a9866b186500c6c4c80b70d4e011c0b240278492182c18781f90806114414c8beb0c3a49d2008c019005203ec3ef802700620924149803d2c22173cc2580430b56081c01f8011061e07e4228844b161a3bf404240118022626405b83e506da0d4c042403fa83a033401f846d03b500f601080c7051a009c01882930ced00c60108029178100be0698b9b171e00c45ca402d80ba08cc3469226804f1c8400c87df0c160d3c014802102c90066022860b05a200bc01e802711421c14022860b05a200bc01e802711421c840f687df003201fc32084f508ca0d240b683890ee66174102802c80ff009c87a80fa804f011430582d1005e00f439087df004e004400c802901f6196432982f706ca3db403f85bb010b0a342208fc280ff194c32c8e71072213d4232403d824e03ec0c0826b29ae4a6426c803d010a0dfc03f408581fa008a03fc0850142041c0ab807e8143017478a8d18810b034c8178b8e80ff165c379864f11ad00f607d8085000a00f415f8101002a166c1bf8157201a235a013c019005e011416880fb014204bc0c0826b0e5a4a6401384f509ee01fc0238085007a0afc080926502ae176c13b861d208101fe00c80450c160b44017812f030209ac94c84f50e5a009c03f80a1024e00a407d84ef084603ec3678441006a1e140cf80c5028104be02282d1025e008409b414182b639f468741378052432c65e855f1d0d04be8858ac1114101fe017804529ae09ac0c087df2c6e01fa00cc02f008a003c00c843b028e535c0a640fd9572107c09d8b06805f011401780fd0abe490207ed32b0f625842017c045030e0a34017404581fa0114c268180805f06d40179378808b011401480fb025e134c183914e825f03ec327873100ba056c34686f3246209bc91a405f89a6017a022c04501f9049602e813b1a3103f607e8021024e03ec092812f00ba2e6c694807709a641cc4098827026e05041098d62828305dc1f54137804203ca097c11d01f904960108029013e457207ec029024a16840c0802901f603f44e2843f057e1a3449f80d30b3a48b2092c18101f603f4346915d007a04043e98127060e021421f82bf074a3a5a083c15b1e2a343a07ecb1300ba24fc69440fb9822085c5a58c03020a072c5fb82c32b9e302c3b38251180a49dc095831b08ed03e63b3825080a303fc2b58195025e0142077c1c30f9a13542ca8136806300c43dc40e38d1a)))) (q (q (ReplayFast.packedGroup 6 0x641b789b11366019434680f51f7a0f1c30486950d2e019a032c5990245018e03281bd00c606940f383cf1ae606da032c0190056197c0c14063803200ac08f87df0cbe0e7c997808680bb00f4016805d080e31b45b781bd09aa0f246638c7a80bb012c01e8427005a1da400c802b00ba135403189b5136e2d7c1e680ef0b2a513456f88f111e60ea443f8831125205f4374932c80c71da41e5831500d5017601e8427005a1da41508135036d00f6016805d007a3934031804b805e012a031c019005600b402e803d286632540d2806516d500f6574803d00e2018c572403d803200ac0119709193a2b9410e803d1565017602e807500c6325203ac0710032281401540718062012a02ec063003200ac04b805d16d6281400a406b826a023a02ec02d00c601740d28065820a31da02ec3cd0ed204d465384d5036d00b65ae824118ba00b402e8c52805b00b462d802f18b2018e00c963d005500b662e8c5500c63164120801900ca00b45ae40678dde3bca032c1a70171018eb848c5d16ba314c120805d9cc63152025c015192d00ee1b8810e80730cfc1878400805f00c4017801518da101c26a8e8515d2048c10d836b06e231445b7801900560f2405d8c5c806300540188ae9003208440154031803200ac1cb8019005600bc00a84d50052529c62880190056100402c82d502be5174025978f18f500be0de8015802a00c401781b6806308940f3402f802a133c346810d1c0a23d447e889903ce0a24120802f125a0164011803b039100be00a87cf035e00bc01c9450805f043400c802b073a0e14011873f039100560178b6d009a00c426a822f003200acc3088f1002a1adc358805d00c62d741088ab3008a01645ad40638f9e1da40f885b080bb618447b891f0b82019200ac22f09aa00c40269861002a03b447b891f11ea24d42e0806300ba0196140808e80c71f3c014801900561ba4496835b156605acb28815f16b5017600c802b00ba0844559405d91e624a447a89350f9e54bc39d8b5b0f4201643c8899b0d1a47da00ac8f7123e23d449a805d002a023a02ec58d0de623cc49483e71316263432586490d6e183411e87650ec61da41e8883e809b00a40aa403196be06a401880ed09aa3a1455980192e0e00aa018c3d709aa08bc3e786f32ce61634591821b078e618c47887350f021aac291402f806200bc00c802b062a004a018c02f045e00c426a8ca718a9011626a8b27026500c600c802b072e00a4b5a82bb0f5e54b41018a0307860c840184039803200ac12b85950052171416c88f5017224d416e8111055a3d4c13f80390e2a00640158d710c8e5ee201cc6e92c02030a018c2b5083a0ada017c595045e00a426880cb023623cc45d868d094a1a1c251402d89a21f3c01794fb24f2037406d80cb29fa16540e7822f023623cc45d88f511be1a3407a85eb078e129425187a30d2a2b1428c889d114e11bc934926b119e2004375892f08ce01f4aa18e2f0155006601c827b0062011c02280192e1201740268c95005a0c0c5b7405d84f600b413d80470205006600c827b006201742eb8c9280bb09ec016827b003201145738077008e0c0c5b640458032043413d8044803309ec0168019007209ec023802922ba1a34026403984f624b4018401984f60174327802d008e00e40d28b6b0032325201cc02d008e133c03181e7044a164c12988f7123e00e43604063805a011c18180f516dd017e5b3860b16c5017613d85d7006101360de807715d100f626a8ca6805b00f463b81b7005600b404e85e918f201164fd8030805b00c47268047005600c40db808f044200f463b8c79009a03b432784d500ba5c2c6398187008a31bcba8828d005901761ba80d11891013632781b730c61bcc63d402d805631e43278031046a00f463b87d9036e13540478221008e31241ba87152e1600b463980ed26e6061caa6827302c2059c0228c6f086652ec0d8831300d60a9405f824a808b06dc0708eab195a15fc211806718e900f6018802b2e1231e401e803fae0a027201ec64f18f61f340db91651e2a31cc3058c6e80630a340238003007e017463d808f28a2225448f8897118a2264014915d0fb600f411683d70056011402b804d18de182c000984d18e61ad463c837b0e2600c2026c4cd247256b40138c790846191c026405d807a134c000405795d2054c5594045808e00a48ae8003007a00ac0988077112e205c02284d30d1a41cc5b74045805600f403b800318f6023c1e78f7e80870254637860b27d231ca01fc04700524574001803d007e1a341218c76807f000c3ed8047007a00ac02b8c9518f62dbc0658fdb005e164c0e7836b06f201b40a781b915d100f602381b70052457401cc68d037900c615180b0805700a4023915d17c61a345eb40278d32498a00ec02908560cfc01c802905aa00462c2833e800b0cd48ae4003800a008400e800300220a442d4915880230014010802900222e6c013803d00da00743ec8005004203ec018805d09aa08e403b81f7162600acb86814f1d1500c600e8595006200fc002802100524574013801d081600743ec80050042170c06f9766807f0014010801d004e00c42ca803d00da1f6407d802b08160eb40e7814f2b9e3a2c2094027807a01b400e8005004200a40138031021600ac83e80cb17361a34be7922d0c8e) (q (ReplayFast.packedGroup 6 0x804a39800b008e388a002c5d70003001400080210032000c114802d27a6225c0128b59004e307a012c003003208a40008021005a4f4c4498827004a001401587df005e023c018809b24ee543435384530866432c1dc8c17183216842b2818911f60a149c8403180060064114800100420014016802f011e26844cf93d3112e20d4447802507ae00c496d803b00de03fc01b848b13463064ae78bf88077000c00c822900020084002802f27a6225c40b802b023202540fb8c130166432c04085a1009d00c6000851f005500be07284d300d100b601280050002008400c80030452438c161802d005e0f3c0478b4709a61a341b78175277a5f5c37287a711262d3c43a8774805f00048718025058600b4ae780050006307c04981d5025630a2012c0050002008400187db0016037c01290e3005e2d6460f80cb09a60484a278093101e4bdc018402f8042000c1e7804c804b0014005800100420064001822927a6225c44a891f004a0f540138b58804b307c012808e804f03942698e0e804b0004015802900160014001802100b61a6c3ef8025004e173c2bb85a1183228c407b80c51e61009e0008021000a00940058003003208a49e9888f25ee4c8c15c8897106a02049a68144800b000401480210009000601780010052009c06b80190006039c1be82292e62088c19a83b308520394864402f804e000406b80190006039c1be82292fae22444948223066a03942ae83550401009e0008047005d000600c80030056039c01e8b25112e205c44988df06120df43ed8001183e0394269808b0196383c614944f0242182c0058b530d4e1c4c06c40018032000c01580e7007a2c9444a891f112e231440b889311be0c2411487db1cc60f3cb9289a1133e0204000809b18261a6492195ad012a009c3618a09007602a4332862d00aa01cc3258c1902f20ef2000c0030612039c01580190c16305c000987b04c100f6184837d04521f6c0478b5901ca134c045868d169e05bc305815116a500ee4488929111e0f5c3b3815d199500c6018802d8636265c10683be8057000c015802d0446090c60f402d80560d1c0148019000608a4072825311e24bdc016837d039a4f2487183df05aa00c615c82c32646002a017c029000900b6072825311fa22641a3802900063664beb889b008e5cc41d9402b80520d7c0b1915c80472d5409c8f53168d003610f8989130e04e40064019804600ac56b838109aa00640098ab128e62b346538ada803f007c005402b8bae006601482bf05e64572000c0470002134c07889cc802724b400940158986307a009c09d0016004c011802906024574044868d09862b1a009c7e32d6a00fcb82802300162b6ca7f8ab08017006401580152c7a002c0d780190056004c26997670052486200ac02d003200ac0178015140a002c016802f00ba005400c802b08021054623839f035e13540628b5f0b2a5134479883100622b7c11f8175007603b438388da8077520c6c281bf00c500c6017802d001606bc26a8b5f289a23d446f801900560054200839f00ba082400c802b001600c40768415188e396c1e08c67311e27b4632403187521c1cb00402f801631b400c802b140a00b40188070805b0064015800b18d200f4502807104222b941cb8059189a0ddc087400b805a002c033800b005a01c4017806b0349002e0058043007601d2021c057004500ee01d801900560e74160810f06e207245ad8e63189100ee0058ae9003200ac1ce82c100763142005c00b037a00b464b8b25112624d443a882706fa00640158053011a3142005c02d0096002c63b802d0096002c0d28071164a224c1f3837d04ea08a43ed8e63011632040a88c8f2ea21cfc626400b84521f6c1eb801900160c24032805f1846398c1e78589038a0ee45188893112e223c2b3840501520324413881700ee0df44dd80510085017e0168b6d00160df418487db011e022c0a8805e80cb01b4005807b00ca2da4168837d06121f6c5b3808f0116054203dc00b1cc631d403682d10b42002c611889311be209c7318309045201dc1be8c73120605dc1dd819d0dd2077a03bc02d18f101b6005802d01da01b4731972518f101b6076800b061208a400c802b00ca0df43798d9b0e2a02345ad4065805a2db2005c02d021a002c076972503cd002e016810d06fa1f6c1eb807b1d1a224c44788df126a079c1e7807700fa01943898b9f2a865aac03684230c8e0c5c014800a80fb079c0a481b680f70f9c0c783cf005a04341be8019005637840878385039101de016810d06fa239c4488929112624d43ed8ccb2a46019203ac02d021a2db464b8e6318f101c60258c9280cf012c64a406582520b440f5406380da0ed2016c0190056197c1958063061208b400c802b0cbe1cc4076802d00ba135403880670b1a060c90f83c706d61a349978f4300ca0272033c071005a0174031801900562ba4033812280e300b402e80190056197c1d4836110d60c949978333078500b6031802d309a3254035cb6b1cc631da016c06300ae0064015839f005a06ec00c802b023e00a4628806b23961a34624406b879e2d6a016c0190056325432f8e490dd20e7c0318309045a1cc43ed83d7021e0dbc6268415005a1da41e58ccd07e24724843888f0d561944315852280cf105419440658246163426a8309045a) (ReplayFast.packedGroup 5 0x41ba006c00320c900261cb8399000100168438003805210ac0028003066d001600480790009002614680f104e2000c19e400581e21e6a001c0f1001a0014001800906620cbc01a828d005217f40208849114a09ec16a973124a209f431c95ef05da0a549b387af20e100360028003001209ec14690f5260a1132004c27b051a168c145863900521abc16e82d500120b347f14009861e0cfa001c009001a00040078029065e0cc41d08387073217f45f5800300221084805400f801a00040048005051a06e41998029003a071cb988beb02120a72006c00d066200a400280090552533c1cb8385065e0dac32397312b1614e44cc800f082e33f40b8400d8012001414682af04ce003436d861d00522cfc0fa400d867e001414682af04ca0052004c01900020034014832f070e0e64198800908421b7409e400d8032000414681b92a6a0ccc001875b015e003418483de80330a3415982a7056d004600081932b160cb429c8999025a2fec5a8929307924092002c005051a0cc41978011008e5ff400481130fda09f42184009affa0a343f68e7702fe085480a913d0012064c0004011800a00a4198832f04f60e141cb801108621abc16a86570cba007c8318e2b13320a5a008c28d1da1003ea4e922a801b0a3405340058052001403081c6800b0014146833f03720032002c28d04f60adc00c83330db6003c52486cf0026141420b8004801f0a3400c82b7055e18e436d861d03ea00a400882790596003c00d82bb04990046146831b00320ccc15b81b9055e18e436d861d03ea00a413d82d50022517421e86cf0a0a105c002827f05c60f4a00cc28d056e0abc31c801904f2003c0b4401f817a03a441e4019867e0a341578269002b00a40e3400d851a000414585a30c3a00749b34005a0563e32000c025003200040028015003e008c3e680290272103447988f71252247c006947316921da404787cd01ca1a343c686e905aa0e0c162810905b5003610f800b008e0f5400640238046008400f80150099008e00c80e7002a00140114025802a00145aa401f802a2d6200bd4730015005600b8099002e005460081c3000a035c62184d50052000400c931b11e620c460f80cb098604fca41800b029e30c44fd82d501ce3d4c5fa83831dc60cfc3c187091985005600b800501ae310c0009473002a002a00bc019000a09540148001068e009400b8c1b0446267c4d0944d194e066400f81c0804b1f343468001000a006412a8347004a07a4005810501960394014819928e6008402d8bfd01ce513402288f3014a2f9445d84110706128c16a8453058a277c7ee830f1db1009634681430512))) (q (ReplayFast.packedGroup 3 0xa34001839b048a000c004802d13ca001c19e839700563b1c00b95ee80070a34014842b005a001c078800d000600a416a865d0cae09ec1c2833d20c614e40d68023004a2edc002400d805a001c0788029001a1cc401080110032003c05686fa801b00b4003800d000243ac4f2400d805a001c07880030dea00a41c38401001a040400a400d8a7a14e472c959b08420034008915d0032003c05684850a69002e00f800a805b00a428a401385be004a005c2eb001500ae16f81128007000c01940278006033a012d7310015008e16f8296803f0b7c13f401b9b62002a00cc00320c1005600190688023000c7fe400f8006) (q (ReplayFast.packedGroup 2 0x1432b827b0002000c00488150c3a03c4014840107ee0b5405a82070e02006c20e935d0026030401383670a5e062a002c003005a002430e801d01e20a62000c28d005210040248003000a00b400e80090c3a05ec00082af00520b5400380148013000c01486af0071001e19b80270db6002a002c20b0007) (ReplayFast.packedGroup 0 0x28d005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39274 : (runProg 6 (evenMask 217) (s39274,get4 s39274 0) p39274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h44 h56 h78 h82 h86 h88 h90 h94 h100 h102 h104 h108 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39274 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R (R Z7046 u82 82) u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z741 15),Z4658,(R Z7801 u104 104),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5257 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2539 113),Z6090,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3591,(R (R Z7238 u82 82) u94 94),(R Z167 u36 36)⟩,⟨Z973,(R Z4858 u126 126),Z973,Z973⟩,⟨Z1928,Z5484,Z1928,Z1928⟩,⟨Z2753,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z356,Z3767,(R (R Z7448 u44 44) u108 108),Z356⟩,⟨(R u56 Z1192 56),Z5000,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2134,(R Z5717 u102 102),Z2134,Z2134⟩,⟨(R u90 Z3001 90),Z6663,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z539 79),Z4095,Z7644,(R u79 Z539 79)⟩,⟨(R Z1416 u26 26),(R (R Z5129 u78 78) u102 102),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2353,Z5843,Z2353,Z2353⟩,⟨Z3186,(R Z6835 u94 94),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3418,(R (R Z7113 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),Z4747,(R (R Z7833 u44 44) u108 108),(R u15 Z760 15)⟩,⟨(R Z1763 u102 102),Z5285,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2572 113),(R (R Z6152 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z188,Z3635,(R (R (R Z7267 u44 44) u82 82) u108 108),Z188⟩,⟨Z989,(R Z4888 u126 126),Z989,Z989⟩,⟨Z1944,(R Z5599 u102 102),Z1944,Z1944⟩,⟨(R u127 Z2847 127),(R (R Z6475 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3830,(R Z7509 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1267 90),(R (R Z5028 u102 102) u126 126),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2168,(R Z5737 u126 126),Z2168,Z2168⟩,⟨(R u127 Z3050 127),Z6691,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4219 u102 102),(R (R Z7680 u44 44) u108 108),(R Z590 u44 44)⟩,⟨(R u90 Z1436 90),(R (R Z5159 u78 78) u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2375,(R Z5911 u94 94),Z2375,Z2375⟩,⟨(R u63 Z3237 63),(R (R Z6874 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R (R Z7166 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4773,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1847 100),Z5308,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2635 113),(R Z6210 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3682,(R Z7308 u88 88),(R u65 Z239 65)⟩,⟨(R Z1048 u22 22),(R Z4915 u78 78),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2029,Z5630,Z2029,Z2029⟩,⟨(R u56 Z2882 56),(R (R Z6551 u44 44) u108 108),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R Z7530 u88 88),(R u65 Z441 65)⟩,⟨Z1341,(R Z5053 u126 126),Z1341,Z1341⟩,⟨(R Z2210 u44 44),(R Z5796 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3095 u44 44),(R Z6748 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z619 15),Z4454,(R (R Z7717 u94 94) u104 104),(R u15 Z619 15)⟩,⟨(R Z1495 u94 94),(R Z5179 u78 78),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2454,Z5983,Z2454,Z2454⟩,⟨(R u127 Z3259 127),(R Z6949 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,(R (R Z7205 u82 82) u88 88),(R u65 Z126 65)⟩,⟨Z941,Z4809,Z941,Z941⟩,⟨Z1893,Z5456,Z1893,Z1893⟩,⟨(R Z2695 u120 120),(R Z6294 u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u15 Z309 15),Z3721,Z7356,(R u15 Z309 15)⟩,⟨Z1130,(R Z4957 u102 102),Z1130,Z1130⟩,⟨Z2096,(R Z5673 u102 102),Z2096,Z2096⟩,⟨(R u113 Z2955 113),Z6598,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z489,Z3983,(R Z7561 u88 88),Z489⟩,⟨Z1388,(R (R Z5093 u78 78) u102 102),Z1388,Z1388⟩,⟨Z2327,Z5818,Z2327,Z2327⟩,⟨Z3124,(R Z6794 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z692,Z4545,(R Z7752 u104 104),Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5220,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),Z6030,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3297 127),Z6997,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3376,Z7058,(R u1 Z9 1)⟩,⟨(R u79 Z745 79),Z4696,(R (R Z7810 u44 44) u108 108),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5262,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),Z6110,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z175,Z3602,(R (R Z7244 u82 82) u94 94),Z175⟩,⟨Z977,(R Z4871 u102 102),Z977,Z977⟩,⟨Z1932,Z5490,Z1932,Z1932⟩,⟨(R u56 Z2764 56),(R Z6390 u88 88),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z365,Z3774,Z7483,Z365⟩,⟨(R u56 Z1202 56),Z5005,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2142,(R Z5721 u102 102),Z2142,Z2142⟩,⟨(R u90 Z3011 90),(R (R Z6674 u44 44) u108 108),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4123 u78 78),(R Z7653 u104 104),(R u79 Z550 79)⟩,⟨(R u90 Z1424 90),(R Z5134 u78 78),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2358,(R Z5856 u126 126),Z2358,Z2358⟩,⟨Z3196,(R Z6841 u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3436,(R Z7130 u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z764 15),(R Z4753 u78 78),Z7840,(R u15 Z764 15)⟩,⟨Z1785,(R Z5291 u126 126),Z1785,Z1785⟩,⟨Z2594,Z6163,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z201 1),Z3642,(R (R Z7275 u82 82) u104 104),(R u1 Z201 1)⟩,⟨Z1005,(R Z4893 u126 126),Z1005,Z1005⟩,⟨Z1978,Z5603,Z1978,Z1978⟩,⟨(R Z2855 u120 120),Z6490,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3847,(R (R (R Z7515 u88 88) u94 94) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1277,Z5034,Z1277,Z1277⟩,⟨Z2172,(R Z5742 u126 126),Z2172,Z2172⟩,⟨(R u127 Z3061 127),Z6703,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z599,Z4245,(R (R (R Z7692 u44 44) u94 94) u108 108),Z599⟩,⟨Z1440,(R (R (R Z5164 u78 78) u102 102) u126 126),Z1440,Z1440⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R Z5935 u44 44) u108 108),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3242 63),Z6878,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R (R Z7177 u82 82) u94 94),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4778,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z5434 u102 102),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u56 Z2652 56),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z258,Z3689,(R Z7316 u88 88),Z258⟩,⟨(R u86 Z1057 86),Z4922,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u56 Z2038 56),Z5639,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2912,Z6559,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),Z3876,(R Z7542 u88 88),(R u65 Z450 65)⟩,⟨Z1362,(R Z5061 u78 78),Z1362,Z1362⟩,⟨Z2230,(R (R Z5801 u102 102) u126 126),Z2230,Z2230⟩,⟨Z3101,(R Z6754 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z656 79),(R Z4518 u102 102),(R (R (R Z7724 u44 44) u94 94) u108 108),(R u79 Z656 79)⟩,⟨Z1503,(R (R Z5186 u78 78) u126 126),Z1503,Z1503⟩,⟨Z2478,Z5999,Z2478,Z2478⟩,⟨Z3264,(R Z6958 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3553,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u65 Z130 65)⟩,⟨Z951,(R Z4829 u102 102),Z951,Z951⟩,⟨Z1911,Z5460,Z1911,Z1911⟩,⟨(R u49 Z2718 49),(R (R Z6330 u44 44) u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3738,(R Z7370 u104 104),(R u79 Z328 79)⟩,⟨Z1154,(R Z4965 u126 126),Z1154,Z1154⟩,⟨Z2109,(R (R Z5679 u102 102) u126 126),Z2109,Z2109⟩,⟨Z2965,(R (R Z6612 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u90 Z501 90),Z4008,(R Z7566 u88 88),(R u90 Z501 90)⟩,⟨Z1393,(R Z5097 u78 78),Z1393,Z1393⟩,⟨Z2338,Z5823,Z2338,Z2338⟩,⟨(R u63 Z3128 63),(R Z6802 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z696,(R Z4592 u102 102),(R (R Z7760 u44 44) u108 108),Z696⟩,⟨Z1617,(R Z5238 u102 102),Z1617,Z1617⟩,⟨(R u113 Z2527 113),Z6042,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,Z7014,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3393,Z7079,(R u65 Z20 65)⟩,⟨(R u79 Z749 79),Z4738,(R Z7819 u104 104),(R u79 Z749 79)⟩,⟨Z1712,(R Z5267 u126 126),Z1712,Z1712⟩,⟨(R u49 Z2547 49),Z6130,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z179,Z3615,(R Z7249 u82 82),Z179⟩,⟨Z981,Z4876,Z981,Z981⟩,⟨Z1936,Z5499,Z1936,Z1936⟩,⟨(R (R (R Z2800 u102 102) u120 120) u126 126),Z6414,(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R (R Z2800 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z374,Z3800,(R (R Z7501 u88 88) u94 94),Z374⟩,⟨Z1254,Z5010,Z1254,Z1254⟩,⟨Z2146,Z5726,Z2146,Z2146⟩,⟨(R u63 Z3023 63),(R (R Z6679 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4153 u78 78) u102 102),(R (R Z7662 u44 44) u108 108),(R u79 Z557 79)⟩,⟨Z1428,(R Z5141 u78 78),Z1428,Z1428⟩,⟨Z2362,Z5864,Z2362,Z2362⟩,⟨Z3200,Z6846,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,(R (R Z7147 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u15 Z768 15),(R Z4760 u78 78),(R (R Z7846 u44 44) u108 108),(R u15 Z768 15)⟩,⟨(R Z1789 u36 36),(R Z5297 u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2610 49),(R Z6182 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R (R (R Z7283 u44 44) u82 82) u108 108),(R u65 Z221 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4904 u78 78),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2015,(R Z5618 u102 102),Z2015,Z2015⟩,⟨(R u56 Z2866 56),(R Z6519 u94 94),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u1 Z411 1),Z3858,(R (R Z7520 u88 88) u94 94),(R u1 Z411 1)⟩,⟨(R u90 Z1318 90),(R Z5041 u126 126),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2182,(R Z5749 u126 126),Z2182,Z2182⟩,⟨Z3071,(R (R Z6726 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z608,Z4317,(R Z7696 u94 94),Z608⟩,⟨Z1454,(R Z5168 u78 78),Z1454,Z1454⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5959,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6894 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3503,(R Z7184 u82 82),(R u1 Z90 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4800,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z5442 u126 126),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R Z2671 u36 36),(R Z6226 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z272 u22 22),Z3699,Z7340,(R Z272 u22 22)⟩,⟨(R u86 Z1112 86),(R Z4928 u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2045,(R Z5652 u126 126),Z2045,Z2045⟩,⟨(R u49 Z2930 49),Z6570,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z460,Z3880,(R (R Z7548 u88 88) u104 104),Z460⟩,⟨Z1369,(R Z5066 u78 78),Z1369,Z1369⟩,⟨(R Z2240 u108 108),(R (R Z5806 u102 102) u126 126),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3112,(R Z6761 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z660 79),Z4524,(R (R Z7736 u44 44) u108 108),(R u79 Z660 79)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5209,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6011 u44 44) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3268 63),(R Z6975 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z147,Z3561,(R (R Z7220 u82 82) u104 104),Z147⟩,⟨Z964,(R Z4848 u126 126),Z964,Z964⟩,⟨(R Z1918 u102 102),(R Z5474 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2732 113),(R Z6350 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3758,(R Z7381 u104 104),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),Z4984,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2115,Z5689,Z2115,Z2115⟩,⟨Z2976,Z6623,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z513 15),Z4034,(R (R (R Z7613 u44 44) u104 104) u108 108),(R u15 Z513 15)⟩,⟨Z1401,(R Z5115 u78 78),Z1401,Z1401⟩,⟨Z2344,Z5828,Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R Z6822 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4602 u102 102),Z7764,(R u15 Z728 15)⟩,⟨Z1630,Z5243,Z1630,Z1630⟩,⟨(R u113 Z2531 113),Z6063,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3322,(R (R Z7027 u44 44) u108 108),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3399,(R (R (R Z7090 u44 44) u88 88) u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z755 79),Z4743,(R (R (R Z7825 u44 44) u104 104) u108 108),(R u79 Z755 79)⟩,⟨(R Z1736 u36 36),(R Z5280 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2551 49),Z6139,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3619,(R Z7255 u82 82),(R u100 Z183 100)⟩,⟨Z985,Z4881,Z985,Z985⟩,⟨Z1940,Z5587,Z1940,Z1940⟩,⟨(R u63 (R u56 Z2814 56) 63),Z6442,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨Z378,Z3826,(R (R Z7505 u88 88) u104 104),Z378⟩,⟨(R Z1260 u26 26),(R Z5023 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2156,(R Z5731 u126 126),Z2156,Z2156⟩,⟨(R u63 Z3036 63),(R (R Z6684 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z586,Z4196,(R Z7671 u104 104),Z586⟩,⟨(R u90 Z1432 90),(R Z5146 u78 78),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2366,(R Z5887 u82 82),Z2366,Z2366⟩,⟨(R u63 Z3232 63),(R (R (R Z6864 u44 44) u104 104) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R Z7156 u104 104),(R u1 Z41 1)⟩,⟨(R u79 Z792 79),(R (R Z4767 u78 78) u126 126),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1799 100),(R Z5302 u126 126),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2624 113),(R Z6198 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3670,(R Z7287 u82 82),(R u65 Z232 65)⟩,⟨Z1023,(R Z4910 u78 78),Z1023,Z1023⟩,⟨(R Z2024 u104 104),(R (R Z5624 u102 102) u126 126),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u56 Z2875 56),Z6539,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u1 Z426 1),Z3862,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u1 Z426 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5046 u126 126),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R Z2186 u108 108),(R Z5791 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3086,Z6742,Z3086,Z3086⟩⟩,⟨⟨(R Z615 u108 108),Z4328,(R Z7708 u94 94),(R Z615 u108 108)⟩,⟨Z1471,(R Z5173 u78 78),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5973 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6907 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3521,(R (R (R Z7197 u44 44) u82 82) u108 108),(R u65 Z115 65)⟩,⟨Z917,Z4805,Z917,Z917⟩,⟨Z1875,Z5450,Z1875,Z1875⟩,⟨(R u100 Z2687 100),(R Z6251 u94 94),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z300,Z3715,(R Z7349 u94 94),Z300⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z4935,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2083,Z5657,Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z474,Z3884,(R (R (R Z7557 u44 44) u88 88) u108 108),Z474⟩,⟨Z1376,(R (R Z5072 u78 78) u126 126),Z1376,Z1376⟩,⟨Z2301,(R Z5812 u102 102),Z2301,Z2301⟩,⟨(R Z3120 u108 108),(R Z6772 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z688,Z4532,(R Z7748 u104 104),Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5214,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),Z6018,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R u56 Z3272 56) 63),(R Z6990 u94 94),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩⟩,⟨⟨⟨Z162,Z3578,(R (R (R Z7233 u44 44) u82 82) u108 108),Z162⟩,⟨Z969,Z4853,Z969,Z969⟩,⟨Z1923,(R Z5479 u102 102),Z1923,Z1923⟩,⟨(R u113 Z2743 113),(R Z6370 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3762,(R (R (R Z7406 u44 44) u88 88) u108 108),(R u79 Z346 79)⟩,⟨Z1187,(R Z4990 u126 126),Z1187,Z1187⟩,⟨Z2125,(R Z5701 u126 126),Z2125,Z2125⟩,⟨(R Z2990 u26 26),(R (R Z6654 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4086 u102 102),(R (R (R Z7638 u44 44) u94 94) u108 108),(R u15 Z524 15)⟩,⟨Z1411,(R Z5120 u78 78),Z1411,Z1411⟩,⟨Z2349,(R Z5834 u126 126),Z2349,Z2349⟩,⟨(R Z3175 u126 126),Z6827,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z734 15),Z4626,(R (R (R Z7777 u44 44) u104 104) u108 108),(R u15 Z734 15)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5249 u102 102),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2535 113),(R (R Z6082 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3326,Z7031,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,(R (R (R Z7048 u44 44) u82 82) u108 108),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),Z4678,(R (R Z7803 u44 44) u108 108),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5259 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),Z6091,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z172,Z3593,(R (R Z7240 u82 82) u94 94),Z172⟩,⟨Z974,(R Z4868 u102 102),Z974,Z974⟩,⟨Z1929,Z5486,Z1929,Z1929⟩,⟨(R u56 Z2755 56),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z357,Z3769,(R (R (R Z7469 u44 44) u104 104) u108 108),Z357⟩,⟨Z1199,(R Z5001 u126 126),Z1199,Z1199⟩,⟨Z2135,(R Z5718 u102 102),Z2135,Z2135⟩,⟨Z3005,Z6666,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z543 79),Z4106,(R Z7645 u104 104),(R u79 Z543 79)⟩,⟨(R u90 Z1421 90),(R Z5130 u78 78),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2355,(R Z5849 u126 126),Z2355,Z2355⟩,⟨Z3190,(R Z6836 u94 94),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3420,(R (R Z7121 u94 94) u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z761 15),Z4749,(R (R Z7834 u44 44) u108 108),(R u15 Z761 15)⟩,⟨Z1765,Z5287,Z1765,Z1765⟩,⟨(R u113 Z2573 113),Z6158,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z194,Z3637,(R (R Z7272 u82 82) u104 104),Z194⟩,⟨Z990,Z4889,Z990,Z990⟩,⟨Z1948,Z5600,Z1948,Z1948⟩,⟨(R u127 Z2849 127),(R (R Z6476 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3831,(R Z7510 u88 88),(R Z401 u104 104)⟩,⟨(R u90 Z1268 90),Z5030,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2169,Z5738,Z2169,Z2169⟩,⟨(R u127 Z3051 127),Z6693,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4224,(R (R Z7681 u44 44) u108 108),(R Z591 u44 44)⟩,⟨Z1437,(R (R Z5160 u78 78) u102 102),Z1437,Z1437⟩,⟨(R (R Z2395 u102 102) u126 126),Z5915,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u63 Z3238 63),(R (R Z6875 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,Z7167,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4775 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1848 100),(R Z5309 u126 126),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2636 113),(R Z6211 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z244,Z3684,(R (R Z7309 u88 88) u94 94),Z244⟩,⟨(R u86 Z1051 86),(R Z4917 u78 78),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2032,(R Z5631 u126 126),Z2032,Z2032⟩,⟨(R u56 Z2883 56),(R (R Z6552 u44 44) u108 108),(R u56 Z2883 56),(R u56 Z2883 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R (R (R Z7534 u44 44) u88 88) u108 108),(R u65 Z446 65)⟩,⟨Z1343,(R Z5056 u126 126),Z1343,Z1343⟩,⟨(R Z2212 u44 44),(R Z5797 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3096 u44 44),(R (R Z6750 u82 82) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4472,(R (R (R Z7718 u44 44) u94 94) u108 108),(R u15 Z621 15)⟩,⟨(R Z1496 u94 94),(R Z5181 u78 78),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2475 u44 44),Z5990,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3260 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3539,(R (R Z7206 u82 82) u88 88),(R u65 Z127 65)⟩,⟨Z948,Z4811,Z948,Z948⟩,⟨Z1894,Z5457,Z1894,Z1894⟩,⟨Z2700,Z6310,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z315 15),Z3722,(R (R Z7357 u44 44) u108 108),(R u15 Z315 15)⟩,⟨Z1132,Z4959,Z1132,Z1132⟩,⟨Z2104,(R Z5674 u102 102),Z2104,Z2104⟩,⟨(R u113 Z2956 113),Z6607,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3984,(R Z7563 u88 88),(R u90 Z495 90)⟩,⟨Z1389,(R Z5094 u78 78),Z1389,Z1389⟩,⟨Z2328,Z5819,Z2328,Z2328⟩,⟨(R u63 Z3125 63),(R Z6796 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z693,Z4547,(R Z7753 u104 104),Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5221 u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),Z6031,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3300 127),Z6999,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,Z7062,(R u1 Z12 1)⟩,⟨(R u79 Z746 79),(R Z4733 u78 78),(R (R Z7811 u44 44) u108 108),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5263,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6114 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3604,(R (R Z7245 u82 82) u94 94),(R u100 Z176 100)⟩,⟨Z978,(R Z4872 u102 102),Z978,Z978⟩,⟨Z1933,Z5492,Z1933,Z1933⟩,⟨(R u56 Z2765 56),(R Z6395 u88 88),(R u56 Z2765 56),(R u56 Z2765 56)⟩⟩,⟨⟨Z366,Z3793,(R Z7489 u88 88),Z366⟩,⟨(R Z1203 u22 22),Z5006,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2143,(R Z5723 u102 102),Z2143,Z2143⟩,⟨(R Z3012 u126 126),(R (R Z6675 u44 44) u108 108),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4129 u78 78),(R (R Z7655 u44 44) u108 108),(R u79 Z551 79)⟩,⟨Z1425,(R Z5136 u78 78),Z1425,Z1425⟩,⟨Z2359,Z5858,Z2359,Z2359⟩,⟨Z3197,Z6842,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R (R Z7132 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u15 Z765 15),(R Z4756 u78 78),(R (R Z7843 u44 44) u108 108),(R u15 Z765 15)⟩,⟨(R Z1786 u36 36),Z5293,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2596 49),(R Z6174 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3644,(R (R Z7276 u82 82) u104 104),(R u1 Z207 1)⟩,⟨Z1006,Z4894,Z1006,Z1006⟩,⟨Z1998,Z5604,Z1998,Z1998⟩,⟨(R u56 Z2860 56),(R Z6494 u94 94),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3848,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R (R Z405 u88 88) u104 104)⟩,⟨Z1280,(R Z5035 u126 126),Z1280,Z1280⟩,⟨Z2179,Z5745,Z2179,Z2179⟩,⟨(R u127 Z3062 127),Z6706,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z602,Z4246,(R Z7693 u94 94),Z602⟩,⟨Z1445,(R Z5165 u78 78),Z1445,Z1445⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z5943,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3244 63),Z6880,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,(R Z7178 u82 82),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4780,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5436,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u56 Z2658 56),(R Z6218 u82 82),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z262,Z3690,(R Z7317 u88 88),Z262⟩,⟨(R u86 Z1058 86),Z4924,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2039,Z5643,Z2039,Z2039⟩,⟨(R u49 Z2920 49),Z6562,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3877,(R Z7544 u88 88),(R u65 Z452 65)⟩,⟨Z1363,(R Z5062 u78 78),Z1363,Z1363⟩,⟨(R Z2236 u108 108),(R Z5802 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3106,(R (R Z6757 u82 82) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z657 79),(R Z4519 u102 102),(R (R (R Z7725 u44 44) u94 94) u108 108),(R u79 Z657 79)⟩,⟨Z1504,(R Z5188 u78 78),Z1504,Z1504⟩,⟨(R Z2479 u44 44),Z6006,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3265 63),Z6972,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z139,Z3557,(R (R Z7211 u82 82) u88 88),Z139⟩,⟨Z952,Z4836,Z952,Z952⟩,⟨Z1912,Z5462,Z1912,Z1912⟩,⟨(R u49 Z2719 49),(R (R Z6331 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3739,Z7375,(R u79 Z331 79)⟩,⟨Z1167,Z4980,Z1167,Z1167⟩,⟨Z2110,Z5681,Z2110,Z2110⟩,⟨Z2966,Z6615,Z2966,Z2966⟩⟩,⟨⟨(R u90 Z505 90),(R Z4015 u102 102),(R Z7590 u104 104),(R u90 Z505 90)⟩,⟨Z1394,(R Z5098 u78 78),Z1394,Z1394⟩,⟨Z2339,Z5824,Z2339,Z2339⟩,⟨(R u63 Z3136 63),(R Z6803 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z697,(R Z4594 u102 102),(R (R Z7761 u44 44) u108 108),Z697⟩,⟨Z1627,Z5239,Z1627,Z1627⟩,⟨(R u113 Z2528 113),(R Z6046 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,(R (R (R Z7017 u44 44) u104 104) u108 108),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3394,(R Z7083 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),Z4739,(R Z7821 u104 104),(R u79 Z751 79)⟩,⟨(R Z1733 u36 36),(R Z5277 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2548 49),Z6131,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3616,(R (R Z7250 u82 82) u104 104),(R u100 Z180 100)⟩,⟨Z982,Z4877,Z982,Z982⟩,⟨Z1937,Z5504,Z1937,Z1937⟩,⟨Z2806,Z6418,Z2806,Z2806⟩⟩,⟨⟨Z375,Z3810,(R Z7502 u88 88),Z375⟩,⟨(R Z1256 u26 26),(R Z5011 u126 126),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2153,Z5727,Z2153,Z2153⟩,⟨(R u63 Z3024 63),(R (R Z6680 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z565,(R (R Z4154 u78 78) u102 102),Z7665,Z565⟩,⟨Z1429,(R Z5142 u78 78),Z1429,Z1429⟩,⟨Z2363,(R Z5865 u126 126),Z2363,Z2363⟩,⟨Z3201,Z6847,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R Z7152 u104 104),(R u1 Z38 1)⟩,⟨(R u79 Z789 79),(R Z4762 u78 78),(R (R Z7847 u44 44) u108 108),(R u79 Z789 79)⟩,⟨(R u100 Z1796 100),Z5298,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2621 113),(R Z6186 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3661,(R (R (R Z7284 u44 44) u82 82) u108 108),(R u65 Z225 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4906 u78 78),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2016,(R Z5619 u102 102),Z2016,Z2016⟩,⟨(R u56 Z2870 56),(R Z6527 u94 94),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u1 Z414 1),Z3859,(R Z7522 u88 88),(R u1 Z414 1)⟩,⟨(R u90 Z1324 90),Z5042,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2183 u108 108),(R Z5752 u126 126),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3073,(R Z6731 u82 82),Z3073,Z3073⟩⟩,⟨⟨Z612,Z4319,(R (R (R Z7700 u44 44) u94 94) u108 108),Z612⟩,⟨Z1468,(R Z5170 u78 78),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5962 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),Z6898,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,(R Z7185 u82 82),(R u1 Z91 1)⟩,⟨(R Z887 u22 22),Z4801,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1871,Z5443,Z1871,Z1871⟩,⟨(R u100 Z2681 100),(R Z6227 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u86 Z276 86),Z3703,(R Z7343 u94 94),(R u86 Z276 86)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),Z4929,(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R u56 Z2046 56),(R Z5654 u102 102),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u49 Z2932 49),Z6578,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z463,Z3881,(R (R Z7550 u88 88) u104 104),Z463⟩,⟨Z1370,(R Z5067 u78 78),Z1370,Z1370⟩,⟨Z2241,(R Z5807 u102 102),Z2241,Z2241⟩,⟨Z3115,(R Z6763 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z676,Z4525,(R Z7741 u104 104),Z676⟩,⟨(R (R Z1525 u22 22) u26 26),Z5210,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2503 u108 108),(R (R Z6012 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 (R u56 Z3269 56) 63),(R (R Z6977 u44 44) u108 108),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩⟩,⟨⟨⟨Z152,Z3572,(R (R (R Z7222 u44 44) u82 82) u108 108),Z152⟩,⟨Z965,(R Z4850 u102 102),Z965,Z965⟩,⟨(R Z1919 u102 102),(R Z5475 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2733 113),(R Z6354 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3759,Z7387,(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),Z4986,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2116,(R Z5692 u126 126),Z2116,Z2116⟩,⟨Z2977,(R (R (R Z6634 u44 44) u104 104) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z517 15),Z4054,(R Z7614 u104 104),(R u15 Z517 15)⟩,⟨Z1402,(R Z5116 u78 78),Z1402,Z1402⟩,⟨Z2345,Z5830,Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R (R Z6824 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4606 u102 102),Z7766,(R u15 Z730 15)⟩,⟨Z1631,Z5245,Z1631,Z1631⟩,⟨(R u113 Z2532 113),Z6066,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3323,(R (R Z7028 u44 44) u108 108),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R Z7091 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),Z4744,(R (R (R Z7826 u44 44) u104 104) u108 108),(R u79 Z757 79)⟩,⟨Z1737,(R Z5281 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2568 113),Z6147,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3620,(R Z7256 u82 82),(R u100 Z185 100)⟩,⟨Z986,(R Z4882 u126 126),Z986,Z986⟩,⟨Z1941,(R Z5589 u102 102),Z1941,Z1941⟩,⟨(R u63 (R u56 Z2815 56) 63),Z6454,(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨Z379,Z3827,(R Z7506 u88 88),Z379⟩,⟨(R u90 Z1262 90),(R Z5024 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2159 u44 44),Z5732,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3037 63),(R (R Z6686 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4204,(R (R Z7673 u44 44) u108 108),(R Z587 u44 44)⟩,⟨(R u90 Z1433 90),(R (R Z5147 u78 78) u126 126),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2367,(R Z5899 u88 88),Z2367,Z2367⟩,⟨(R u63 Z3233 63),(R Z6866 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,(R (R Z7158 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u79 Z793 79),Z4769,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1800 100),Z5303,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2632 113),(R Z6199 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3672,(R Z7290 u82 82),(R u65 Z233 65)⟩,⟨(R Z1044 u22 22),(R (R Z4912 u78 78) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2025 u104 104),Z5626,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u56 Z2878 56),(R Z6542 u104 104),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3863,(R Z7527 u88 88),(R u65 Z434 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5047,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2187,(R Z5792 u102 102),Z2187,Z2187⟩,⟨(R Z3092 u44 44),(R (R Z6743 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4333 u102 102),(R (R (R (R Z7713 u44 44) u94 94) u104 104) u108 108),(R Z616 u108 108)⟩,⟨Z1473,(R Z5174 u78 78),Z1473,Z1473⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5974 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6909 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3522,(R (R Z7202 u82 82) u88 88),(R u65 Z116 65)⟩,⟨Z922,Z4806,Z922,Z922⟩,⟨Z1885,Z5452,Z1885,Z1885⟩,⟨Z2688,(R (R Z6274 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨(R u15 Z302 15),Z3716,(R Z7351 u94 94),(R u15 Z302 15)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4936 u126 126),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2084,Z5659,Z2084,Z2084⟩,⟨(R u113 Z2947 113),Z6591,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3885,(R (R (R Z7558 u44 44) u88 88) u108 108),(R Z483 u26 26)⟩,⟨Z1381,(R Z5089 u78 78),Z1381,Z1381⟩,⟨Z2318,(R (R Z5813 u102 102) u126 126),Z2318,Z2318⟩,⟨(R Z3121 u108 108),(R (R Z6774 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z689,Z4536,(R (R (R Z7749 u44 44) u104 104) u108 108),Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5215,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),Z6022,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u56 Z3273 56) 63),Z6993,(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3579,(R Z7234 u82 82),(R Z164 u36 36)⟩,⟨Z970,Z4854,Z970,Z970⟩,⟨Z1925,(R (R Z5480 u102 102) u126 126),Z1925,Z1925⟩,⟨(R u113 Z2744 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z349,Z3763,(R (R Z7429 u44 44) u108 108),Z349⟩,⟨(R u56 Z1189 56),Z4991,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2130,Z5703,Z2130,Z2130⟩,⟨(R Z2991 u26 26),(R (R Z6655 u44 44) u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4087 u102 102),(R Z7639 u94 94),(R u15 Z525 15)⟩,⟨Z1412,(R Z5125 u78 78),Z1412,Z1412⟩,⟨Z2350,(R Z5837 u126 126),Z2350,Z2350⟩,⟨Z3182,(R Z6829 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z735 15),Z4634,(R (R Z7789 u44 44) u108 108),(R u15 Z735 15)⟩,⟨(R Z1655 u94 94),Z5251,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2536 113),(R (R Z6083 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,Z7033,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,(R Z7050 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),Z4680,(R (R Z7808 u44 44) u108 108),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5260,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,Z6095,Z2541,Z2541⟩⟩,⟨⟨Z173,Z3595,(R (R (R Z7241 u82 82) u94 94) u104 104),Z173⟩,⟨Z975,(R Z4869 u102 102),Z975,Z975⟩,⟨Z1930,(R Z5487 u126 126),Z1930,Z1930⟩,⟨(R u56 Z2756 56),(R Z6386 u88 88),(R u56 Z2756 56),(R u56 Z2756 56)⟩⟩,⟨⟨Z359,Z3771,(R Z7470 u104 104),Z359⟩,⟨(R u56 Z1200 56),(R Z5003 u102 102),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2136,(R Z5719 u102 102),Z2136,Z2136⟩,⟨(R u90 Z3006 90),Z6667,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z544 79),Z4115,(R (R Z7647 u44 44) u108 108),(R u79 Z544 79)⟩,⟨(R u90 Z1422 90),(R Z5131 u78 78),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2356,Z5853,Z2356,Z2356⟩,⟨Z3194,(R Z6837 u94 94),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3432,(R (R (R Z7123 u44 44) u94 94) u108 108),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R Z4750 u126 126),(R (R Z7836 u44 44) u108 108),(R u15 Z762 15)⟩,⟨Z1782,Z5288,Z1782,Z1782⟩,⟨(R u113 Z2575 113),Z6159,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3639,(R (R (R (R Z7273 u44 44) u82 82) u104 104) u108 108),(R u1 Z199 1)⟩,⟨Z995,Z4890,Z995,Z995⟩,⟨Z1950,Z5601,Z1950,Z1950⟩,⟨(R u127 Z2850 127),Z6486,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3832,(R (R Z7512 u88 88) u94 94),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1271 90),Z5031,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2170,Z5739,Z2170,Z2170⟩,⟨(R u127 Z3056 127),Z6694,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z593,Z4238,(R Z7689 u94 94),Z593⟩,⟨Z1438,(R (R Z5161 u78 78) u102 102),Z1438,Z1438⟩,⟨(R (R Z2396 u78 78) u102 102),Z5919,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3239 63),(R (R Z6876 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,Z7170,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4776,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1854 100),(R Z5312 u126 126),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2645,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2645,Z2645⟩⟩,⟨⟨Z247,Z3686,(R Z7310 u88 88),Z247⟩,⟨(R u86 Z1052 86),(R Z4919 u78 78),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u56 Z2033 56),Z5636,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2884 56),Z6555,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R (R Z7539 u88 88) u104 104),(R u65 Z447 65)⟩,⟨Z1345,(R Z5058 u78 78),Z1345,Z1345⟩,⟨(R Z2214 u44 44),(R Z5798 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3097 u44 44),(R Z6752 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4511 u126 126),(R Z7719 u94 94),(R u15 Z622 15)⟩,⟨(R Z1497 u94 94),(R (R Z5182 u78 78) u126 126),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2476 u44 44),Z5994,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3261 127),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,(R (R Z7207 u82 82) u88 88),(R u65 Z128 65)⟩,⟨Z949,(R Z4812 u126 126),Z949,Z949⟩,⟨Z1896,Z5458,Z1896,Z1896⟩,⟨(R u49 Z2706 49),Z6314,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3733,Z7360,(R u15 Z318 15)⟩,⟨Z1151,Z4962,Z1151,Z1151⟩,⟨Z2107,(R Z5676 u102 102),Z2107,Z2107⟩,⟨(R u113 Z2958 113),(R (R Z6610 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3992,(R Z7564 u88 88),(R u90 Z499 90)⟩,⟨Z1390,(R Z5095 u78 78),Z1390,Z1390⟩,⟨Z2329,Z5821,Z2329,Z2329⟩,⟨(R u63 Z3126 63),(R (R Z6799 u88 88) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z694,Z4548,(R (R Z7754 u44 44) u108 108),Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5235,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),(R Z6034 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R (R Z3316 u120 120) u126 126),(R Z7009 u104 104),(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,Z7067,(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z4734,Z7815,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5264,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),(R Z6115 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3613,(R (R Z7246 u82 82) u94 94),(R u100 Z177 100)⟩,⟨Z979,(R Z4874 u102 102),Z979,Z979⟩,⟨Z1934,(R Z5493 u126 126),Z1934,Z1934⟩,⟨(R u56 Z2767 56),(R Z6398 u88 88),(R u56 Z2767 56),(R u56 Z2767 56)⟩⟩,⟨⟨Z369,Z3794,(R Z7491 u88 88),Z369⟩,⟨Z1235,Z5007,Z1235,Z1235⟩,⟨Z2144,(R (R Z5724 u102 102) u126 126),Z2144,Z2144⟩,⟨Z3018,(R (R Z6676 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),(R Z4131 u78 78),Z7658,(R u79 Z555 79)⟩,⟨Z1426,(R (R Z5139 u78 78) u102 102),Z1426,Z1426⟩,⟨Z2360,(R Z5859 u126 126),Z2360,Z2360⟩,⟨Z3198,(R (R Z6843 u44 44) u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z35,Z3439,Z7134,Z35⟩,⟨(R u15 Z766 15),(R Z4757 u78 78),(R (R Z7844 u44 44) u108 108),(R u15 Z766 15)⟩,⟨(R Z1787 u36 36),Z5294,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2597 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3645,(R (R Z7277 u82 82) u104 104),(R u1 Z211 1)⟩,⟨Z1016,Z4899,Z1016,Z1016⟩,⟨Z2001,Z5606,Z2001,Z2001⟩,⟨(R u56 Z2862 56),(R Z6498 u94 94),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z406,Z3849,(R (R Z7518 u88 88) u94 94),Z406⟩,⟨Z1287,Z5038,Z1287,Z1287⟩,⟨Z2180,(R Z5746 u126 126),Z2180,Z2180⟩,⟨(R u127 Z3063 127),Z6710,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z603,Z4247,(R Z7694 u94 94),Z603⟩,⟨Z1447,(R Z5166 u78 78),Z1447,Z1447⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z5947,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3247 63),Z6881,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,(R (R Z7181 u82 82) u104 104),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4782,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5439,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u56 Z2660 56),(R Z6222 u82 82),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R Z268 u22 22),Z3691,(R Z7336 u104 104),(R Z268 u22 22)⟩,⟨Z1063,Z4925,Z1063,Z1063⟩,⟨(R u56 Z2040 56),Z5648,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u49 Z2921 49),Z6563,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,Z3878,(R (R Z7546 u88 88) u104 104),Z455⟩,⟨Z1364,(R (R Z5064 u78 78) u102 102),Z1364,Z1364⟩,⟨(R Z2237 u108 108),(R Z5803 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3108,(R (R (R Z6759 u44 44) u82 82) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z658 79),(R Z4520 u102 102),(R (R (R Z7726 u44 44) u94 94) u108 108),(R u79 Z658 79)⟩,⟨Z1510,(R (R Z5189 u78 78) u126 126),Z1510,Z1510⟩,⟨Z2496,Z6007,Z2496,Z2496⟩,⟨(R u63 (R u56 Z3266 56) 63),Z6973,(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩⟩,⟨⟨⟨Z141,Z3559,(R (R Z7212 u82 82) u88 88),Z141⟩,⟨Z960,Z4838,Z960,Z960⟩,⟨Z1913,(R Z5463 u126 126),Z1913,Z1913⟩,⟨(R u113 Z2727 113),(R (R Z6332 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3746,(R (R (R Z7378 u44 44) u104 104) u108 108),(R u79 Z334 79)⟩,⟨Z1168,(R Z4982 u102 102),Z1168,Z1168⟩,⟨Z2112,Z5683,Z2112,Z2112⟩,⟨Z2968,Z6619,Z2968,Z2968⟩⟩,⟨⟨(R Z507 u78 78),Z4022,(R (R Z7592 u44 44) u108 108),(R Z507 u78 78)⟩,⟨Z1399,(R Z5100 u78 78),Z1399,Z1399⟩,⟨Z2342,Z5826,Z2342,Z2342⟩,⟨(R u63 Z3140 63),(R Z6805 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4596 u102 102),(R (R Z7762 u44 44) u108 108),(R u15 Z726 15)⟩,⟨Z1628,Z5240,Z1628,Z1628⟩,⟨(R u113 Z2529 113),Z6050,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R Z7018 u104 104),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3395,(R Z7085 u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z752 79),Z4740,(R (R (R Z7823 u44 44) u104 104) u108 108),(R u79 Z752 79)⟩,⟨(R Z1734 u36 36),(R Z5278 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2549 49),Z6134,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z181,Z3617,(R (R (R Z7252 u44 44) u82 82) u108 108),Z181⟩,⟨Z983,Z4878,Z983,Z983⟩,⟨Z1938,(R Z5505 u126 126),Z1938,Z1938⟩,⟨(R u63 (R u56 Z2808 56) 63),(R (R Z6430 u44 44) u108 108),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩⟩,⟨⟨Z376,Z3813,(R Z7503 u88 88),Z376⟩,⟨(R Z1257 u26 26),(R Z5021 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2154,Z5728,Z2154,Z2154⟩,⟨(R u63 Z3025 63),(R (R Z6682 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z567,(R (R Z4155 u78 78) u102 102),(R (R (R Z7668 u44 44) u104 104) u108 108),Z567⟩,⟨Z1430,(R Z5143 u78 78),Z1430,Z1430⟩,⟨Z2364,(R Z5868 u126 126),Z2364,Z2364⟩,⟨Z3202,(R Z6856 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R (R (R Z7153 u44 44) u104 104) u108 108),(R u1 Z39 1)⟩,⟨(R u79 Z790 79),(R Z4763 u78 78),(R (R Z7848 u44 44) u108 108),(R u79 Z790 79)⟩,⟨(R u100 Z1797 100),Z5299,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2622 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3663,(R (R (R Z7285 u44 44) u82 82) u108 108),(R u65 Z226 65)⟩,⟨(R Z1021 u88 88),(R Z4908 u78 78),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2019,(R Z5621 u102 102),Z2019,Z2019⟩,⟨(R u56 Z2871 56),Z6534,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u1 Z415 1),Z3860,(R Z7523 u88 88),(R u1 Z415 1)⟩,⟨(R u90 Z1330 90),Z5043,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2184 u108 108),(R Z5789 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3080,(R Z6737 u94 94),Z3080,Z3080⟩⟩,⟨⟨(R Z613 u108 108),Z4325,(R (R Z7705 u94 94) u104 104),(R Z613 u108 108)⟩,⟨Z1469,(R (R Z5171 u78 78) u126 126),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5963 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3508,(R (R Z7188 u82 82) u88 88),(R u1 Z92 1)⟩,⟨(R Z888 u26 26),Z4802,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1873,(R Z5445 u102 102),Z1873,Z1873⟩,⟨Z2682,(R Z6230 u82 82),Z2682,Z2682⟩⟩,⟨⟨(R u86 Z285 86),Z3706,(R (R Z7346 u94 94) u104 104),(R u86 Z285 86)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),Z4930,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨(R u56 Z2050 56),Z5655,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2940 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z470,Z3882,(R (R Z7551 u88 88) u104 104),Z470⟩,⟨Z1371,(R Z5069 u78 78),Z1371,Z1371⟩,⟨Z2295,(R Z5809 u102 102),Z2295,Z2295⟩,⟨(R Z3118 u108 108),Z6769,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z677,Z4527,(R (R Z7743 u44 44) u108 108),Z677⟩,⟨Z1553,Z5211,Z1553,Z1553⟩,⟨(R Z2504 u104 104),Z6014,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3270 63),(R Z6982 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z153,Z3575,(R (R Z7227 u82 82) u94 94),Z153⟩,⟨Z966,Z4851,Z966,Z966⟩,⟨(R Z1920 u102 102),(R Z5476 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2738 113),(R (R Z6358 u88 88) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3760,(R (R Z7389 u44 44) u108 108),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),Z4987,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2121,Z5694,Z2121,Z2121⟩,⟨Z2979,(R (R (R Z6635 u44 44) u104 104) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z518 15),Z4056,(R Z7633 u94 94),(R u15 Z518 15)⟩,⟨Z1403,(R (R Z5118 u78 78) u102 102),Z1403,Z1403⟩,⟨Z2347,(R Z5831 u126 126),Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z6825,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4615 u102 102),Z7767,(R u15 Z731 15)⟩,⟨Z1651,(R Z5246 u126 126),Z1651,Z1651⟩,⟨(R u113 Z2533 113),Z6070,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,(R (R Z7029 u44 44) u108 108),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,(R Z7094 u88 88),(R u65 Z26 65)⟩,⟨Z758,Z4745,(R Z7828 u104 104),Z758⟩,⟨(R u100 Z1752 100),(R Z5283 u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2569 113),(R (R Z6150 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3632,(R (R (R Z7260 u44 44) u82 82) u108 108),(R u100 Z186 100)⟩,⟨Z987,Z4883,Z987,Z987⟩,⟨Z1942,Z5596,Z1942,Z1942⟩,⟨(R u63 Z2826 63),(R Z6466 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z380,Z3828,(R (R (R Z7507 u44 44) u88 88) u108 108),Z380⟩,⟨(R u90 Z1264 90),(R Z5025 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2162 u44 44),Z5734,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3045 127),(R (R Z6687 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4210,(R (R Z7678 u44 44) u108 108),(R Z588 u44 44)⟩,⟨(R u90 Z1434 90),(R (R Z5157 u78 78) u102 102),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2368,Z5903,Z2368,Z2368⟩,⟨(R u63 Z3234 63),(R Z6867 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R (R Z7164 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u79 Z794 79),Z4771,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1808,Z5305,Z1808,Z1808⟩,⟨(R u113 Z2633 113),(R Z6202 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3677,(R Z7291 u82 82),(R u65 Z237 65)⟩,⟨(R Z1045 u22 22),(R Z4913 u78 78),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2027 u104 104),Z5627,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u56 Z2880 56),Z6547,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R Z7528 u88 88),(R u65 Z437 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5049,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R Z2188 u108 108),(R Z5794 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3093,Z6745,Z3093,Z3093⟩⟩,⟨⟨(R Z617 u108 108),Z4354,(R (R Z7714 u94 94) u104 104),(R Z617 u108 108)⟩,⟨Z1490,(R (R Z5177 u78 78) u126 126),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5978,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,(R (R Z7203 u82 82) u88 88),(R u65 Z117 65)⟩,⟨Z934,Z4807,Z934,Z934⟩,⟨Z1886,(R Z5453 u126 126),Z1886,Z1886⟩,⟨(R u100 Z2689 100),(R (R Z6275 u44 44) u108 108),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u15 Z305 15),Z3718,(R Z7352 u94 94),(R u15 Z305 15)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),Z4953,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2086,Z5661,Z2086,Z2086⟩,⟨(R u113 Z2952 113),Z6594,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3886,(R (R (R Z7559 u44 44) u88 88) u108 108),(R Z484 u26 26)⟩,⟨Z1382,(R Z5090 u78 78),Z1382,Z1382⟩,⟨Z2319,(R (R Z5816 u102 102) u126 126),Z2319,Z2319⟩,⟨(R Z3122 u108 108),Z6775,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z690,Z4537,(R Z7750 u104 104),Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5216,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),Z6023,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3274 63),(R Z6994 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3582,(R Z7235 u82 82),(R Z165 u36 36)⟩,⟨Z971,Z4855,Z971,Z971⟩,⟨Z1926,Z5481,Z1926,Z1926⟩,⟨(R u113 Z2745 113),(R Z6378 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z353,Z3764,(R (R Z7437 u94 94) u104 104),Z353⟩,⟨Z1190,(R Z4993 u102 102),Z1190,Z1190⟩,⟨Z2131,(R Z5704 u126 126),Z2131,Z2131⟩,⟨Z2994,(R (R Z6656 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z529 15),Z4090,(R Z7640 u94 94),(R u15 Z529 15)⟩,⟨Z1413,(R (R Z5126 u78 78) u126 126),Z1413,Z1413⟩,⟨Z2351,Z5839,Z2351,Z2351⟩,⟨Z3184,(R (R Z6832 u94 94) u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z737 15),Z4636,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u15 Z737 15)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5254,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2537 113),(R (R Z6084 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R (R Z7039 u82 82) u88 88),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3375,(R Z7057 u94 94),(R u1 Z8 1)⟩,⟨(R u79 Z744 79),Z4694,(R (R Z7809 u44 44) u108 108),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5261,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6102 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3596,(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u100 Z174 100)⟩,⟨Z976,(R Z4870 u102 102),Z976,Z976⟩,⟨Z1931,Z5488,Z1931,Z1931⟩,⟨Z2761,(R Z6387 u88 88),Z2761,Z2761⟩⟩,⟨⟨Z360,Z3773,(R (R Z7482 u44 44) u108 108),Z360⟩,⟨(R u56 Z1201 56),Z5004,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2141,(R Z5720 u102 102),Z2141,Z2141⟩,⟨(R u90 Z3007 90),Z6670,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4121 u78 78),Z7650,(R u79 Z545 79)⟩,⟨(R u90 Z1423 90),(R Z5132 u78 78),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2357,Z5855,Z2357,Z2357⟩,⟨Z3195,(R Z6838 u94 94),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3434,(R Z7124 u94 94),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),(R Z4751 u78 78),Z7838,(R u15 Z763 15)⟩,⟨Z1783,Z5290,Z1783,Z1783⟩,⟨(R Z2593 u82 82),Z6162,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,(R (R Z7274 u82 82) u104 104),(R u1 Z200 1)⟩,⟨Z1004,Z4892,Z1004,Z1004⟩,⟨Z1977,Z5602,Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z6487,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3842,(R (R Z7514 u88 88) u94 94),(R (R Z403 u88 88) u104 104)⟩,⟨Z1273,Z5032,Z1273,Z1273⟩,⟨Z2171,Z5741,Z2171,Z2171⟩,⟨(R u127 Z3057 127),Z6695,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z594,Z4240,(R (R Z7690 u94 94) u104 104),Z594⟩,⟨Z1439,(R (R Z5163 u78 78) u102 102),Z1439,Z1439⟩,⟨(R (R Z2397 u78 78) u126 126),Z5931,(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨(R u63 Z3241 63),(R (R Z6877 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R (R Z7174 u82 82) u88 88),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4777,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1860 100),Z5432,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2647,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z249,Z3688,(R (R (R Z7315 u44 44) u88 88) u108 108),Z249⟩,⟨(R u86 Z1053 86),(R (R Z4920 u78 78) u126 126),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2034,Z5638,Z2034,Z2034⟩,⟨(R u56 Z2885 56),Z6558,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R (R (R Z7541 u44 44) u88 88) u108 108),(R u65 Z449 65)⟩,⟨Z1356,(R Z5060 u78 78),Z1356,Z1356⟩,⟨Z2229,(R Z5800 u102 102),Z2229,Z2229⟩,⟨Z3099,(R (R Z6753 u82 82) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z630 15),(R Z4517 u102 102),(R (R (R Z7723 u44 44) u94 94) u108 108),(R u15 Z630 15)⟩,⟨Z1499,(R Z5183 u78 78),Z1499,Z1499⟩,⟨(R Z2477 u44 44),Z5998,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3263 127),(R Z6957 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3547,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u65 Z129 65)⟩,⟨Z950,Z4827,Z950,Z950⟩,⟨Z1897,Z5459,Z1897,Z1897⟩,⟨(R u49 Z2707 49),Z6318,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3735,Z7361,(R u15 Z320 15)⟩,⟨Z1153,Z4964,Z1153,Z1153⟩,⟨Z2108,(R Z5678 u102 102),Z2108,Z2108⟩,⟨Z2961,(R (R Z6611 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z500,Z4007,(R Z7565 u88 88),Z500⟩,⟨Z1392,(R Z5096 u78 78),Z1392,Z1392⟩,⟨Z2330,(R Z5822 u126 126),Z2330,Z2330⟩,⟨(R u63 Z3127 63),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z695,(R Z4552 u126 126),(R (R Z7759 u44 44) u108 108),Z695⟩,⟨Z1606,Z5236,Z1606,Z1606⟩,⟨(R u113 Z2526 113),(R Z6035 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R (R Z7011 u44 44) u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R Z7075 u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z748 79),Z4736,(R (R (R Z7818 u44 44) u104 104) u108 108),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5266,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),Z6123,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z178,Z3614,(R (R Z7247 u82 82) u94 94),Z178⟩,⟨Z980,(R (R Z4875 u102 102) u126 126),Z980,Z980⟩,⟨Z1935,Z5495,Z1935,Z1935⟩,⟨(R Z2778 u22 22),Z6402,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z372,Z3799,(R (R (R Z7496 u44 44) u88 88) u108 108),Z372⟩,⟨Z1251,Z5008,Z1251,Z1251⟩,⟨Z2145,Z5725,Z2145,Z2145⟩,⟨(R u63 Z3019 63),(R (R Z6678 u44 44) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4148 u78 78),(R Z7660 u104 104),(R u79 Z556 79)⟩,⟨Z1427,(R Z5140 u78 78),Z1427,Z1427⟩,⟨Z2361,(R Z5862 u126 126),Z2361,Z2361⟩,⟨Z3199,Z6845,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R Z7145 u104 104),(R u1 Z36 1)⟩,⟨(R u15 Z767 15),(R (R Z4759 u78 78) u102 102),(R (R Z7845 u44 44) u108 108),(R u15 Z767 15)⟩,⟨(R Z1788 u36 36),Z5296,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2598 49),(R (R Z6179 u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3647,(R (R (R Z7278 u44 44) u82 82) u108 108),(R u1 Z213 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4900 u126 126),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2002,(R Z5607 u126 126),Z2002,Z2002⟩,⟨(R u56 Z2865 56),(R (R (R Z6514 u44 44) u94 94) u108 108),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R (R Z7519 u88 88) u94 94),(R u1 Z408 1)⟩,⟨(R u90 Z1317 90),Z5040,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2181,Z5748,Z2181,Z2181⟩,⟨Z3068,Z6719,Z3068,Z3068⟩⟩,⟨⟨Z605,Z4248,(R Z7695 u94 94),Z605⟩,⟨Z1452,(R Z5167 u78 78),Z1452,Z1452⟩,⟨Z2401,Z5954,Z2401,Z2401⟩,⟨(R u127 Z3248 127),Z6882,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z88,Z3501,(R (R (R Z7183 u44 44) u82 82) u108 108),Z88⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4783 u126 126),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5441,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u56 Z2665 56),(R Z6223 u82 82),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R Z270 u22 22),Z3697,(R (R Z7338 u44 44) u108 108),(R Z270 u22 22)⟩,⟨Z1075,Z4926,Z1075,Z1075⟩,⟨(R u56 Z2044 56),(R Z5649 u126 126),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u49 Z2929 49),Z6566,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z459,Z3879,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),Z459⟩,⟨Z1366,(R Z5065 u78 78),Z1366,Z1366⟩,⟨(R Z2238 u108 108),(R Z5805 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3110,(R Z6760 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z659 79),Z4522,(R Z7730 u94 94),(R u79 Z659 79)⟩,⟨Z1516,(R (R Z5192 u78 78) u126 126),Z1516,Z1516⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6010 u44 44) u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3267 63),Z6974,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z146,Z3560,(R (R Z7214 u82 82) u88 88),Z146⟩,⟨Z961,(R Z4840 u102 102),Z961,Z961⟩,⟨Z1917,(R Z5473 u102 102),Z1917,Z1917⟩,⟨(R u113 Z2731 113),Z6343,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3756,(R Z7380 u104 104),(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),Z4983,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2113,(R Z5686 u126 126),Z2113,Z2113⟩,⟨Z2971,Z6622,Z2971,Z2971⟩⟩,⟨⟨Z512,Z4024,(R Z7612 u104 104),Z512⟩,⟨Z1400,(R (R Z5101 u78 78) u126 126),Z1400,Z1400⟩,⟨Z2343,(R Z5827 u126 126),Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R Z6818 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4598 u102 102),Z7763,(R u15 Z727 15)⟩,⟨Z1629,Z5241,Z1629,Z1629⟩,⟨(R u113 Z2530 113),Z6062,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,(R Z7020 u104 104),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3397,(R (R Z7088 u88 88) u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z754 79),(R Z4742 u102 102),(R (R (R Z7824 u44 44) u104 104) u108 108),(R u79 Z754 79)⟩,⟨(R Z1735 u36 36),(R Z5279 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2550 49),Z6138,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3618,(R Z7254 u82 82),(R u100 Z182 100)⟩,⟨Z984,Z4879,Z984,Z984⟩,⟨Z1939,(R Z5508 u126 126),Z1939,Z1939⟩,⟨(R u63 (R u56 Z2811 56) 63),Z6438,(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩⟩,⟨⟨Z377,Z3823,(R Z7504 u88 88),Z377⟩,⟨(R Z1259 u26 26),(R Z5022 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2155,Z5730,Z2155,Z2155⟩,⟨(R u63 Z3031 63),(R (R Z6683 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z579,(R Z4158 u78 78),(R Z7669 u104 104),Z579⟩,⟨(R u90 Z1431 90),(R Z5144 u78 78),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2365,(R Z5871 u126 126),Z2365,Z2365⟩,⟨Z3203,(R (R Z6858 u44 44) u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,(R Z7154 u104 104),(R u1 Z40 1)⟩,⟨(R u79 Z791 79),(R Z4764 u78 78),Z7849,(R u79 Z791 79)⟩,⟨(R u100 Z1798 100),Z5301,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2623 113),(R Z6194 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3665,(R (R (R Z7286 u44 44) u82 82) u108 108),(R u65 Z227 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4909 u78 78),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2022,(R Z5623 u102 102),Z2022,Z2022⟩,⟨(R u56 Z2872 56),Z6538,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u1 Z420 1),Z3861,(R (R Z7524 u88 88) u104 104),(R u1 Z420 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5045,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R Z2185 u108 108),(R Z5790 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3082,Z6738,Z3082,Z3082⟩⟩,⟨⟨(R Z614 u108 108),Z4327,(R (R (R Z7707 u44 44) u94 94) u108 108),(R Z614 u108 108)⟩,⟨Z1470,(R Z5172 u78 78),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5970,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6905 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R (R Z7195 u82 82) u104 104),(R u1 Z104 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4804 u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1874,Z5447,Z1874,Z1874⟩,⟨(R u100 Z2683 100),Z6247,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3708,(R (R (R Z7348 u44 44) u94 94) u108 108),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4933,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R Z2052 u36 36),Z5656,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u113 Z2943 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z472,Z3883,(R (R (R Z7552 u44 44) u88 88) u108 108),Z472⟩,⟨Z1375,(R Z5071 u78 78),Z1375,Z1375⟩,⟨Z2300,(R (R Z5810 u102 102) u126 126),Z2300,Z2300⟩,⟨Z3119,Z6771,Z3119,Z3119⟩⟩,⟨⟨Z681,Z4530,Z7746,Z681⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5213 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6015,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3271 63),(R (R Z6985 u94 94) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z158,Z3577,(R (R Z7231 u82 82) u104 104),Z158⟩,⟨Z967,Z4852,Z967,Z967⟩,⟨(R Z1922 u102 102),(R Z5477 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2739 113),(R Z6362 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3761,(R Z7401 u88 88),(R u79 Z344 79)⟩,⟨Z1181,Z4989,Z1181,Z1181⟩,⟨Z2122,Z5696,Z2122,Z2122⟩,⟨(R Z2989 u26 26),(R (R (R Z6636 u44 44) u104 104) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4085 u102 102),(R (R Z7636 u94 94) u104 104),(R u15 Z519 15)⟩,⟨Z1404,(R Z5119 u78 78),Z1404,Z1404⟩,⟨Z2348,Z5833,Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z6826,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4622,Z7768,(R u15 Z732 15)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5247,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2534 113),Z6071,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,(R (R Z7030 u44 44) u108 108),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R Z7100 u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z759 15),Z4746,(R Z7832 u104 104),(R u15 Z759 15)⟩,⟨(R u100 Z1753 100),(R (R Z5284 u102 102) u126 126),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2570 113),(R (R Z6151 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3633,(R (R Z7265 u82 82) u104 104),(R u100 Z187 100)⟩,⟨Z988,Z4885,Z988,Z988⟩,⟨Z1943,(R Z5597 u126 126),Z1943,Z1943⟩,⟨(R u127 Z2846 127),(R (R Z6474 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z390,Z3829,(R Z7508 u88 88),Z390⟩,⟨(R u90 Z1265 90),(R Z5027 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2167,Z5736,Z2167,Z2167⟩,⟨(R u127 Z3049 127),(R (R Z6688 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4217 u102 102),(R (R Z7679 u44 44) u108 108),(R Z589 u44 44)⟩,⟨(R u90 Z1435 90),(R (R Z5158 u78 78) u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2369,Z5907,Z2369,Z2369⟩,⟨(R u63 Z3235 63),Z6873,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R (R Z7165 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R Z810 u78 78),Z4772,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1817,(R Z5306 u126 126),Z1817,Z1817⟩,⟨(R u113 Z2634 113),(R Z6203 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3680,(R Z7292 u82 82),(R u65 Z238 65)⟩,⟨(R Z1046 u22 22),(R Z4914 u78 78),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2028 u104 104),Z5628,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u56 Z2881 56),(R (R Z6550 u44 44) u108 108),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R Z7529 u88 88),(R u65 Z440 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5052,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2189,(R (R Z5795 u102 102) u126 126),Z2189,Z2189⟩,⟨(R Z3094 u44 44),Z6747,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z618,Z4428,(R (R Z7716 u94 94) u104 104),Z618⟩,⟨(R Z1494 u94 94),(R Z5178 u78 78),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5982,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6947 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,(R (R (R Z7204 u82 82) u88 88) u94 94),(R u65 Z118 65)⟩,⟨Z940,Z4808,Z940,Z940⟩,⟨Z1892,(R Z5455 u102 102),Z1892,Z1892⟩,⟨(R u100 Z2693 100),(R (R Z6276 u44 44) u108 108),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3719,(R Z7355 u104 104),(R u15 Z308 15)⟩,⟨Z1129,Z4955,Z1129,Z1129⟩,⟨Z2095,(R Z5662 u126 126),Z2095,Z2095⟩,⟨(R u113 Z2953 113),Z6595,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3982,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u90 Z488 90)⟩,⟨Z1383,(R Z5091 u78 78),Z1383,Z1383⟩,⟨Z2326,Z5817,Z2326,Z2326⟩,⟨(R Z3123 u108 108),Z6776,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z691,Z4540,(R Z7751 u104 104),Z691⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5218,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2515 49),Z6026,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),(R (R Z6996 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3589,(R Z7236 u82 82),(R Z166 u36 36)⟩,⟨Z972,Z4857,Z972,Z972⟩,⟨Z1927,Z5483,Z1927,Z1927⟩,⟨Z2750,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2750,Z2750⟩⟩,⟨⟨Z354,Z3765,(R Z7446 u104 104),Z354⟩,⟨(R u56 Z1191 56),Z4995,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2133,(R Z5707 u126 126),Z2133,Z2133⟩,⟨(R u90 Z2995 90),Z6662,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z531 15),Z4093,(R Z7641 u94 94),(R u15 Z531 15)⟩,⟨Z1414,(R Z5127 u78 78),Z1414,Z1414⟩,⟨Z2352,(R Z5842 u126 126),Z2352,Z2352⟩,⟨Z3185,(R (R (R Z6834 u44 44) u94 94) u108 108),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z739 15),(R Z4646 u126 126),(R Z7799 u104 104),(R u15 Z739 15)⟩,⟨(R Z1657 u88 88),Z5256,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2538 113),Z6087,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,(R (R Z7042 u82 82) u94 94),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39274 ok39274)
